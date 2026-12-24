module

public import RepulsiveChaos.Restart.Shell.Taylor.Primitive
public import RepulsiveChaos.Infra.Flow.Reference

/-! Uniform Lipschitz bound of the reference flow in its initial phase, on a forward lag window.
This is the Gronwall consequence of the uniform Lipschitz bound of the field `E f t`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology

/-- Forward lag Lipschitz bound of the reference flow in the initial phase:
`‖φ(t+u) t z₁ - φ(t+u) t z₂‖ ≤ exp((1+C) u) ‖z₁ - z₂‖` for `u ∈ [0,b]`. -/
theorem shell_flow_lip {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : RepulsiveData T pad C c f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t b : ℝ}
    (ht : t ∈ paddedWindow T pad) (hcov : Icc t (t + b) ⊆ paddedWindow T pad) (hb : 0 ≤ b)
    (z1 z2 : Phase) :
    ∀ u ∈ Icc 0 b, ‖φ (t + u) t z1 - φ (t + u) t z2‖ ≤ Real.exp ((1 + C) * u) * ‖z1 - z2‖ := by
  have hW : ∀ x ∈ Icc 0 b, t + x ∈ paddedWindow T pad := fun x hx =>
    hcov ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hC0 : 0 ≤ C := hf.C_pos.le
  let g : ℝ → Phase := fun x => φ (t + x) t z1 - φ (t + x) t z2
  have hcont : ContinuousOn g (Icc 0 b) :=
    (flow_lag_continuousOn hφ ht hW z1).sub (flow_lag_continuousOn hφ ht hW z2)
  have hderiv : ∀ x ∈ Ico 0 b, HasDerivWithinAt g
      ((φ (t + x) t z1).2 - (φ (t + x) t z2).2,
        E f (t + x) (φ (t + x) t z1).1 - E f (t + x) (φ (t + x) t z2).1) (Ici x) x := by
    intro x hx
    have hs : t + x ∈ paddedWindow T pad := hW x (Ico_subset_Icc_self hx)
    have e1 := (hφ.deriv t ht (t + x) hs z1).comp_const_add t x
    have e2 := (hφ.deriv t ht (t + x) hs z2).comp_const_add t x
    exact ((e1.sub e2)).hasDerivWithinAt
  have hbound : ∀ x ∈ Ico 0 b,
      ‖((φ (t + x) t z1).2 - (φ (t + x) t z2).2,
        E f (t + x) (φ (t + x) t z1).1 - E f (t + x) (φ (t + x) t z2).1)‖ ≤
        (1 + C) * ‖g x‖ + 0 := by
    intro x hx
    have hs : t + x ∈ paddedWindow T pad := hW x (Ico_subset_Icc_self hx)
    have hL := reference_field_lip hf (t + x) hs
    have hlip := hL.dist_le_mul (φ (t + x) t z1).1 (φ (t + x) t z2).1
    rw [dist_eq_norm, dist_eq_norm] at hlip
    have hgx : ‖g x‖ = ‖φ (t + x) t z1 - φ (t + x) t z2‖ := rfl
    have hfst : ‖(φ (t + x) t z1).1 - (φ (t + x) t z2).1‖ ≤ ‖g x‖ := by
      rw [hgx, ← Prod.fst_sub]; exact norm_fst_le _
    have hsnd : ‖(φ (t + x) t z1).2 - (φ (t + x) t z2).2‖ ≤ ‖g x‖ := by
      rw [hgx, ← Prod.snd_sub]; exact norm_snd_le _
    have hg0 : 0 ≤ ‖g x‖ := norm_nonneg _
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · have := hsnd
      nlinarith
    · have h1 : ‖E f (t + x) (φ (t + x) t z1).1 - E f (t + x) (φ (t + x) t z2).1‖ ≤
          C * ‖(φ (t + x) t z1).1 - (φ (t + x) t z2).1‖ := by
        exact hlip
      have h2 := mul_le_mul_of_nonneg_left hfst hC0
      have h3 : C * ‖g x‖ ≤ (1 + C) * ‖g x‖ := by nlinarith
      rw [add_zero]
      linarith
  have hg0 : ‖g 0‖ ≤ ‖z1 - z2‖ := by
    simp [g, hφ.self t ht z1, hφ.self t ht z2]
  have hK : (1 + C) ≠ 0 := by linarith
  intro u hu
  have key := norm_le_gronwallBound_of_norm_deriv_right_le (f := g)
    (f' := fun x => ((φ (t + x) t z1).2 - (φ (t + x) t z2).2,
      E f (t + x) (φ (t + x) t z1).1 - E f (t + x) (φ (t + x) t z2).1))
    (δ := ‖z1 - z2‖) (K := 1 + C) (ε := 0) hcont hderiv hg0
    (fun x hx => by simpa using hbound x hx) u hu
  rw [gronwallBound_of_K_ne_0 hK] at key
  have : g u = φ (t + u) t z1 - φ (t + u) t z2 := rfl
  rw [← this]
  simpa [mul_comm] using key

end RepulsiveChaos
