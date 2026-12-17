module

public import CoulombCutoff.Long.S4Pair.ShortAverage
public import CoulombCutoff.Infra.VP.Characteristics

/-!
# Lipschitz dependence of the characteristics in `(r, t, z)` (auxiliary to node B.2.1)

Auxiliary to `PairEnv.measAuxAe_dik_locLip`, `measAuxAe_weight_locLip`,
`measAuxAe_primP_locLip` (`MeasAuxAe`); realises no numbered statement.  The characteristic flow
`(r, t, z) ↦ φ_{r,t}(z)` is Lipschitz on every bounded box `|r|, |t| ≤ T`, `‖z‖ ≤ ρ`
(`IsVlasovCharacteristic.dist_le_stab` for the dependence on `(t, z)`, the speed bound for the
dependence on `r`), and bounded there.

Main declarations: `flow_lipschitz_box`, `flow_bound_box`.
-/

@[expose] public section

namespace CoulombCutoff

open Set

variable {ω : ℝ} {f : ℝ → Phase → ℝ}

/-- The characteristic flow is Lipschitz in `(r, t, z)` on bounded boxes. -/
theorem flow_lipschitz_box (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (h : IsVlasovCharacteristic ω f φ) {T ρ : ℝ} (hT : 0 ≤ T) (hρ : 0 ≤ ρ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Icc (-T) T, ∀ r' ∈ Icc (-T) T, ∀ t ∈ Icc (-T) T, ∀ t' ∈ Icc (-T) T,
      ∀ z z' : Phase, ‖z‖ ≤ ρ → ‖z'‖ ≤ ρ →
      dist (φ r t z) (φ r' t' z') ≤ M * (dist z z' + |t - t'| + |r - r'|) := by
  obtain ⟨M₁, hM₁⟩ := h.dist_le_stab hf hT hρ
  obtain ⟨C, hC0, hC⟩ := hf.exists_bound T
  set Rad : ℝ := vlasovRadius T C ρ with hRad
  have hRad0 : 0 ≤ Rad := by rw [hRad, vlasovRadius]; positivity
  have hbound : ∀ (σ : ℝ) (w : Phase), σ ∈ Icc (-T) T → ‖w‖ ≤ ρ → ∀ r ∈ Icc (-T) T,
      ‖φ r σ w‖ ≤ Rad := fun σ w hσ hw r hr =>
    norm_le_vlasovRadius (γ := fun r => φ r σ w)
      (g := fun r => selfField ω f r (φ r σ w).1) hT hC0 (fun r _ => h.deriv σ w r)
      (fun r hr => hC r hr _) hσ hr (by simpa [h.self] using hw)
  refine ⟨max M₁ 0 + (Rad + C), by positivity, fun r hr r' hr' t ht t' ht' z z' hz hz' => ?_⟩
  have hsp : dist (φ r t' z') (φ r' t' z') ≤ (Rad + C) * |r - r'| := by
    have := norm_sub_le_of_vlasov (γ := fun r => φ r t' z')
      (g := fun r => selfField ω f r (φ r t' z').1) (T := T) (C := C) (R := Rad) hC0 hRad0
      (fun r _ => h.deriv t' z' r) (fun r hr => hC r hr _) (fun r hr => hbound t' z' ht' hz' r hr)
      hr' hr
    simpa [dist_eq_norm] using this
  have h1 := hM₁ r hr t ht t' ht' z z' hz hz'
  have hM : M₁ ≤ max M₁ 0 := le_max_left _ _
  calc dist (φ r t z) (φ r' t' z') ≤ dist (φ r t z) (φ r t' z') + dist (φ r t' z') (φ r' t' z') :=
        dist_triangle _ _ _
    _ ≤ M₁ * (dist z z' + |t - t'|) + (Rad + C) * |r - r'| := add_le_add h1 hsp
    _ ≤ _ := by
        have := abs_nonneg (r - r')
        have := abs_nonneg (t - t')
        have := dist_nonneg (x := z) (y := z')
        have h0 : 0 ≤ Rad + C := by linarith
        have hX : 0 ≤ dist z z' + |t - t'| := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hM hX, mul_nonneg h0 hX,
          mul_nonneg (le_max_right M₁ 0) (abs_nonneg (r - r'))]

/-- The characteristic arcs through a ball are bounded on bounded time boxes. -/
theorem flow_bound_box (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (h : IsVlasovCharacteristic ω f φ) {T ρ : ℝ} (hT : 0 ≤ T) :
    ∃ B : ℝ, ∀ r ∈ Icc (-T) T, ∀ t ∈ Icc (-T) T, ∀ z : Phase, ‖z‖ ≤ ρ → ‖φ r t z‖ ≤ B := by
  obtain ⟨C, hC0, hC⟩ := hf.exists_bound T
  refine ⟨vlasovRadius T C ρ, fun r hr t ht z hz => ?_⟩
  exact norm_le_vlasovRadius (γ := fun r => φ r t z)
      (g := fun r => selfField ω f r (φ r t z).1) hT hC0 (fun r _ => h.deriv t z r)
      (fun r hr => hC r hr _) ht hr (by simpa [h.self] using hz)

end CoulombCutoff
