module

public import VPFPChaos.Tracking.BackwardRefData

/-!
# A calculus lemma for the backward equation (L8, analytic part)

A function `u` that is continuous on `[0,t]` and whose right derivative at each `s ∈ [0,t)` is
`-φ s` with `φ` continuous on `[0,t]` is differentiable on `(0,t)` with derivative `-φ`.
Proof: `u + ∫_0^· φ` has zero right derivative, hence is constant on `[0,t]`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open MeasureTheory Set Filter Topology

/-- Right derivative `-φ` on `[0,t)` and continuity on `[0,t]` give the two-sided derivative
`-φ` on `(0,t)`. -/
theorem trkCK_ftc_right {t : ℝ} (ht0 : 0 ≤ t) {u φ : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 t)) (hφ : ContinuousOn φ (Icc 0 t))
    (hright : ∀ s ∈ Ico (0 : ℝ) t, HasDerivWithinAt u (-φ s) (Ici s) s) :
    ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt u (-φ s) s := by
  set ψ : ℝ → ℝ := fun r => φ (max 0 (min r t)) with hψ
  have hψc : Continuous ψ := by
    have hcl : Continuous (fun r : ℝ => max 0 (min r t)) := by fun_prop
    have hmaps : ∀ r : ℝ, max 0 (min r t) ∈ Icc (0 : ℝ) t := fun r =>
      ⟨le_max_left _ _, max_le ht0 (min_le_right _ _)⟩
    exact hφ.comp_continuous hcl hmaps
  have hψeq : ∀ x ∈ Icc (0 : ℝ) t, ψ x = φ x := by
    intro x hx
    simp only [hψ]
    rw [min_eq_left hx.2, max_eq_right hx.1]
  set Φ : ℝ → ℝ := fun r => ∫ x in (0 : ℝ)..r, ψ x with hΦ
  have hΦd : ∀ x : ℝ, HasDerivAt Φ (ψ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hψc.intervalIntegrable 0 x)
      (hψc.stronglyMeasurableAtFilter _ _) hψc.continuousAt
  have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun x => (hΦd x).continuousAt
  have hG : ∀ x ∈ Icc (0 : ℝ) t, u x + Φ x = u 0 + Φ 0 := by
    apply constant_of_has_deriv_right_zero (f := fun r => u r + Φ r)
    · exact hu.add hΦc.continuousOn
    · intro x hx
      have h1 := hright x hx
      have h2 : HasDerivWithinAt Φ (φ x) (Ici x) x := by
        rw [← hψeq x ⟨hx.1, hx.2.le⟩]
        exact (hΦd x).hasDerivWithinAt
      have h3 : HasDerivWithinAt (fun r => u r + Φ r) (-φ x + φ x) (Ici x) x := h1.add h2
      rw [neg_add_cancel] at h3
      exact h3
  have hEq : ∀ r ∈ Icc (0 : ℝ) t, u r = u 0 - Φ r := by
    intro r hr
    have h := hG r hr
    have hΦ0 : Φ 0 = 0 := by simp [hΦ]
    rw [hΦ0] at h
    linarith
  intro s hs
  have hψs : ψ s = φ s := hψeq s ⟨hs.1.le, hs.2.le⟩
  have hd : HasDerivAt (fun r => u 0 - Φ r) (-φ s) s := by
    have h : HasDerivAt (fun r => u 0 - Φ r) (0 - ψ s) s := (hasDerivAt_const s (u 0)).sub (hΦd s)
    rw [hψs, zero_sub] at h
    exact h
  have hev : u =ᶠ[𝓝 s] (fun r => u 0 - Φ r) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) (fun r hr => hEq r ⟨hr.1.le, hr.2.le⟩)
  exact hd.congr_of_eventuallyEq hev

end VPFPChaos.Tracking.Core
