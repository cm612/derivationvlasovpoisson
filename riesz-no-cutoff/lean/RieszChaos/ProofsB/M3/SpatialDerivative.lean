module

public import RieszChaos.ProofsB.M3.IntegralMeasurable

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

/-- Differentiation in the first position commutes with the triangular average. -/
theorem mthree_spatial_derivative {h P Q : ℝ} (hh : 0 < h) {F : ℝ → Pos → ℝ}
    (hm : Measurable (Function.uncurry F))
    (hd : ∀ u ∈ Icc 0 h, ContDiff ℝ 1 (F u))
    (hp : ∀ u ∈ Icc 0 h, ∀ x, ‖F u x‖ ≤ P)
    (hq : ∀ u ∈ Icc 0 h, ∀ x, ‖fderiv ℝ (F u) x‖ ≤ Q) (x : Pos) :
    HasFDerivAt (fun y => ∫ u in 0..h, (1 - u / h) • F u y)
      (∫ u in 0..h, (1 - u / h) • fderiv ℝ (F u) x) x := by
  let A := fun k : ℕ => if k = 0 then P else Q
  have hA : ∀ u ∈ Icc 0 h, ∀ y, ∀ k ≤ 1, ‖iteratedFDeriv ℝ k (F u) y‖ ≤ A k := by
    intro u hu y k hk
    interval_cases k
    · simpa only [A, if_true, norm_iteratedFDeriv_zero] using hp u hu y
    · simpa [A] using hq u hu y
  let w := fun u : ℝ => 1 - u / h
  have hw (u : ℝ) (hu : u ∈ Icc 0 h) : |w u| ≤ 1 := by
    have h₀ := div_nonneg hu.1 hh.le
    have h₁ := (div_le_one hh).mpr hu.2
    dsimp [w]
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hFm := mthree_interval_integral_measurable_jets (n := 1) hh.le hm hd
  obtain ⟨hc, hj⟩ := mthree_interval_integral_jets (n := 1) hh.le (w := w) (by fun_prop)
    hw hd hFm hA
  let L := (continuousMultilinearCurryFin1 ℝ Pos ℝ).toLinearIsometry
  have hL (g : Pos → ℝ) : L (iteratedFDeriv ℝ 1 g x) = fderiv ℝ g x := by
    ext y
    exact iteratedFDeriv_one_apply (m := fun _ => y)
  have H := congrArg L (hj x 1 le_rfl)
  rw [hL, ← L.intervalIntegral_comp_comm] at H
  simp only [map_smul, hL] at H
  rw [← show fderiv ℝ (fun y => ∫ u in 0..h, (1 - u / h) • F u y) x =
    ∫ u in 0..h, (1 - u / h) • fderiv ℝ (F u) x from H]
  exact (hc.differentiable (by simp) x).hasFDerivAt

end RieszChaos.ProofsB
