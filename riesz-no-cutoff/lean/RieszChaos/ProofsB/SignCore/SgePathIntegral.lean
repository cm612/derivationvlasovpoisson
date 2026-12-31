module

public import RieszChaos.ProofsB.S4.S4Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

namespace RieszChaos.ProofsB

/-- Differentiate a parametric interval integral in prescribed directions.
Uniform operator bounds justify differentiation, and the final estimate
uses only the directional bound at the chosen mark. -/
theorem sge_path_integral_direction
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {F : E → ℝ → G} {u : ℝ} (hu : 0 ≤ u) (m : ℕ) (x : E) (d : Fin m → E)
    (hcd : ∀ r ∈ Icc 0 u, ContDiff ℝ (m : ℕ∞) (fun y => F y r))
    (hc : ∀ j ≤ m, ∀ y : E, ContinuousOn
      (fun r => iteratedFDeriv ℝ j (fun y' => F y' r) y) (Icc 0 u))
    (B : ℕ → ℝ → ℝ)
    (hB : ∀ j ≤ m, ∀ r ∈ Icc 0 u, ∀ y : E, ‖iteratedFDeriv ℝ j (fun y' => F y' r) y‖ ≤ B j r)
    (hBi : ∀ j ≤ m, IntegrableOn (B j) (Ioc 0 u))
    {H : ℝ → ℝ} (hHi : IntegrableOn H (Ioc 0 u))
    (hH : ∀ r ∈ Icc 0 u, ‖iteratedFDeriv ℝ m (fun y => F y r) x d‖ ≤ H r) :
    ‖iteratedFDeriv ℝ m (fun y => ∫ r in (0 : ℝ)..u, F y r) x d‖ ≤
      ∫ r in Ioc (0 : ℝ) u, H r := by
  rw [iteratedFDeriv_intervalIntegral_eq_integral hu hcd hc hB hBi]
  have hI : IntegrableOn (fun r => iteratedFDeriv ℝ m (fun y => F y r) x)
      (Ioc 0 u) := by
    have hcon := hc m le_rfl x
    have hinterval : ContinuousOn (fun r => iteratedFDeriv ℝ m (fun y => F y r) x) (uIcc 0 u) := by
      rwa [uIcc_of_le hu]
    exact hinterval.intervalIntegrable.1
  rw [ContinuousMultilinearMap.integral_apply hI d]
  refine norm_integral_le_of_norm_le hHi ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioc (fun r hr => hH r ⟨hr.1.le, hr.2⟩)

#print axioms sge_path_integral_direction

end RieszChaos.ProofsB
