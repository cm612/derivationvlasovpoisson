module
public import ChaosF.Section5.Proofs.SpatialJetMeasurable
public import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section
namespace ChaosF.S7
open MeasureTheory ChaosF.Proofs
open scoped ContDiff

/-- Slice measurability in time and (C^2) in space suffice for
measurability of the actual spatial jet, not just its norm. -/
theorem signed_incr_spatial_jet_measurable {Ω X Y : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (F : Ω → X → Y) (hm : ∀ x, Measurable (fun u => F u x))
    (hc : ∀ u, ContDiff ℝ 2 (F u)) (x : X) (j : ℕ) (hj : j≤2) :
    StronglyMeasurable (fun u => iteratedFDeriv ℝ j (F u) x) := by
  let e₀ := continuousMultilinearCurryFin0 ℝ X Y
  have h0 : StronglyMeasurable (fun u => iteratedFDeriv ℝ 0 (F u) x) := by
    have hh := e₀.symm.continuous.comp_stronglyMeasurable (hm x).stronglyMeasurable
    have he (u : Ω) : iteratedFDeriv ℝ 0 (F u) x = e₀.symm (F u x) := by
      ext m
      rw [iteratedFDeriv_zero_apply]
      rfl
    simpa only [he,Function.comp_def] using hh
  have h1 (x : X) : Measurable (fun u => fderiv ℝ (F u) x) :=
    measurable_spatial_fderiv F hm (fun u => (hc u).differentiable (by norm_num)) x
  have hc1 (u : Ω) : ContDiff ℝ 1 (fderiv ℝ (F u)) := (hc u).fderiv_right (by norm_num)
  have h2 : Measurable (fun u => fderiv ℝ (fderiv ℝ (F u)) x) :=
    measurable_spatial_fderiv (fun u => fderiv ℝ (F u)) h1
      (fun u => (hc1 u).differentiable (by norm_num)) x
  interval_cases j
  · exact h0
  · have hh := (continuousMultilinearCurryFin1 ℝ X Y).symm.continuous.comp_stronglyMeasurable (h1 x).stronglyMeasurable
    have he (u : Ω) : iteratedFDeriv ℝ 1 (F u) x =
        (continuousMultilinearCurryFin1 ℝ X Y).symm (fderiv ℝ (F u) x) := by
      ext m
      rw [iteratedFDeriv_one_apply]
      rfl
    simpa only [he,Function.comp_def] using hh
  · let e : (X →L[ℝ] X →L[ℝ] Y) ≃ₗᵢ[ℝ] (X [×2]→L[ℝ] Y) :=
      (continuousMultilinearCurryFin1 ℝ X (X →L[ℝ] Y)).symm.trans
        (continuousMultilinearCurryRightEquiv' ℝ 1 X Y).symm
    letI : FiniteDimensional ℝ (X [×2]→L[ℝ] Y) :=
      FiniteDimensional.of_injective e.symm.toLinearEquiv.toLinearMap e.symm.injective
    borelize (X [×2]→L[ℝ] Y)
    have hh := (e.continuous.measurable.comp h2).stronglyMeasurable
    have he (u : Ω) : iteratedFDeriv ℝ 2 (F u) x =
        e (fderiv ℝ (fderiv ℝ (F u)) x) := by
      rw [iteratedFDeriv_succ_eq_comp_right (n:=1),Function.comp_apply]
      have h₁' : iteratedFDeriv ℝ 1 (fderiv ℝ (F u)) x =
          (continuousMultilinearCurryFin1 ℝ X (X →L[ℝ] Y)).symm
            (fderiv ℝ (fderiv ℝ (F u)) x) := by
        ext m
        rw [iteratedFDeriv_one_apply]
        rfl
      exact congrArg ((continuousMultilinearCurryRightEquiv' ℝ 1 X Y).symm) h₁' 
    simpa only [he,Function.comp_def] using hh

end ChaosF.S7
