module

public import ChaosF.Section7.Proofs.WeightedPrimitive
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
namespace ChaosF.S7
open MeasureTheory

/-- Differentiating the suffix Volterra term removes just its affine
time weight; no derivative of the force difference is required. -/
theorem signed_incr_weighted_primitive_deriv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : Continuous f) (a t : ℝ) :
    HasDerivAt (fun q => ∫ u in a..q, (q-u) • f u) (∫ u in a..t, f u) t := by
  let g (u : ℝ) := u • f u
  have hg : Continuous g := continuous_id.smul hf
  have he : (fun q => ∫ u in a..q, (q-u) • f u) =
      (fun q => q • (∫ u in a..q, f u)-∫ u in a..q, g u) := by
    funext q
    simp_rw [sub_smul]
    change (∫ u in a..q, q • f u-g u) = _
    have hq : IntervalIntegrable (fun u => q • f u) volume a q :=
      (continuous_const.smul hf).intervalIntegrable _ _
    exact (intervalIntegral.integral_sub hq (hg.intervalIntegrable a q)).trans
      (by rw [intervalIntegral.integral_smul])
  rw [he]
  have h₁ := (hf.integral_hasStrictDerivAt a t).hasDerivAt
  have h₂ := (hg.integral_hasStrictDerivAt a t).hasDerivAt
  have hh := ((hasDerivAt_id t).smul h₁).sub h₂
  change HasDerivAt (fun q => q • (∫ u in a..q, f u)-∫ u in a..q,g u)
    (t • f t+(1:ℝ) • (∫ u in a..t,f u)-g t) t at hh
  simpa only [g,one_smul,add_sub_cancel_left] using hh

end ChaosF.S7
