module

public import RieszChaos.ProofsB.VarSup.OverlapDensity

@[expose] public section

open MeasureTheory Set Filter

namespace RieszChaos.ProofsB

/-- On an absolute-value bounded interval the exponential's difference
from one is bounded by the size of its input times the maximal derivative. -/
lemma varSup_overlap_exp_bound {x C : ℝ} (h : |x| ≤ C) :
    |Real.exp x - 1| ≤ Real.exp C * |x| := by
  have hx : x ∈ Iic C := (le_abs_self x).trans h
  have h0 : (0 : ℝ) ∈ Iic C := (abs_nonneg x).trans h
  have hm := (convex_Iic C).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (Real.hasDerivAt_exp y).hasDerivWithinAt)
    (fun y (hy : y ∈ Iic C) => by
      rw [Real.norm_of_nonneg (Real.exp_pos y).le]
      exact Real.exp_le_exp.mpr hy) h0 hx
  simpa only [Real.exp_zero, sub_zero, Real.norm_eq_abs] using hm

variable {T : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ} {S : ℝ → Config N → Config N}
  {P : ℝ → Config N → ℝ} {C r : ℝ}

/-- The endpoint correction has integrable error controlled by the
product-law mean absolute correction. -/
theorem varSup_overlap_error (hf : BaseProfile 2 T f) (hS : IsRieszParticleFlow 2 S)
    (hr : r ∈ profileTimeInterval T) [IsProbabilityMeasure (productLaw f r N)]
    (hb : ∀ Z, |P r Z| ≤ C) (hi : Integrable (P r) (productLaw f r N)) :
    Integrable (fun z => varSupCorrected f S P r z - varSupOverlapWeight f S r z)
      (initialProductLaw (f 0) N) ∧
    (∫ z, |varSupCorrected f S P r z - varSupOverlapWeight f S r z| ∂initialProductLaw (f 0) N) ≤
      Real.exp C * ∫ y, |P r y| ∂productLaw f r N := by
  let g (y : Config N) := Real.exp (P r y) - 1
  have hbound (y : Config N) : |g y| ≤ Real.exp C * |P r y| := varSup_overlap_exp_bound (hb y)
  have hgi : Integrable g (productLaw f r N) :=
    (hi.abs.const_mul (Real.exp C)).mono'
      ((Real.continuous_exp.measurable.comp_aemeasurable hi.aemeasurable).sub
        aemeasurable_const).aestronglyMeasurable
      (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hbound y)
  have he (z : Config N) : varSupOverlapWeight f S r z * g (S r z) =
      varSupCorrected f S P r z - varSupOverlapWeight f S r z := by
    dsimp only [g, varSupCorrected, varSupOverlapWeight]
    rw [mul_sub, mul_one, ← Real.exp_add, add_comm, ← sub_eq_add_neg]
  have habs (z : Config N) : varSupOverlapWeight f S r z * |g (S r z)| =
      |varSupCorrected f S P r z - varSupOverlapWeight f S r z| := by
    have hL : 0 < varSupOverlapWeight f S r z := Real.exp_pos _
    rw [← he z, abs_mul (varSupOverlapWeight f S r z) (g (S r z)), abs_of_pos hL]
  refine ⟨(varSup_overlap_weighted hf hS hr hgi).1.congr (Eventually.of_forall he), ?_⟩
  calc
    _ = ∫ y, |g y| ∂productLaw f r N :=
      (integral_congr_ae (Eventually.of_forall habs)).symm.trans
        (varSup_overlap_weighted hf hS hr hgi.abs).2
    _ ≤ ∫ y, Real.exp C * |P r y| ∂productLaw f r N :=
      integral_mono hgi.abs (hi.abs.const_mul _) hbound
    _ = _ := integral_const_mul _ _

/-- The corrected derivative is integrable and bounded in mean by the
microscopic residual and the one-particle field term. -/
theorem varSup_overlap_residual (hf : BaseProfile 2 T f) (hS : IsRieszParticleFlow 2 S)
    (hr : r ∈ profileTimeInterval T) [IsProbabilityMeasure (productLaw f r N)]
    (hb : ∀ Z, |P r Z| ≤ C) (hm : Measurable (P r))
    (hi : Integrable (varSupResidualAt T f S P r) (productLaw f r N))
    (hv : Integrable (varSupSelfField (N := N) f r) (productLaw f r N)) :
    Integrable (varSupCorrectedDeriv T f S P r) (initialProductLaw (f 0) N) ∧
    (∫ z, |varSupCorrectedDeriv T f S P r z| ∂initialProductLaw (f 0) N) ≤
      Real.exp C * ((∫ y, |varSupResidualAt T f S P r y| ∂productLaw f r N) +
        ∫ y, |varSupSelfField (N := N) f r y| ∂productLaw f r N) := by
  let R := varSupResidualAt T f S P r
  let V := varSupSelfField (N := N) f r
  let g (y : Config N) := Real.exp (P r y) * (R y - V y)
  have hbound (y : Config N) : |g y| ≤ Real.exp C * (|R y| + |V y|) := by
    rw [show g y = Real.exp (P r y) * (R y - V y) from rfl,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (hb y)))
      (by simpa only [Real.norm_eq_abs] using norm_sub_le (R y) (V y))
      (abs_nonneg _) (Real.exp_pos _).le
  have hgi : Integrable g (productLaw f r N) :=
    ((hi.abs.add hv.abs).const_mul (Real.exp C)).mono'
      ((Real.continuous_exp.measurable.comp hm).aemeasurable.mul
        (hi.aemeasurable.sub hv.aemeasurable)).aestronglyMeasurable
      (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs, Pi.add_apply] using hbound y)
  have he (z : Config N) : varSupOverlapWeight f S r z * g (S r z) = varSupCorrectedDeriv T f S P r z := by
    dsimp only [g, varSupOverlapWeight, varSupCorrectedDeriv, varSupCorrected, R, V]
    rw [← mul_assoc, ← Real.exp_add, add_comm, ← sub_eq_add_neg]
  have habs (z : Config N) : varSupOverlapWeight f S r z * |g (S r z)| =
      |varSupCorrectedDeriv T f S P r z| := by
    have hL : 0 < varSupOverlapWeight f S r z := Real.exp_pos _
    rw [← he z, abs_mul (varSupOverlapWeight f S r z) (g (S r z)), abs_of_pos hL]
  refine ⟨(varSup_overlap_weighted hf hS hr hgi).1.congr (Eventually.of_forall he), ?_⟩
  calc
    _ = ∫ y, |g y| ∂productLaw f r N :=
      (integral_congr_ae (Eventually.of_forall habs)).symm.trans
        (varSup_overlap_weighted hf hS hr hgi.abs).2
    _ ≤ ∫ y, Real.exp C * (|R y| + |V y|) ∂productLaw f r N :=
      integral_mono hgi.abs ((hi.abs.add hv.abs).const_mul _) hbound
    _ = _ := by
      rw [integral_const_mul, integral_add hi.abs hv.abs]

end RieszChaos.ProofsB
