module

public import RieszChaos.ProofsB.Zero.ZovPath
public import RieszChaos.ProofsB.VarSup.OverlapError

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Set Filter

namespace RieszChaos.ProofsB

variable {T : ℝ} {F : ℝ → Phase → ℝ} {E : ℝ → Pos → Pos} {N : ℕ}
  {S : ℝ → Config N → Config N} {P : ℝ → Config N → ℝ} {C r : ℝ}

/-- The endpoint correction has integrable error controlled by the product-law mean
absolute correction (copy of `varSup_overlap_error`). -/
theorem zov_overlap_error (hF : ZovLevel T F E) (hS : IsRieszParticleFlow 2 S)
    (hr : r ∈ profileTimeInterval T) [IsProbabilityMeasure (productLaw F r N)]
    (hb : ∀ Z, |P r Z| ≤ C) (hi : Integrable (P r) (productLaw F r N)) :
    Integrable (fun z => varSupCorrected F S P r z - varSupOverlapWeight F S r z)
      (initialProductLaw (F 0) N) ∧
    (∫ z, |varSupCorrected F S P r z - varSupOverlapWeight F S r z| ∂initialProductLaw (F 0) N) ≤
      Real.exp C * ∫ y, |P r y| ∂productLaw F r N := by
  let g (y : Config N) := Real.exp (P r y) - 1
  have hbound (y : Config N) : |g y| ≤ Real.exp C * |P r y| := varSup_overlap_exp_bound (hb y)
  have hgi : Integrable g (productLaw F r N) :=
    (hi.abs.const_mul (Real.exp C)).mono'
      ((Real.continuous_exp.measurable.comp_aemeasurable hi.aemeasurable).sub
        aemeasurable_const).aestronglyMeasurable
      (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hbound y)
  have he (z : Config N) : varSupOverlapWeight F S r z * g (S r z) =
      varSupCorrected F S P r z - varSupOverlapWeight F S r z := by
    dsimp only [g, varSupCorrected, varSupOverlapWeight]
    rw [mul_sub, mul_one, ← Real.exp_add, add_comm, ← sub_eq_add_neg]
  have habs (z : Config N) : varSupOverlapWeight F S r z * |g (S r z)| =
      |varSupCorrected F S P r z - varSupOverlapWeight F S r z| := by
    have hL : 0 < varSupOverlapWeight F S r z := Real.exp_pos _
    rw [← he z, abs_mul (varSupOverlapWeight F S r z) (g (S r z)), abs_of_pos hL]
  refine ⟨(zov_overlap_weighted hF hS hr hgi).1.congr (Eventually.of_forall he), ?_⟩
  calc
    _ = ∫ y, |g y| ∂productLaw F r N :=
      (integral_congr_ae (Eventually.of_forall habs)).symm.trans
        (zov_overlap_weighted hF hS hr hgi.abs).2
    _ ≤ ∫ y, Real.exp C * |P r y| ∂productLaw F r N :=
      integral_mono hgi.abs (hi.abs.const_mul _) hbound
    _ = _ := integral_const_mul _ _

/-- The corrected derivative (with the self term `zovSelf`) is integrable and bounded in
mean by the microscopic residual and the self term (copy of `varSup_overlap_residual`). -/
theorem zov_overlap_residual (hF : ZovLevel T F E) (hS : IsRieszParticleFlow 2 S)
    (hr : r ∈ profileTimeInterval T) [IsProbabilityMeasure (productLaw F r N)]
    (hb : ∀ Z, |P r Z| ≤ C) (hm : Measurable (P r))
    (hi : Integrable (varSupResidualAt T F S P r) (productLaw F r N))
    (hv : Integrable (zovSelf E F (N := N) r) (productLaw F r N)) :
    Integrable (zovCorrectedDeriv T E F S P r) (initialProductLaw (F 0) N) ∧
    (∫ z, |zovCorrectedDeriv T E F S P r z| ∂initialProductLaw (F 0) N) ≤
      Real.exp C * ((∫ y, |varSupResidualAt T F S P r y| ∂productLaw F r N) +
        ∫ y, |zovSelf E F (N := N) r y| ∂productLaw F r N) := by
  let R := varSupResidualAt T F S P r
  let V := zovSelf E F (N := N) r
  let g (y : Config N) := Real.exp (P r y) * (R y - V y)
  have hbound (y : Config N) : |g y| ≤ Real.exp C * (|R y| + |V y|) := by
    rw [show g y = Real.exp (P r y) * (R y - V y) from rfl,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (hb y)))
      (by simpa only [Real.norm_eq_abs] using norm_sub_le (R y) (V y))
      (abs_nonneg _) (Real.exp_pos _).le
  have hgi : Integrable g (productLaw F r N) :=
    ((hi.abs.add hv.abs).const_mul (Real.exp C)).mono'
      ((Real.continuous_exp.measurable.comp hm).aemeasurable.mul
        (hi.aemeasurable.sub hv.aemeasurable)).aestronglyMeasurable
      (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs, Pi.add_apply] using hbound y)
  have he (z : Config N) : varSupOverlapWeight F S r z * g (S r z) =
      zovCorrectedDeriv T E F S P r z := by
    dsimp only [g, varSupOverlapWeight, zovCorrectedDeriv, varSupCorrected, R, V]
    rw [← mul_assoc, ← Real.exp_add, add_comm, ← sub_eq_add_neg]
  have habs (z : Config N) : varSupOverlapWeight F S r z * |g (S r z)| =
      |zovCorrectedDeriv T E F S P r z| := by
    have hL : 0 < varSupOverlapWeight F S r z := Real.exp_pos _
    rw [← he z, abs_mul (varSupOverlapWeight F S r z) (g (S r z)), abs_of_pos hL]
  refine ⟨(zov_overlap_weighted hF hS hr hgi).1.congr (Eventually.of_forall he), ?_⟩
  calc
    _ = ∫ y, |g y| ∂productLaw F r N :=
      (integral_congr_ae (Eventually.of_forall habs)).symm.trans
        (zov_overlap_weighted hF hS hr hgi.abs).2
    _ ≤ ∫ y, Real.exp C * (|R y| + |V y|) ∂productLaw F r N :=
      integral_mono hgi.abs ((hi.abs.add hv.abs).const_mul _) hbound
    _ = _ := by
      rw [integral_const_mul, integral_add hi.abs hv.abs]

end RieszChaos.ProofsB
