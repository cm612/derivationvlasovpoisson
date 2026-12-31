module

public import RieszChaos.ProofsB.ZeroSub.ZscLiftCompare

/-! # Square norms and approximation of product kernels -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace RieszChaos.ProofsB

theorem zsc_tensor_norm {μ : Measure Phase} [SFinite μ] {u v : Phase → ℝ}
    (hu : Measurable u) (hv : Measurable v) :
    eLpNorm (fun p : Phase × Phase => u p.1 * v p.2) 2 (μ.prod μ) =
      eLpNorm u 2 μ * eLpNorm v 2 μ := by
  have hm : Measurable (fun p : Phase × Phase => u p.1 * v p.2) :=
    (hu.comp measurable_fst).mul (hv.comp measurable_snd)
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hm.aestronglyMeasurable,
    eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hu.aestronglyMeasurable,
    eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hv.aestronglyMeasurable]
  simp only [eLpNorm', ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, eNorm_mul, mul_pow,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [lintegral_prod_mul (hu.eNorm.pow_const 2).aemeasurable
    (hv.eNorm.pow_const 2).aemeasurable]

theorem zsc_tensor_approx_bound {μ : Measure Phase} [SFinite μ] {u v w : Phase → ℝ}
    (hu : Measurable u) (hv : Measurable v) (hw : Measurable w) :
    eLpNorm (fun p : Phase × Phase => u p.1 * v p.2 - w p.1 * w p.2) 2 (μ.prod μ) ≤
      eLpNorm u 2 μ * eLpNorm (v-w) 2 μ + eLpNorm (u-w) 2 μ * eLpNorm w 2 μ := by
  have he : (fun p : Phase × Phase => u p.1 * v p.2 - w p.1 * w p.2) =
      (fun p => u p.1 * (v-w) p.2) + (fun p => (u-w) p.1 * w p.2) := by
    funext p
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  rw [he]
  exact (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans_eq
    (congrArg₂ (· + ·) (zsc_tensor_norm hu (hv.sub hw)) (zsc_tensor_norm (hu.sub hw) hw))

#print axioms zsc_tensor_norm
#print axioms zsc_tensor_approx_bound

end RieszChaos.ProofsB
