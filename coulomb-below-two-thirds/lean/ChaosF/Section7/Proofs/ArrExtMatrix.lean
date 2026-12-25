module

public import ChaosF.Section7.Proofs.ArrExtMark
public import ChaosF.Section6.Proofs.CoarseKernelBounds

/-! # Averaging the price over the intermediate mark and the first receiver -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7
open scoped ENNReal

theorem arr_ext_matrix (μ : Measure Phase) [IsProbabilityMeasure μ]
    (T : Phase → Phase → ℝ≥0∞) (A : Phase → ℝ≥0∞) (V : Pos → Phase → ℝ≥0∞)
    (H B R : ℝ≥0∞) (ht : Measurable (Function.uncurry T)) (ha : Measurable A)
    (hv : Measurable (Function.uncurry V)) (hs : ∀ x z, T x z = T z x)
    (hb : (∫⁻ x, A x ∂μ) ≤ B)
    (hr : ∀ x v, (∫⁻ y, T x y ∂μ) ≤ H ∧ (∫⁻ y, T x y ∂μ.withDensity (V v)) ≤ H) :
    (∫⁻ z, ∫⁻ x, T z x * ((A x + A z + R*(1 + V z.2 x)) + R*(1+1)) ∂μ ∂μ) ≤
      H * (B + B + R*4) := by
  let U (z : Phase) := ∫⁻ x, T z x * A x ∂μ
  have hu : Measurable (Function.uncurry fun z x => T z x * A x) := ht.mul (ha.comp measurable_snd)
  have hUm : Measurable U := hu.lintegral_prod_right
  have hU : ∫⁻ z, U z ∂μ ≤ H*B := by
    unfold U
    rw [lintegral_lintegral_swap hu.aemeasurable]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (bot_le : (0:ℝ≥0∞) ≤ H))
    rw [← lintegral_const_mul _ ha]
    refine lintegral_mono fun x => ?_
    change (∫⁻ z, T z x * A x ∂μ) ≤ H * A x
    simp_rw [fun z => hs z x]
    rw [lintegral_mul_const _ (ht.of_uncurry_left (x:=x))]
    exact mul_le_mul_of_nonneg_right (hr x x.2).1 bot_le
  refine le_trans (b := ∫⁻ z, U z + H * (A z + R*4) ∂μ) (lintegral_mono fun z => ?_) ?_
  · have ht' : Measurable (T z) := ht.of_uncurry_left
    have hv' : Measurable (V z.2) := hv.of_uncurry_left
    obtain ⟨htz,htv⟩ := hr z z.2
    rw [lintegral_withDensity_eq_lintegral_mul μ hv' ht'] at htv
    have he (x : Phase) : T z x * (A x + A z + R * (1 + V z.2 x) + R * (1+1)) =
        T z x * A x + (T z x * (A z + R*3) + (V z.2 x*T z x)*R) := by ring
    simp_rw [he]
    rw [lintegral_add_left (show Measurable (fun x => T z x * A x) from ht'.mul ha),lintegral_add_left (show Measurable (fun x => T z x * (A z + R*3)) from ht'.mul measurable_const),
      lintegral_mul_const _ ht',lintegral_mul_const _ (show Measurable (fun x => V z.2 x * T z x) from hv'.mul ht')]
    apply add_le_add le_rfl
    refine (add_le_add (mul_le_mul_of_nonneg_right htz (by exact bot_le))
      (mul_le_mul_of_nonneg_right htv (by exact bot_le))).trans_eq ?_
    ring
  · rw [lintegral_add_left hUm,lintegral_const_mul _ (show Measurable (fun x => A x + R*4) from ha.add measurable_const),
      lintegral_add_left ha,lintegral_const,measure_univ,mul_one]
    refine (add_le_add hU (mul_le_mul_of_nonneg_left (add_le_add hb le_rfl)
      (by exact bot_le))).trans_eq ?_
    ring

end ChaosF.Proofs
