module

public import RieszChaos.ProofsB.ZeroSub.ZsbTimeHS
public import RieszChaos.ProofsB.FlatFarContinuity

/-! # Weighted row estimate for the time integral on the limiting law -/
@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Function RieszChaos.FlatM4
open scoped ENNReal

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

theorem zsb_time_weight {a b B M : ℝ} {D : ℝ≥0∞} {w : Phase → ℝ}
    {K : ℝ → Phase → Phase → ℝ} {W : ℝ → Phase → Phase → ℝ≥0∞}
    (hm : Measurable (fun p : ℝ × Phase × Phase => K p.1 p.2.1 p.2.2))
    (hB : 0 ≤ B) (hw : ∀ z, 0 ≤ w z)
    (hi : (∫⁻ z, ENNReal.ofReal (w z ^ 2) ∂μ) ≤ ENNReal.ofReal M)
    (hd : ∀ s ∈ Icc a b, ∀ x y, ‖K s x y‖ₑ ≤ ENNReal.ofReal (B * w x) * W s y x)
    (hD : D < ⊤)
    (hW : ∀ x, (∫⁻ y, (∫⁻ s in Icc a b, W s y x)^2 ∂μ) ≤ D) :
    (∫⁻ p : Phase × Phase, (∫⁻ s in Icc a b, ‖K s p.1 p.2‖ₑ)^2 ∂μ.prod μ) ≤
      ENNReal.ofReal (B^2 * M * D.toReal) := by
  let G := fun p : Phase × Phase => ∫⁻ s in Icc a b, ‖K s p.1 p.2‖ₑ
  have hg : Measurable G := hm.eNorm.lintegral_prod_left'
  rw [lintegral_prod _ (hg.pow_const 2).aemeasurable]
  calc
    _ ≤ ∫⁻ x, (ENNReal.ofReal B ^ 2 * D) * ENNReal.ofReal (w x ^ 2) ∂μ := by
      refine lintegral_mono fun x => ?_
      have hz (y : Phase) : G (x,y) ≤ ENNReal.ofReal (B * w x) *
          (∫⁻ s in Icc a b, W s y x) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact setLIntegral_mono' measurableSet_Icc fun s hs => hd s hs x y
      calc
        _ ≤ ∫⁻ y, ENNReal.ofReal (B * w x) ^ 2 *
            (∫⁻ s in Icc a b, W s y x)^2 ∂μ := by
          refine lintegral_mono fun y => ?_
          rw [← mul_pow]
          exact pow_le_pow_left (hz y) 2
        _ ≤ ENNReal.ofReal (B * w x)^2 * D := by
          rw [lintegral_const_mul' _ _ (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne]
          exact mul_le_mul_right (hW x) _
        _ = _ := by rw [ENNReal.ofReal_mul hB, ENNReal.ofReal_pow (hw x), mul_pow]; ring
    _ ≤ (ENNReal.ofReal B ^ 2 * D) * ENNReal.ofReal M := by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_lt_top
        (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hD).ne]
      exact mul_le_mul_right hi _
    _ = _ := by
      rw [ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hD.ne,
        ENNReal.ofReal_mul (sq_nonneg B), ENNReal.ofReal_pow hB]
      ring

#print axioms zsb_time_weight

end RieszChaos.ProofsB
