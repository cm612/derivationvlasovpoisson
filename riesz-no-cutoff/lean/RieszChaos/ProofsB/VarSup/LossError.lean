module

public import RieszChaos.ProofsB.VarSup.LossCovRep

/-! # A uniform bound for the nonlinear covariance error -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal InnerProduct

variable {μ : Measure Phase} [IsProbabilityMeasure μ]
  {K L : Phase → Phase → ℝ} {A B : VarSupOp μ} {R S C : ℝ≥0∞}

private theorem varSup_loss_add_square (a b : ℝ≥0∞) :
    (a+b)^2 ≤ 2^2 * a^2 + 2^2 * b^2 := by
  rw [← mul_pow, ← mul_pow, two_mul, two_mul]
  rcases le_total a b with h | h
  · exact (pow_le_pow_left (add_le_add h le_rfl) 2).trans le_add_self
  · exact (pow_le_pow_left (add_le_add le_rfl h) 2).trans le_self_add

/-- Adding a uniformly bounded kernel preserves a uniform second moment
of the rows. -/
theorem varSup_loss_row_add (hk : Measurable (Function.uncurry K))
    (hrow : ∀ x, (∫⁻ y, ‖K x y‖ₑ ^ 2 ∂μ) ≤ C)
    (hl : ∀ x y, ‖L x y‖ₑ ≤ S) (x : Phase) :
    (∫⁻ y, ‖K x y + L x y‖ₑ ^ 2 ∂μ) ≤ 2^2*C + 2^2*S^2 := by
  have hm : Measurable (fun y => ‖K x y‖ₑ ^ 2) := hk.of_uncurry_left.eNorm.pow_const _
  calc
    _ ≤ ∫⁻ y, 2^2 * ‖K x y‖ₑ ^ 2 + 2^2*S^2 ∂μ := by
      refine lintegral_mono fun y => ?_
      exact (pow_le_pow_left ((eNorm_add_le _ _).trans (add_le_add le_rfl (hl x y))) 2).trans
        (varSup_loss_add_square _ _)
    _ ≤ _ := by
      rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hm,
        lintegral_const, measure_univ, mul_one]
      exact add_le_add (mul_le_mul_right (hrow x) _) le_rfl

private theorem varSup_loss_row_product (hm : Measurable (Function.uncurry K))
    (hrow : ∀ x, (∫⁻ y, ‖K x y‖ₑ ^ 2 ∂μ) ≤ C) (x z : Phase) :
    ‖∫ y, K x y * K z y ∂μ‖ₑ ≤ C+C := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have hx : Measurable (fun y => ‖K x y‖ₑ ^ 2) := hm.of_uncurry_left.eNorm.pow_const _
  calc
    _ ≤ ∫⁻ y, ‖K x y‖ₑ ^ 2 + ‖K z y‖ₑ ^ 2 ∂μ := by
      apply lintegral_mono
      intro y
      simp only [eNorm_mul, sq]
      rcases le_total ‖K x y‖ₑ ‖K z y‖ₑ with h | h
      · exact (mul_le_mul' h le_rfl).trans le_add_self
      · exact (mul_le_mul' le_rfl h).trans le_self_add
    _ ≤ _ := by
      rw [lintegral_add_left hx]
      exact add_le_add (hrow x) (hrow z)

private theorem varSup_loss_real_bound {a : ℝ} (hf : S < ⊤) (ha : ‖a‖ₑ ≤ S) :
    a ≤ S.toReal := by
  have h := ENNReal.toReal_mono hf.ne ha
  rw [toReal_eNorm, Real.norm_eq_abs] at h
  exact (le_abs_self a).trans h

/-- The covariance correction has a Schur kernel dominated by the
symmetrised first term plus a constant, uniformly on all pairs. -/
theorem varSup_loss_error (hk : VarSupUniform μ K R) (hl : VarSupUniform μ L S)
    (ha : RepresentsIntegralOperator K A) (hb : RepresentsIntegralOperator L B)
    (hC : C < ⊤) (hrow : ∀ x, (∫⁻ y, ‖K x y‖ₑ ^ 2 ∂μ) ≤ C)
    (hL : ∀ x y, ‖L x y‖ₑ ≤ S) :
    ∃ (F : Phase → Phase → ℝ) (Q : ℝ≥0∞) (M : ℝ),
      VarSupUniform μ F Q ∧ RepresentsIntegralOperator F
        ((1 + (A+B)) * (1 + (A+B))† - 1) ∧
      ∀ x z, F x z ≤ K x z + K z x + M := by
  let H := fun x z => K x z + L x z
  let D : ℝ≥0∞ := 2^2*C + 2^2*S^2
  have hD : D < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by norm_num) hC, ENNReal.mul_lt_top (by norm_num)
      (ENNReal.pow_lt_top hl.fin)⟩
  have hH : VarSupUniform μ H (R+S) := hk.add hl
  obtain ⟨hF,hrep⟩ := varSup_loss_covariance_rep hH (varSup_loss_rep_add hk hl ha hb)
  refine ⟨_,_,S.toReal + S.toReal + (D+D).toReal,hF,hrep,?_⟩
  intro x z
  have hprod := varSup_loss_row_product hH.meas (varSup_loss_row_add hk.meas hrow hL) x z
  have hp := varSup_loss_real_bound (ENNReal.add_lt_top.mpr ⟨hD,hD⟩) hprod
  have hx := varSup_loss_real_bound hl.fin (hL x z)
  have hz := varSup_loss_real_bound hl.fin (hL z x)
  change H x z + H z x + (∫ y, H x y * H z y ∂μ) ≤ _
  unfold H at hp ⊢
  linarith only [hp,hx,hz]

end RieszChaos.ProofsB
