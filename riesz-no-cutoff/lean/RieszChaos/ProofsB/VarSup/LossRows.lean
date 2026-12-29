module

public import RieszChaos.ProofsB.VarSup.FrameGenerator

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal

/-- The symmetric frame majorant transfers a time-integrated square bound to
both rows and columns of the absolute signed generator. -/
theorem varSup_loss_rows {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) {Φ : ℝ → ℝ → Phase → Phase} {C : ℝ≥0∞}
    (hC : C < ⊤)
    (hbound : ∀ x : Phase,
      (∫⁻ y, (∫⁻ s in Icc 0 T, varSupFrameKernel α T Φ s y x)^2 ∂vlasovMeasure f 0) ≤ C) :
    let K := varSupGenerator α T f Φ
    let μ := vlasovMeasure f 0
    ∃ D : ℝ≥0∞, D < ⊤ ∧
      (∀ x, (∫⁻ y, (∫⁻ s in Icc 0 T, ‖K s x y‖ₑ)^2 ∂μ) ≤ D) ∧
      (∀ z, (∫⁻ y, (∫⁻ s in Icc 0 T, ‖K s y z‖ₑ)^2 ∂μ) ≤ D) := by
  dsimp only
  obtain ⟨c, hc, hgen⟩ := varSup_generator_bound hf Φ
  let K := varSupGenerator α T f Φ
  let μ := vlasovMeasure f 0
  let P (x y : Phase) := ∫⁻ s in Icc 0 T, varSupFrameKernel α T Φ s x y
  have hsymm (s : ℝ) (x y : Phase) :
      varSupFrameKernel α T Φ s x y = varSupFrameKernel α T Φ s y x := by
    unfold varSupFrameKernel varSupSing
    rw [norm_sub_rev]
  have hint (x y : Phase) : (∫⁻ s in Icc 0 T, ‖K s x y‖ₑ) ≤ c * P x y := by
    unfold P
    rw [← lintegral_const_mul' c _ hc.ne]
    apply setLIntegral_mono' measurableSet_Icc
    intro s hs
    have hi : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
    rw [Real.eNorm_eq_ofReal_abs, show K = varSupGenerator α T f Φ from rfl,
      varSupGenerator_eq hi, abs_neg]
    exact hgen s hi x y
  have hc2 : c ^ 2 < ⊤ := ENNReal.pow_lt_top hc
  have hmajor (x : Phase) (g : Phase → ℝ≥0∞) (hg : ∀ y, g y ≤ c * P y x) :
      (∫⁻ y, g y ^ 2 ∂μ) ≤ c ^ 2 * C := calc
    _ ≤ ∫⁻ y, c ^ 2 * P y x ^ 2 ∂μ := lintegral_mono fun y => by
      rw [← mul_pow]
      exact pow_le_pow_left (hg y) _
    _ = c ^ 2 * ∫⁻ y, P y x ^ 2 ∂μ := lintegral_const_mul' _ _ hc2.ne
    _ ≤ c ^ 2 * C := mul_le_mul_right (hbound x) _
  refine ⟨c ^ 2 * C, ENNReal.mul_lt_top hc2 hC, ?_, ?_⟩
  · intro x
    apply hmajor x
    intro y
    refine (hint x y).trans_eq ?_
    exact congrArg (c * ·) (lintegral_congr fun s => hsymm s x y)
  · intro z
    exact hmajor z _ fun y => hint y z

end RieszChaos.ProofsB
