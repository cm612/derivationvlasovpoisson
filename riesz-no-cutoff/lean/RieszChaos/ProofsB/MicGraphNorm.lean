module

public import CoulombCutoff.Infra.Probability.GLZ
public import CoulombCutoff.Infra.Probability.Undecouple
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Norm comparisons for the Giné--Latała--Zinn bound (`eq:graph`, M5, part 1)

For a probability measure `μ` and a measurable kernel `H`, the Hilbert--Schmidt norm
`HNorm2 μ H` and the operator norm `opNormL2 μ H` of `CoulombCutoff.Infra.Probability.Norms`
are both bounded by the row norm `rowNorm μ H = sup_z ‖H(z,·)‖_{L²(μ)}`. These comparisons turn
the four-term GLZ bound into a bound by the row norm and the sup norm.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace RieszChaos.ProofsB

open CoulombCutoff

universe u

/-- The square of the `L²` seminorm is the integral of the squared enorm. -/
lemma mic_eLpNorm_two_sq {β : Type u} [MeasurableSpace β] (ν : Measure β) (f : β → ℝ)
    (hf : AEStronglyMeasurable f ν) :
    eLpNorm f 2 ν ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The row norm dominates each row. -/
lemma mic_row_le {α : Type} [MeasurableSpace α] (μ : Measure α) (H : α → α → ℝ) (z : α) :
    eLpNorm (fun z' => H z z') 2 μ ≤ rowNorm μ H :=
  le_iSup (fun z => eLpNorm (fun z' => H z z') 2 μ) z

/-- Square roots are monotone on `ℝ≥0∞`: `a² ≤ b²` forces `a ≤ b`. -/
lemma mic_le_of_sq_le {a b : ℝ≥0∞} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  have key : ∀ x : ℝ≥0∞, x = (x ^ 2) ^ (2⁻¹ : ℝ) := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  calc a = (a ^ 2) ^ (2⁻¹ : ℝ) := key a
    _ ≤ (b ^ 2) ^ (2⁻¹ : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)
    _ = b := (key b).symm

/-- Hilbert--Schmidt norm bounded by the row norm for a probability measure. -/
lemma mic_HNorm2_le {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (H : α → α → ℝ) (hm : Measurable (Function.uncurry H)) :
    HNorm2 μ H ≤ rowNorm μ H := by
  have hm' : Measurable (fun p : α × α => H p.1 p.2) := hm
  have hsq : HNorm2 μ H ^ 2 ≤ rowNorm μ H ^ 2 := by
    unfold HNorm2
    rw [mic_eLpNorm_two_sq _ _ hm'.aestronglyMeasurable]
    rw [lintegral_prod _ (hm'.eNorm.pow_const 2).aemeasurable]
    calc ∫⁻ a, ∫⁻ b, ‖H a b‖ₑ ^ 2 ∂μ ∂μ
        = ∫⁻ a, eLpNorm (fun b => H a b) 2 μ ^ 2 ∂μ := by
          congr 1; ext a
          have hma : Measurable (fun b => H a b) := hm.comp (measurable_const.prodMk measurable_id)
          rw [mic_eLpNorm_two_sq μ (fun b => H a b) hma.aestronglyMeasurable]
      _ ≤ ∫⁻ _a, rowNorm μ H ^ 2 ∂μ :=
          lintegral_mono fun a => pow_le_pow_left₀ (by positivity) (mic_row_le μ H a) 2
      _ = rowNorm μ H ^ 2 := by simp
  exact mic_le_of_sq_le hsq

/-- Operator norm bounded by the row norm for a probability measure. -/
lemma mic_opNormL2_le {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (H : α → α → ℝ) (hm : Measurable (Function.uncurry H)) :
    opNormL2 μ H ≤ rowNorm μ H := by
  have hm' : ∀ z : α, Measurable (fun z' : α => H z z') := fun z =>
    hm.comp (measurable_const.prodMk measurable_id)
  unfold opNormL2
  refine iSup_le fun g => iSup_le fun hg => iSup_le fun hgn => ?_
  have hpt : ∀ z : α, ‖∫ z', H z z' * g z' ∂μ‖ₑ ≤ rowNorm μ H := by
    intro z
    refine le_trans (enorm_integral_le_lintegral_enorm _) ?_
    have hH : AEMeasurable (fun z' => ‖H z z'‖ₑ) μ := (hm' z).enorm.aemeasurable
    have hG : AEMeasurable (fun z' => ‖g z'‖ₑ) μ := hg.enorm.aemeasurable
    have hhold : (2 : ℝ).HolderConjugate 2 := by
      rw [Real.holderConjugate_iff]; norm_num
    have hH' := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hhold hH hG
    have e1 : ∫⁻ z', ‖H z z' * g z'‖ₑ ∂μ = ∫⁻ z', ‖H z z'‖ₑ * ‖g z'‖ₑ ∂μ := by
      congr 1; ext z'; rw [enorm_mul]
    rw [e1]
    refine le_trans hH' ?_
    have hA := mic_row_le μ H z
    have hB := hgn
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      (hm' z).aestronglyMeasurable] at hA
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hg.aestronglyMeasurable] at hB
    simp only [ENNReal.toReal_ofNat] at hA hB
    have hp : (1 / (2 : ℝ)) = (2 : ℝ)⁻¹ := by norm_num
    calc (∫⁻ z', ‖H z z'‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
          (∫⁻ z', ‖g z'‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
        ≤ rowNorm μ H * 1 := mul_le_mul' hA hB
      _ = rowNorm μ H := mul_one _
  have hF : Measurable (Function.uncurry fun z z' : α => H z z' * g z') :=
    hm.mul (hg.comp measurable_snd)
  have hmeas : AEStronglyMeasurable (fun z => ∫ z', H z z' * g z' ∂μ) μ :=
    (hF.stronglyMeasurable.integral_prod_right' (ν := μ)).aestronglyMeasurable
  refine le_trans (eLpNorm_le_of_ae_eNorm_bound (C := rowNorm μ H) hmeas
    (Filter.Eventually.of_forall hpt)) ?_
  simp
