module

public import RieszChaos.ProofsB.M2FourthPair.FourthMoment

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.SoftUniform

open RieszChaos
open RieszChaos.ProofsB.M2PairFourth

/-! ## Row squares and Gram kernels for a symmetric separately centred kernel -/

/-- Row-square function `x ↦ ∫ H(x,y)^2 dμ(y)`. -/
noncomputable def sun_rowSq (μ : Measure Phase) (H : Phase → Phase → ℝ) (x : Phase) : ℝ :=
  ∫ y : Phase, (H x y) ^ 2 ∂μ

/-- The two-variable Gram kernel `(y,z) ↦ ∫ H(x,y) H(x,z) dμ(x)`. -/
noncomputable def sun_G (μ : Measure Phase) (H : Phase → Phase → ℝ) (y z : Phase) : ℝ :=
  ∫ x : Phase, H x y * H x z ∂μ

lemma sun_rowSq_nonneg (μ : Measure Phase) (H : Phase → Phase → ℝ) (x : Phase) :
    0 ≤ sun_rowSq μ H x :=
  integral_nonneg fun y => sq_nonneg _

lemma sun_rowSq_measurable {μ : Measure Phase} [IsProbabilityMeasure μ] {H : Phase → Phase → ℝ}
    (hHm : Measurable (Function.uncurry H)) :
    Measurable (sun_rowSq μ H) := by
  have hHm2 : Measurable (fun p : Phase × Phase => (H p.1 p.2) ^ 2) := by
    simpa [Function.uncurry] using hHm.pow_const 2
  have h := (hHm2.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  unfold sun_rowSq
  exact h

lemma sun_G_measurable {μ : Measure Phase} [IsProbabilityMeasure μ] {H : Phase → Phase → ℝ}
    (hHm : Measurable (Function.uncurry H)) :
    Measurable (Function.uncurry (sun_G μ H)) := by
  have h1 : Measurable (fun q : (Phase × Phase) × Phase => H q.2 q.1.1) := by
    have hp : Measurable (fun q : (Phase × Phase) × Phase => (q.2, q.1.1)) :=
      measurable_snd.prodMk (measurable_fst.comp measurable_fst)
    simpa [Function.uncurry, Function.comp_def] using hHm.comp hp
  have h2 : Measurable (fun q : (Phase × Phase) × Phase => H q.2 q.1.2) := by
    have hp : Measurable (fun q : (Phase × Phase) × Phase => (q.2, q.1.2)) :=
      measurable_snd.prodMk (measurable_snd.comp measurable_fst)
    simpa [Function.uncurry, Function.comp_def] using hHm.comp hp
  have h3 : Measurable (fun q : (Phase × Phase) × Phase => H q.2 q.1.1 * H q.2 q.1.2) :=
    h1.mul h2
  have h := (h3.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  unfold sun_G Function.uncurry
  exact h

lemma sun_rowSq_integrable {μ : Measure Phase} [IsProbabilityMeasure μ]
    {H : Phase → Phase → ℝ} (hHm : Measurable (Function.uncurry H))
    {R : ℝ} (hR : 0 ≤ R) (hRow : ∀ x, sun_rowSq μ H x ≤ R ^ 2) :
    Integrable (sun_rowSq μ H) μ := by
  refine integrable_of_bounded_prob (C := R ^ 2) (sun_rowSq_measurable hHm) (by positivity) (fun x => ?_)
  rw [abs_of_nonneg (sun_rowSq_nonneg μ H x)]
  exact hRow x

lemma sun_rowSq_sq_integrable {μ : Measure Phase} [IsProbabilityMeasure μ]
    {H : Phase → Phase → ℝ} (hHm : Measurable (Function.uncurry H))
    {R : ℝ} (hR : 0 ≤ R) (hRow : ∀ x, sun_rowSq μ H x ≤ R ^ 2) :
    Integrable (fun x : Phase => (sun_rowSq μ H x) ^ 2) μ := by
  refine integrable_of_bounded_prob (C := R ^ 4) ((sun_rowSq_measurable hHm).pow_const 2)
    (by positivity) (fun x => ?_)
  rw [abs_of_nonneg (sq_nonneg _)]
  have hx : 0 ≤ sun_rowSq μ H x := sun_rowSq_nonneg μ H x
  have hle : sun_rowSq μ H x ≤ R ^ 2 := hRow x
  calc (sun_rowSq μ H x) ^ 2 ≤ (R ^ 2) ^ 2 := pow_le_pow_left₀ hx hle 2
    _ = (R ^ 4) := by ring

lemma sun_rowSq_sq_integral_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {H : Phase → Phase → ℝ} (hHm : Measurable (Function.uncurry H))
    {R : ℝ} (hR : 0 ≤ R) (hRow : ∀ x, sun_rowSq μ H x ≤ R ^ 2) :
    ∫ x : Phase, (sun_rowSq μ H x) ^ 2 ∂μ ≤ R ^ 4 := by
  have hint := sun_rowSq_sq_integrable hHm hR hRow
  calc ∫ x : Phase, (sun_rowSq μ H x) ^ 2 ∂μ
      ≤ ∫ _x : Phase, R ^ 4 ∂μ := by
        refine integral_mono hint (integrable_const _) (fun x => ?_)
        have hx : 0 ≤ sun_rowSq μ H x := sun_rowSq_nonneg μ H x
        have hle : sun_rowSq μ H x ≤ R ^ 2 := hRow x
        calc (sun_rowSq μ H x) ^ 2 ≤ (R ^ 2) ^ 2 := pow_le_pow_left₀ hx hle 2
          _ = R ^ 4 := by ring
    _ = R ^ 4 := by simp

lemma sun_kernelHSSq_nonneg (μ : Measure Phase) (H : Phase → Phase → ℝ) :
    0 ≤ kernelHSSq μ H := by
  unfold kernelHSSq
  exact integral_nonneg fun x => integral_nonneg fun y => sq_nonneg _

lemma sun_kernelHSSq_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {H : Phase → Phase → ℝ} (hHm : Measurable (Function.uncurry H))
    {R : ℝ} (hR : 0 ≤ R) (hRow : ∀ x, sun_rowSq μ H x ≤ R ^ 2) :
    kernelHSSq μ H ≤ R ^ 2 := by
  have hint := sun_rowSq_integrable hHm hR hRow
  have heq : kernelHSSq μ H = ∫ x : Phase, sun_rowSq μ H x ∂μ := rfl
  rw [heq]
  calc ∫ x : Phase, sun_rowSq μ H x ∂μ
      ≤ ∫ _x : Phase, R ^ 2 ∂μ :=
        integral_mono hint (integrable_const _) (fun x => hRow x)
    _ = R ^ 2 := by simp

lemma sun_colSq_le {μ : Measure Phase} {H : Phase → Phase → ℝ}
    (hHsym : IsPointwiseSymmetricKernel H) {R : ℝ}
    (hRow : ∀ x, sun_rowSq μ H x ≤ R ^ 2) (y : Phase) :
    ∫ x : Phase, (H x y) ^ 2 ∂μ ≤ R ^ 2 := by
  have hfun : (fun x : Phase => (H x y) ^ 2) = fun x : Phase => (H y x) ^ 2 := by
    funext x; rw [hHsym x y]
  rw [hfun]
  exact hRow y

lemma sun_G_abs_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {H : Phase → Phase → ℝ} (hHm : Measurable (Function.uncurry H))
    (hHsym : IsPointwiseSymmetricKernel H)
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hRow : ∀ x, sun_rowSq μ H x ≤ R ^ 2)
    (hSup : ∀ x y, |H x y| ≤ L) (y z : Phase) :
    |sun_G μ H y z| ≤ R ^ 2 := by
  have hslice : ∀ c : Phase, Measurable (fun x : Phase => H x c) := by
    intro c
    have hp : Measurable (fun x : Phase => (x, c)) := measurable_id.prodMk measurable_const
    simpa [Function.uncurry, Function.comp_def] using hHm.comp hp
  have hint2 : ∀ c : Phase, Integrable (fun x : Phase => (H x c) ^ 2) μ := by
    intro c
    refine integrable_of_bounded_prob (C := L ^ 2) ((hslice c).pow_const 2) (by positivity) (fun x => ?_)
    rw [abs_of_nonneg (sq_nonneg _)]
    have h := hSup x c
    calc (H x c) ^ 2 = |H x c| ^ 2 := by rw [sq_abs]
      _ ≤ L ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  have hCS := RieszChaos.ProofsB.E4Inc.real_abs_integral_mul_le_gen (μ := μ)
    (f := fun x : Phase => H x y) (g := fun x : Phase => H x z)
    (hslice y).aemeasurable (hslice z).aemeasurable (hint2 y) (hint2 z)
  calc |sun_G μ H y z|
      = |∫ x : Phase, H x y * H x z ∂μ| := rfl
    _ ≤ Real.sqrt (∫ x : Phase, (H x y) ^ 2 ∂μ) *
          Real.sqrt (∫ x : Phase, (H x z) ^ 2 ∂μ) := hCS
    _ ≤ Real.sqrt (R ^ 2) * Real.sqrt (R ^ 2) := by
        refine mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        · exact sun_colSq_le hHsym hRow y
        · exact sun_colSq_le hHsym hRow z
    _ = R ^ 2 := by
        rw [Real.sqrt_sq hR]; ring

end RieszChaos.ProofsB.SoftUniform
