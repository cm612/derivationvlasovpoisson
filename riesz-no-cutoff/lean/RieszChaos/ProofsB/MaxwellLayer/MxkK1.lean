module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs

/-! # Centring of a square integrable two-point kernel: `∫∫ Q̂² ≤ ∫∫ P²` -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- The mean of `P` in its first variable, `z ↦ ∫ P(z,w) dμ(w)`. -/
noncomputable def mxkRow (μ : Measure Phase) (P : Phase → Phase → ℝ) (z : Phase) : ℝ :=
  ∫ w, P z w ∂μ

/-- The mean of `P` in its second variable, `z' ↦ ∫ P(w,z') dμ(w)`. -/
noncomputable def mxkCol (μ : Measure Phase) (P : Phase → Phase → ℝ) (z' : Phase) : ℝ :=
  ∫ w, P w z' ∂μ

/-- The double mean of `P`. -/
noncomputable def mxkMean (μ : Measure Phase) (P : Phase → Phase → ℝ) : ℝ :=
  ∫ w, mxkRow μ P w ∂μ

lemma mxk_sep_eq (μ : Measure Phase) (P : Phase → Phase → ℝ) (z z' : Phase) :
    separatelyCentredKernel μ P z z' =
      P z z' - mxkRow μ P z - mxkCol μ P z' + mxkMean μ P := by
  simp only [separatelyCentredKernel, mxkRow, mxkCol, mxkMean]

lemma mxk_row_integrable {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P : Phase → Phase → ℝ} (hP : Integrable (Function.uncurry P) (μ.prod μ)) :
    Integrable (mxkRow μ P) μ :=
  hP.integral_prod_left

lemma mxk_col_integrable {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P : Phase → Phase → ℝ} (hP : Integrable (Function.uncurry P) (μ.prod μ)) :
    Integrable (mxkCol μ P) μ := by
  exact hP.integral_prod_right

lemma mxk_mean_eq_col {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P : Phase → Phase → ℝ} (hP : Integrable (Function.uncurry P) (μ.prod μ)) :
    ∫ z', mxkCol μ P z' ∂μ = mxkMean μ P := by
  unfold mxkCol mxkMean mxkRow
  exact (integral_integral_swap hP).symm

lemma mxk_measurable_row {μ : Measure Phase} [IsProbabilityMeasure μ] {P : Phase → Phase → ℝ}
    (hPm : Measurable (Function.uncurry P)) : Measurable (mxkRow μ P) := by
  unfold mxkRow
  exact (hPm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

lemma mxk_measurable_col {μ : Measure Phase} [IsProbabilityMeasure μ] {P : Phase → Phase → ℝ}
    (hPm : Measurable (Function.uncurry P)) : Measurable (mxkCol μ P) := by
  unfold mxkCol
  have hsw : Measurable (fun p : Phase × Phase => P p.2 p.1) := hPm.comp measurable_swap
  exact (hsw.stronglyMeasurable.integral_prod_right (ν := μ)).measurable

/-- Jensen for a probability measure: `(∫ g)² ≤ ∫ g²`. -/
lemma mxk_sq_integral_le {μ : Measure Phase} [IsProbabilityMeasure μ] {g : Phase → ℝ}
    (hg : Integrable g μ) (hg2 : Integrable (fun w => g w ^ 2) μ) :
    (∫ w, g w ∂μ) ^ 2 ≤ ∫ w, g w ^ 2 ∂μ := by
  set c := ∫ w, g w ∂μ with hc
  have hnn : 0 ≤ ∫ w, (g w - c) ^ 2 ∂μ := integral_nonneg fun w => sq_nonneg _
  have hexp : ∫ w, (g w - c) ^ 2 ∂μ = ∫ w, g w ^ 2 ∂μ - c ^ 2 := by
    have h1 : ∀ w, (g w - c) ^ 2 = g w ^ 2 - 2 * c * g w + c ^ 2 := fun w => by ring
    simp_rw [h1]
    have hi1 : Integrable (fun w => g w ^ 2 - 2 * c * g w) μ :=
      hg2.sub (hg.const_mul (2 * c))
    rw [integral_add hi1 (integrable_const _), integral_sub hg2 (hg.const_mul (2 * c)),
      integral_const_mul, integral_const]
    simp [hc]
    ring
  linarith

lemma mxk_mean_sq_integrable_fst {μ : Measure Phase} [IsProbabilityMeasure μ]
    {g : Phase → ℝ} (hg : Integrable (fun z => g z ^ 2) μ) :
    Integrable (fun p : Phase × Phase => g p.1 ^ 2) (μ.prod μ) :=
  hg.comp_fst μ

lemma mxk_mean_sq_integrable_snd {μ : Measure Phase} [IsProbabilityMeasure μ]
    {g : Phase → ℝ} (hg : Integrable (fun z => g z ^ 2) μ) :
    Integrable (fun p : Phase × Phase => g p.2 ^ 2) (μ.prod μ) :=
  hg.comp_snd μ

/-- The row mean is square integrable when the sections are. -/
lemma mxk_row_sq_integrable {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P : Phase → Phase → ℝ} (hPm : Measurable (Function.uncurry P))
    (hP2 : Integrable (fun p : Phase × Phase => P p.1 p.2 ^ 2) (μ.prod μ))
    (hrow : ∀ z, Integrable (fun w => P z w) μ)
    (hsec2 : ∀ z, Integrable (fun w => P z w ^ 2) μ) :
    Integrable (fun z => mxkRow μ P z ^ 2) μ := by
  have hA : Integrable (fun z => ∫ w, P z w ^ 2 ∂μ) μ := hP2.integral_prod_left
  refine Integrable.mono' hA ?_ ?_
  · exact ((mxk_measurable_row hPm).pow_const 2).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact mxk_sq_integral_le (hrow z) (hsec2 z)

lemma mxk_col_sq_integrable {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P : Phase → Phase → ℝ} (hPm : Measurable (Function.uncurry P))
    (hP2 : Integrable (fun p : Phase × Phase => P p.1 p.2 ^ 2) (μ.prod μ))
    (hcol : ∀ z', Integrable (fun w => P w z') μ)
    (hsec2 : ∀ z', Integrable (fun w => P w z' ^ 2) μ) :
    Integrable (fun z' => mxkCol μ P z' ^ 2) μ := by
  have hA : Integrable (fun z' => ∫ w, P w z' ^ 2 ∂μ) μ := by
    exact hP2.integral_prod_right
  refine Integrable.mono' hA ?_ ?_
  · exact ((mxk_measurable_col hPm).pow_const 2).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z' => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact mxk_sq_integral_le (hcol z') (hsec2 z')

/-- The centred kernel has zero integral in its second variable. -/
lemma mxk_sep_row_zero {μ : Measure Phase} [IsProbabilityMeasure μ] {P : Phase → Phase → ℝ}
    (hP : Integrable (Function.uncurry P) (μ.prod μ))
    (hrow : ∀ z, Integrable (fun w => P z w) μ) (z : Phase) :
    ∫ z', separatelyCentredKernel μ P z z' ∂μ = 0 := by
  simp_rw [mxk_sep_eq]
  have hf1 : Integrable (fun z' => P z z' - mxkRow μ P z) μ := (hrow z).sub (integrable_const _)
  have hf2 : Integrable (fun z' => P z z' - mxkRow μ P z - mxkCol μ P z') μ :=
    hf1.sub (mxk_col_integrable hP)
  have hr : ∫ z', P z z' ∂μ = mxkRow μ P z := rfl
  have hc : ∫ z', mxkCol μ P z' ∂μ = mxkMean μ P := mxk_mean_eq_col hP
  rw [integral_add hf2 (integrable_const _), integral_sub hf1 (mxk_col_integrable hP),
    integral_sub (hrow z) (integrable_const _), hc, hr]
  simp

/-- The centred kernel has zero integral in its first variable. -/
lemma mxk_sep_col_zero {μ : Measure Phase} [IsProbabilityMeasure μ] {P : Phase → Phase → ℝ}
    (hP : Integrable (Function.uncurry P) (μ.prod μ))
    (hcol : ∀ z', Integrable (fun w => P w z') μ) (z' : Phase) :
    ∫ z, separatelyCentredKernel μ P z z' ∂μ = 0 := by
  simp_rw [mxk_sep_eq]
  have hf1 : Integrable (fun z => P z z' - mxkRow μ P z) μ :=
    (hcol z').sub (mxk_row_integrable hP)
  have hf2 : Integrable (fun z => P z z' - mxkRow μ P z - mxkCol μ P z') μ :=
    hf1.sub (integrable_const _)
  have hr : ∫ z, P z z' ∂μ = mxkCol μ P z' := rfl
  have hc : ∫ z, mxkRow μ P z ∂μ = mxkMean μ P := rfl
  rw [integral_add hf2 (integrable_const _), integral_sub hf1 (integrable_const _),
    integral_sub (hcol z') (mxk_row_integrable hP), hc, hr]
  simp

/-- Integrability of the square of the centred kernel. -/
lemma mxk_sep_sq_integrable {μ : Measure Phase} [IsProbabilityMeasure μ] {P : Phase → Phase → ℝ}
    (hPm : Measurable (Function.uncurry P))
    (hP2 : Integrable (fun p : Phase × Phase => P p.1 p.2 ^ 2) (μ.prod μ))
    (hrow : ∀ z, Integrable (fun w => P z w) μ)
    (hsec2 : ∀ z, Integrable (fun w => P z w ^ 2) μ)
    (hcol : ∀ z', Integrable (fun w => P w z') μ)
    (hcol2 : ∀ z', Integrable (fun w => P w z' ^ 2) μ) :
    Integrable (fun p : Phase × Phase => separatelyCentredKernel μ P p.1 p.2 ^ 2) (μ.prod μ) := by
  have hB : Integrable (fun p : Phase × Phase =>
      4 * (P p.1 p.2 ^ 2 + mxkRow μ P p.1 ^ 2 + mxkCol μ P p.2 ^ 2 + mxkMean μ P ^ 2))
      (μ.prod μ) := by
    have h1 := hP2.add (mxk_mean_sq_integrable_fst (mxk_row_sq_integrable hPm hP2 hrow hsec2))
    have h2 := h1.add (mxk_mean_sq_integrable_snd (mxk_col_sq_integrable hPm hP2 hcol hcol2))
    exact (h2.add (integrable_const _)).const_mul 4
  refine Integrable.mono' hB ?_ ?_
  · have hmeas : Measurable (fun p : Phase × Phase => separatelyCentredKernel μ P p.1 p.2) := by
      simp_rw [mxk_sep_eq]
      refine ((hPm.sub ((mxk_measurable_row hPm).comp measurable_fst)).sub
        ((mxk_measurable_col hPm).comp measurable_snd)).add measurable_const
    exact (hmeas.pow_const 2).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mxk_sep_eq]
    have key : ∀ a b c d : ℝ, (a - b - c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
      intro a b c d
      nlinarith [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (a - d), sq_nonneg (c - b),
        sq_nonneg (b + d), sq_nonneg (c + d)]
    exact key _ _ _ _

/-- Product of two functions with square integrable squares is integrable. -/
lemma mxk_mul_integrable {μ ν : Measure Phase} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f g : Phase × Phase → ℝ} (hf : Integrable (fun p => f p ^ 2) (μ.prod ν))
    (hg : Integrable (fun p => g p ^ 2) (μ.prod ν))
    (hfm : AEStronglyMeasurable f (μ.prod ν)) (hgm : AEStronglyMeasurable g (μ.prod ν)) :
    Integrable (fun p => f p * g p) (μ.prod ν) := by
  refine Integrable.mono' ((hf.add hg).const_mul (1 / 2)) (hfm.mul hgm) ?_
  refine Filter.Eventually.of_forall fun p => ?_
  rw [Real.norm_eq_abs, abs_mul]
  simp only [Pi.add_apply]
  have h := two_mul_le_add_sq |f p| |g p|
  rw [sq_abs, sq_abs] at h
  nlinarith [h]

lemma mxk_sep_measurable {μ : Measure Phase} [IsProbabilityMeasure μ] {P : Phase → Phase → ℝ}
    (hPm : Measurable (Function.uncurry P)) :
    Measurable (fun p : Phase × Phase => separatelyCentredKernel μ P p.1 p.2) := by
  simp_rw [mxk_sep_eq]
  exact ((hPm.sub ((mxk_measurable_row hPm).comp measurable_fst)).sub
    ((mxk_measurable_col hPm).comp measurable_snd)).add measurable_const

lemma mxk_sep_integrable {μ : Measure Phase} [IsProbabilityMeasure μ] {P : Phase → Phase → ℝ}
    (hP : Integrable (Function.uncurry P) (μ.prod μ)) :
    Integrable (fun p : Phase × Phase => separatelyCentredKernel μ P p.1 p.2) (μ.prod μ) := by
  have e : (fun p : Phase × Phase => separatelyCentredKernel μ P p.1 p.2) =
      fun p => P p.1 p.2 - mxkRow μ P p.1 - mxkCol μ P p.2 + mxkMean μ P :=
    funext fun p => mxk_sep_eq μ P p.1 p.2
  rw [e]
  exact (((hP.sub ((mxk_row_integrable hP).comp_fst μ)).sub
    ((mxk_col_integrable hP).comp_snd μ))).add (integrable_const _)

lemma mxk_sep_prod_zero {μ : Measure Phase} [IsProbabilityMeasure μ] {P : Phase → Phase → ℝ}
    (hP : Integrable (Function.uncurry P) (μ.prod μ))
    (hrow : ∀ z, Integrable (fun w => P z w) μ) :
    ∫ p : Phase × Phase, separatelyCentredKernel μ P p.1 p.2 ∂(μ.prod μ) = 0 := by
  rw [integral_prod _ (mxk_sep_integrable hP)]
  simp only [mxk_sep_row_zero hP hrow, integral_zero]

lemma mxk_sep_mul_row_zero {μ : Measure Phase} [IsProbabilityMeasure μ] {P : Phase → Phase → ℝ}
    (hPm : Measurable (Function.uncurry P))
    (hP : Integrable (Function.uncurry P) (μ.prod μ))
    (hP2 : Integrable (fun p : Phase × Phase => P p.1 p.2 ^ 2) (μ.prod μ))
    (hrow : ∀ z, Integrable (fun w => P z w) μ)
    (hsec2 : ∀ z, Integrable (fun w => P z w ^ 2) μ)
    (hcol : ∀ z', Integrable (fun w => P w z') μ)
    (hcol2 : ∀ z', Integrable (fun w => P w z' ^ 2) μ) :
    ∫ p : Phase × Phase, separatelyCentredKernel μ P p.1 p.2 * mxkRow μ P p.1 ∂(μ.prod μ) = 0 := by
  have hint : Integrable (fun p : Phase × Phase =>
      separatelyCentredKernel μ P p.1 p.2 * mxkRow μ P p.1) (μ.prod μ) :=
    mxk_mul_integrable (mxk_sep_sq_integrable hPm hP2 hrow hsec2 hcol hcol2)
      (mxk_mean_sq_integrable_fst (mxk_row_sq_integrable hPm hP2 hrow hsec2))
      (mxk_sep_measurable hPm).aestronglyMeasurable
      (((mxk_measurable_row hPm).comp measurable_fst).aestronglyMeasurable)
  rw [integral_prod _ hint]
  simp only [integral_mul_const, mxk_sep_row_zero hP hrow, zero_mul, integral_zero]

lemma mxk_sep_mul_col_zero {μ : Measure Phase} [IsProbabilityMeasure μ] {P : Phase → Phase → ℝ}
    (hPm : Measurable (Function.uncurry P))
    (hP : Integrable (Function.uncurry P) (μ.prod μ))
    (hP2 : Integrable (fun p : Phase × Phase => P p.1 p.2 ^ 2) (μ.prod μ))
    (hrow : ∀ z, Integrable (fun w => P z w) μ)
    (hsec2 : ∀ z, Integrable (fun w => P z w ^ 2) μ)
    (hcol : ∀ z', Integrable (fun w => P w z') μ)
    (hcol2 : ∀ z', Integrable (fun w => P w z' ^ 2) μ) :
    ∫ p : Phase × Phase, separatelyCentredKernel μ P p.1 p.2 * mxkCol μ P p.2 ∂(μ.prod μ) = 0 := by
  have hint : Integrable (fun p : Phase × Phase =>
      separatelyCentredKernel μ P p.1 p.2 * mxkCol μ P p.2) (μ.prod μ) :=
    mxk_mul_integrable (mxk_sep_sq_integrable hPm hP2 hrow hsec2 hcol hcol2)
      (mxk_mean_sq_integrable_snd (mxk_col_sq_integrable hPm hP2 hcol hcol2))
      (mxk_sep_measurable hPm).aestronglyMeasurable
      (((mxk_measurable_col hPm).comp measurable_snd).aestronglyMeasurable)
  rw [integral_prod_symm _ hint]
  simp only [integral_mul_const, mxk_sep_col_zero hP hcol, zero_mul, integral_zero]

lemma mxk_sep_sq_le {μ : Measure Phase} [IsProbabilityMeasure μ] {P : Phase → Phase → ℝ}
    (hPm : Measurable (Function.uncurry P))
    (hP : Integrable (Function.uncurry P) (μ.prod μ))
    (hP2 : Integrable (fun p : Phase × Phase => P p.1 p.2 ^ 2) (μ.prod μ))
    (hrow : ∀ z, Integrable (fun w => P z w) μ)
    (hsec2 : ∀ z, Integrable (fun w => P z w ^ 2) μ)
    (hcol : ∀ z', Integrable (fun w => P w z') μ)
    (hcol2 : ∀ z', Integrable (fun w => P w z' ^ 2) μ) :
    ∫ p : Phase × Phase, separatelyCentredKernel μ P p.1 p.2 ^ 2 ∂(μ.prod μ) ≤
      ∫ p : Phase × Phase, P p.1 p.2 ^ 2 ∂(μ.prod μ) := by
  have hS2 := mxk_sep_sq_integrable hPm hP2 hrow hsec2 hcol hcol2
  have hA : Integrable (fun p : Phase × Phase =>
      separatelyCentredKernel μ P p.1 p.2 * mxkRow μ P p.1) (μ.prod μ) :=
    mxk_mul_integrable hS2 (mxk_mean_sq_integrable_fst (mxk_row_sq_integrable hPm hP2 hrow hsec2))
      (mxk_sep_measurable hPm).aestronglyMeasurable
      (((mxk_measurable_row hPm).comp measurable_fst).aestronglyMeasurable)
  have hB : Integrable (fun p : Phase × Phase =>
      separatelyCentredKernel μ P p.1 p.2 * mxkCol μ P p.2) (μ.prod μ) :=
    mxk_mul_integrable hS2 (mxk_mean_sq_integrable_snd (mxk_col_sq_integrable hPm hP2 hcol hcol2))
      (mxk_sep_measurable hPm).aestronglyMeasurable
      (((mxk_measurable_col hPm).comp measurable_snd).aestronglyMeasurable)
  have hC : Integrable (fun p : Phase × Phase =>
      separatelyCentredKernel μ P p.1 p.2 * mxkMean μ P) (μ.prod μ) :=
    (mxk_sep_integrable hP).mul_const _
  have hR2 : Integrable (fun p : Phase × Phase =>
      (mxkRow μ P p.1 + mxkCol μ P p.2 - mxkMean μ P) ^ 2) (μ.prod μ) := by
    have hB' : Integrable (fun p : Phase × Phase => 3 * (mxkRow μ P p.1 ^ 2 + mxkCol μ P p.2 ^ 2
        + mxkMean μ P ^ 2)) (μ.prod μ) := by
      have h1 := (mxk_mean_sq_integrable_fst (mxk_row_sq_integrable hPm hP2 hrow hsec2)).add
        (mxk_mean_sq_integrable_snd (mxk_col_sq_integrable hPm hP2 hcol hcol2))
      exact (h1.add (integrable_const _)).const_mul 3
    refine Integrable.mono' hB' ?_ ?_
    · exact (((((mxk_measurable_row hPm).comp measurable_fst).add
        ((mxk_measurable_col hPm).comp measurable_snd)).sub measurable_const).pow_const 2
          ).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (mxkRow μ P p.1 - mxkCol μ P p.2),
        sq_nonneg (mxkRow μ P p.1 + mxkMean μ P), sq_nonneg (mxkCol μ P p.2 + mxkMean μ P)]
  have e : (fun p : Phase × Phase => separatelyCentredKernel μ P p.1 p.2 *
      (mxkRow μ P p.1 + mxkCol μ P p.2 - mxkMean μ P)) =
      fun p => (separatelyCentredKernel μ P p.1 p.2 * mxkRow μ P p.1 +
        separatelyCentredKernel μ P p.1 p.2 * mxkCol μ P p.2) -
        separatelyCentredKernel μ P p.1 p.2 * mxkMean μ P :=
    funext fun p => by ring
  have hAB : Integrable (fun p : Phase × Phase => separatelyCentredKernel μ P p.1 p.2 *
      mxkRow μ P p.1 + separatelyCentredKernel μ P p.1 p.2 * mxkCol μ P p.2) (μ.prod μ) :=
    hA.add hB
  have hSRi : Integrable (fun p : Phase × Phase => separatelyCentredKernel μ P p.1 p.2 *
      (mxkRow μ P p.1 + mxkCol μ P p.2 - mxkMean μ P)) (μ.prod μ) := by
    rw [e]
    exact hAB.sub hC
  have hsepR : ∫ p : Phase × Phase, separatelyCentredKernel μ P p.1 p.2 *
      (mxkRow μ P p.1 + mxkCol μ P p.2 - mxkMean μ P) ∂(μ.prod μ) = 0 := by
    rw [e, integral_sub hAB hC, integral_add hA hB, integral_mul_const,
      mxk_sep_prod_zero hP hrow, mxk_sep_mul_row_zero hPm hP hP2 hrow hsec2 hcol hcol2,
      mxk_sep_mul_col_zero hPm hP hP2 hrow hsec2 hcol hcol2]
    simp
  have hexp : (fun p : Phase × Phase => P p.1 p.2 ^ 2) = fun p =>
      separatelyCentredKernel μ P p.1 p.2 ^ 2 +
        2 * (separatelyCentredKernel μ P p.1 p.2 *
          (mxkRow μ P p.1 + mxkCol μ P p.2 - mxkMean μ P)) +
        (mxkRow μ P p.1 + mxkCol μ P p.2 - mxkMean μ P) ^ 2 :=
    funext fun p => by rw [mxk_sep_eq]; ring
  have hfirst : Integrable (fun p : Phase × Phase => separatelyCentredKernel μ P p.1 p.2 ^ 2 +
      2 * (separatelyCentredKernel μ P p.1 p.2 *
        (mxkRow μ P p.1 + mxkCol μ P p.2 - mxkMean μ P))) (μ.prod μ) :=
    hS2.add (hSRi.const_mul 2)
  rw [hexp, integral_add hfirst hR2, integral_add hS2 (hSRi.const_mul 2), integral_const_mul,
    hsepR]
  have : 0 ≤ ∫ p : Phase × Phase, (mxkRow μ P p.1 + mxkCol μ P p.2 - mxkMean μ P) ^ 2
      ∂(μ.prod μ) := integral_nonneg fun p => sq_nonneg _
  linarith

end RieszChaos.ProofsB.Mxw
