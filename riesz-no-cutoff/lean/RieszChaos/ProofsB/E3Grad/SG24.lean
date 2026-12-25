module

public import RieszChaos.ProofsB.E3Grad.SG23

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma continuous_slice_fst {F : ℝ × (Phase × Phase) → ℝ} (hF : Continuous F)
    (u : ℝ) (z' : Phase) :
    Continuous (fun w : Phase => F (u, (w, z'))) := by
  have hm : Continuous (fun w : Phase => ((u, (w, z')) : ℝ × (Phase × Phase))) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  exact hF.comp hm

lemma continuous_slice_snd {F : ℝ × (Phase × Phase) → ℝ} (hF : Continuous F)
    (u : ℝ) (z : Phase) :
    Continuous (fun w : Phase => F (u, (z, w))) := by
  have hm : Continuous (fun w : Phase => ((u, (z, w)) : ℝ × (Phase × Phase))) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  exact hF.comp hm

set_option maxHeartbeats 790000 in
lemma compKernel_sub_eq {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K Q1 Q2 : ℝ → Phase → Phase → ℝ} {CK CQ1 CQ2 : ℝ}
    (hCK0 : 0 ≤ CK) (hCQ10 : 0 ≤ CQ1) (hCQ20 : 0 ≤ CQ2)
    (hKcont : Continuous (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2))
    (hQ1cont : Continuous (fun q : ℝ × (Phase × Phase) => Q1 q.1 q.2.1 q.2.2))
    (hQ2cont : Continuous (fun q : ℝ × (Phase × Phase) => Q2 q.1 q.2.1 q.2.2))
    (hKb : ∀ u z z', |K u z z'| ≤ CK)
    (hQ1b : ∀ u z z', |Q1 u z z'| ≤ CQ1)
    (hQ2b : ∀ u z z', |Q2 u z z'| ≤ CQ2)
    (u : ℝ) (z z' : Phase) :
    compKernel μ K (fun u z z' => Q1 u z z' - Q2 u z z') u z z' =
      compKernel μ K Q1 u z z' - compKernel μ K Q2 u z z' := by
  have hint_adj1 : Integrable (fun w : Phase => K u w z * Q1 u w z') μ := by
    have hc : Continuous (fun w : Phase => K u w z * Q1 u w z') :=
      (continuous_slice_fst hKcont u z).mul (continuous_slice_fst hQ1cont u z')
    refine Integrable.of_bound hc.aestronglyMeasurable (CK * CQ1) ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hKb u w z) (hQ1b u w z') (abs_nonneg _) hCK0
  have hint_adj2 : Integrable (fun w : Phase => K u w z * Q2 u w z') μ := by
    have hc : Continuous (fun w : Phase => K u w z * Q2 u w z') :=
      (continuous_slice_fst hKcont u z).mul (continuous_slice_fst hQ2cont u z')
    refine Integrable.of_bound hc.aestronglyMeasurable (CK * CQ2) ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hKb u w z) (hQ2b u w z') (abs_nonneg _) hCK0
  have hint_right1 : Integrable (fun w : Phase => Q1 u z w * K u w z') μ := by
    have hc : Continuous (fun w : Phase => Q1 u z w * K u w z') :=
      (continuous_slice_snd hQ1cont u z).mul (continuous_slice_fst hKcont u z')
    refine Integrable.of_bound hc.aestronglyMeasurable (CQ1 * CK) ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hQ1b u z w) (hKb u w z') (abs_nonneg _) hCQ10
  have hint_right2 : Integrable (fun w : Phase => Q2 u z w * K u w z') μ := by
    have hc : Continuous (fun w : Phase => Q2 u z w * K u w z') :=
      (continuous_slice_snd hQ2cont u z).mul (continuous_slice_fst hKcont u z')
    refine Integrable.of_bound hc.aestronglyMeasurable (CQ2 * CK) ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hQ2b u z w) (hKb u w z') (abs_nonneg _) hCQ20
  have hadj : (∫ w : Phase, K u w z * (Q1 u w z' - Q2 u w z') ∂μ) =
      (∫ w : Phase, K u w z * Q1 u w z' ∂μ) -
        (∫ w : Phase, K u w z * Q2 u w z' ∂μ) := by
    have hEq : (fun w : Phase => K u w z * (Q1 u w z' - Q2 u w z')) =
        fun w : Phase => K u w z * Q1 u w z' - K u w z * Q2 u w z' := by
      funext w; ring
    rw [hEq]
    exact integral_sub hint_adj1 hint_adj2
  have hright : (∫ w : Phase, (Q1 u z w - Q2 u z w) * K u w z' ∂μ) =
      (∫ w : Phase, Q1 u z w * K u w z' ∂μ) -
        (∫ w : Phase, Q2 u z w * K u w z' ∂μ) := by
    have hEq : (fun w : Phase => (Q1 u z w - Q2 u z w) * K u w z') =
        fun w : Phase => Q1 u z w * K u w z' - Q2 u z w * K u w z' := by
      funext w; ring
    rw [hEq]
    exact integral_sub hint_right1 hint_right2
  unfold compKernel
  rw [hadj, hright]
  ring

set_option maxHeartbeats 790000 in
lemma gradNorm_bSource_timeIntegral_le_const (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    {a0 b0 : ℝ} (ha0 : 0 ≤ a0) (hbT : b0 ≤ T0) (hab : a0 ≤ b0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z z' : Phase,
      gradNormKernel (fun z z' =>
        ∫ v in a0..b0, SoftGrad.bSourceKernel χ d f Φ v z z') z z' ≤ B := by
  obtain ⟨D, hD0, hD⟩ := bSource_fderiv_snd_fixed_norm_le hb hΦ
  have hpow : 0 < d ^ 3 := by positivity
  have hDdiv0 : 0 ≤ D / d ^ 3 := div_nonneg hD0 hpow.le
  refine ⟨D / d ^ 3 * T0, mul_nonneg hDdiv0 hb.hT0.le, fun z z' => ?_⟩
  have hder := bSource_timeIntegral_hasFDerivAt hb hΦ hd0 hd1 ha0 hbT hab z z'
  unfold gradNormKernel
  rw [hder.fderiv]
  calc ‖∫ v in a0..b0,
        fderiv ℝ (fun x : Phase => SoftGrad.bSourceKernel χ d f Φ v x z') z‖
      ≤ (D / d ^ 3) * |b0 - a0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
        intro v hv
        rw [Set.uIoc_of_le hab] at hv
        have hvS : v ∈ softTimeInterval T0 :=
          ⟨le_trans ha0 (le_of_lt hv.1), le_trans hv.2 hbT⟩
        exact hD d hd0 hd1 v hvS z z'
    _ = (D / d ^ 3) * (b0 - a0) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    _ ≤ (D / d ^ 3) * T0 := by
        refine mul_le_mul_of_nonneg_left ?_ hDdiv0
        linarith

set_option maxHeartbeats 790000 in
lemma gradNorm_timeIntegrated_comp_le_const
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K Q : ℝ → Phase → Phase → ℝ} {CK CQ DK DQ : ℝ}
    (hCK0 : 0 ≤ CK) (hCQ0 : 0 ≤ CQ) (hDK0 : 0 ≤ DK) (hDQ0 : 0 ≤ DQ)
    (hKcont : Continuous (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2))
    (hQcont : Continuous (fun q : ℝ × (Phase × Phase) => Q q.1 q.2.1 q.2.2))
    (hKdiff : ∀ u : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase => K u p.1 p.2))
    (hQdiff : ∀ u : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase => Q u p.1 p.2))
    (hKb : ∀ u z z', |K u z z'| ≤ CK)
    (hQb : ∀ u z z', |Q u z z'| ≤ CQ)
    (hKD : ∀ u (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => K u q.1 q.2) p‖ ≤ DK)
    (hQD : ∀ u (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => Q u q.1 q.2) p‖ ≤ DQ)
    {a0 b0 : ℝ} (hab : a0 ≤ b0) (z z' : Phase) :
    gradNormKernel (timeIntegratedKernel (compKernel μ K Q) a0 b0) z z' ≤
      (CQ * DK + CK * DQ) * (b0 - a0) := by
  have hder := hasFDerivAt_timeIntegrated_comp (μ := μ)
    hCK0 hCQ0 hDK0 hDQ0 hKcont hQcont hKdiff hQdiff hKb hQb hKD hQD hab z z'
  unfold gradNormKernel
  rw [hder.fderiv]
  calc ‖∫ u in a0..b0, compDerivExpr μ K Q u z z'‖
      ≤ (CQ * DK + CK * DQ) * |b0 - a0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
        intro u _
        exact compDerivExpr_norm_le (μ := μ) hCK0 hCQ0 hDK0 hDQ0
          hKdiff hQdiff hKb hQb hKD hQD u z z'
    _ = (CQ * DK + CK * DQ) * (b0 - a0) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hab)]

lemma min_sqrt_div_monotone {d : ℝ} (hd0 : 0 < d) {L : ℝ} (hL : 0 ≤ L)
    {δ1 δ2 : ℝ} (hδ : δ1 ≤ δ2) :
    min (Real.sqrt (δ1 * L)) (δ1 / Real.sqrt d) ≤
      min (Real.sqrt (δ2 * L)) (δ2 / Real.sqrt d) := by
  have hs : Real.sqrt (δ1 * L) ≤ Real.sqrt (δ2 * L) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hδ hL)
  have hl : δ1 / Real.sqrt d ≤ δ2 / Real.sqrt d :=
    div_le_div_of_nonneg_right hδ (Real.sqrt_nonneg d)
  exact min_le_min hs hl

lemma min_sqrt_div_monotone' {d : ℝ} (hd0 : 0 < d) {δ1 δ2 : ℝ} (hδ : δ1 ≤ δ2) :
    min (Real.sqrt δ1) (δ1 / Real.sqrt d) ≤
      min (Real.sqrt δ2) (δ2 / Real.sqrt d) := by
  have h := min_sqrt_div_monotone (d := d) hd0 (L := 1) (by norm_num) hδ
  simpa using h
