module

public import RieszChaos.ProofsB.S3.GoodMeasure

/-!
# Bounds of the pair quantities

Size and conditional-mean bounds of `predictionHPair` and
`predictionForcePair` deduced from the S1/S2 inputs, and the bias bound
for `predictionForcePairMean`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos

/-! ## The majorant `M^l` is bounded -/

lemma predictionP_pos_of_row {row : ScalesRow} (hrow : IsSignScaleRow row) :
    0 < predictionP row := by
  rcases hrow with rfl | rfl
  · unfold predictionP; norm_num [scalesRowSubcritical]
  · unfold predictionP; norm_num [scalesRowCoulomb]

lemma predictionTheta_le_one_of_row (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N) :
    predictionTheta row N lval ≤ 1 := by
  unfold predictionTheta
  have hh : 0 < signH row N := signH_pos row hN
  have hratio0 : 0 ≤ lval / signH row N := div_nonneg hl.le hh.le
  have hratio1 : lval / signH row N ≤ 1 := (div_le_one hh).mpr hlh
  have hp : 0 < predictionP row := predictionP_pos_of_row hrow
  have hexp : 0 < 1 / (1 + predictionP row) := by positivity
  exact Real.rpow_le_one hratio0 hratio1 hexp.le

lemma predictionRho_le_one_of_row (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N) (W : Pos) :
    predictionRho row N lval W ≤ 1 := by
  have hθ := predictionTheta_le_one_of_row row hrow hN hl hlh
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  rw [predictionRho]
  apply Real.sqrt_le_one.mpr
  have hden : 0 < 1 + ‖W‖ ^ 2 := by positivity
  rw [div_le_one hden]
  have hW : 0 ≤ ‖W‖ ^ 2 * (1 - predictionTheta row N lval ^ 2) :=
    mul_nonneg (sq_nonneg _) (by nlinarith)
  nlinarith [sq_nonneg ‖W‖, sq_nonneg (predictionTheta row N lval), hθ, hθpos]

lemma predictionRadius_ge_lval_of_row (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N) (W : Pos) :
    lval ≤ predictionRadius row N lval W := by
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hρpos : 0 < predictionRho row N lval W := predictionRho_pos row N lval W hθpos
  have hρ1 := predictionRho_le_one_of_row row hrow hN hl hlh W
  have hpd : (0 : ℝ) < predictionP row := predictionP_pos_of_row hrow
  have hpow : 1 ≤ predictionRho row N lval W ^ (-predictionP row) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρpos hρ1 (by linarith)
  unfold predictionRadius
  calc lval = lval * 1 := by ring
    _ ≤ lval * predictionRho row N lval W ^ (-predictionP row) := by gcongr

lemma predictionRow_d_lt_one (row : ScalesRow) (hrow : IsSignScaleRow row) :
    (row.d : ℝ) < 1 := by
  rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

lemma predictionM_nonneg (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (Y W : Pos) : 0 ≤ predictionM row N lval Y W := by
  unfold predictionM
  have hbase : 0 ≤ predictionRadius row N lval W + ‖Y‖ := by
    have := predictionRadius_pos row hN hl W
    positivity
  exact add_nonneg zero_le_one (Real.rpow_nonneg hbase _)

lemma predictionM_le (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N) (Y W : Pos) :
    predictionM row N lval Y W ≤ 1 + lval ^ (-3 + (row.d : ℝ)) := by
  unfold predictionM
  have hbase : lval ≤ predictionRadius row N lval W + ‖Y‖ := by
    have := predictionRadius_ge_lval_of_row row hrow hN hl hlh W
    have hy : 0 ≤ ‖Y‖ := norm_nonneg Y
    linarith
  have hd := predictionRow_d_lt_one row hrow
  have hexp : -3 + (row.d : ℝ) ≤ 0 := by linarith
  have hpow := Real.rpow_le_rpow_of_nonpos hl hbase hexp
  linarith

/-! ## Bounds of `H^l_{ik}` -/

lemma predictionHPair_nonneg (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) :
    0 ≤ predictionHPair row N lval Φ s z z' := by
  unfold predictionHPair
  have hh0 : 0 ≤ signH row N / (N : ℝ) :=
    div_nonneg (signH_pos row hN).le (Nat.cast_nonneg N)
  apply mul_nonneg hh0
  exact intervalIntegral.integral_nonneg (signH_pos row hN).le
    (fun u _ => predictionM_nonneg row hN hl _ _)

/-- Upper bound on `H^l_{ik}` from `eq:caps` for `M^l`. -/
lemma predictionHPair_le_of_caps (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) {C_M : ℝ}
    (hcap : ∫ u in (0 : ℝ)..(signH row N),
        predictionM row N lval
          (position (independentRel Φ s u z z'))
          (velocity (independentRel Φ s u z z'))
      ≤ C_M * lval ^ (-2 + (row.d : ℝ))) :
    predictionHPair row N lval Φ s z z' ≤
      (signH row N / (N : ℝ)) * (C_M * lval ^ (-2 + (row.d : ℝ))) := by
  unfold predictionHPair
  have hh0 : 0 ≤ signH row N / (N : ℝ) :=
    div_nonneg (signH_pos row hN).le (Nat.cast_nonneg N)
  exact mul_le_mul_of_nonneg_left hcap hh0

/-! ## Conditional mean of `H^l_{ik}` -/

lemma measurable_predictionM_relative_u (row : ScalesRow) (N : ℕ) (lval : ℝ)
    {α T : ℝ} {f : ℝ → Phase → ℝ} (flow : IndependentVlasovFlow α T f) (s : ℝ) (z : Phase) :
    Measurable (fun q : ℝ × Phase =>
      predictionM row N lval
        (position (independentRel flow.Φ s q.1 z q.2))
        (velocity (independentRel flow.Φ s q.1 z q.2))) := by
  have hrel := measurable_independentRel_phasepair (flow := flow) (s := s)
  have hcomp : Measurable (fun q : ℝ × Phase =>
      independentRel flow.Φ s q.1 z q.2) :=
    hrel.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hpair : Measurable (fun q : ℝ × Phase =>
      (position (independentRel flow.Φ s q.1 z q.2),
       velocity (independentRel flow.Φ s q.1 z q.2))) :=
    (measurable_fst.comp hcomp).prodMk (measurable_snd.comp hcomp)
  exact (measurable_predictionM row N lval).comp hpair

lemma integral_predictionHPair_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : BaseProfile α T f)
    (flow : IndependentVlasovFlow α T f) (hframe : IsVlasovFrame α T f flow.Φ) (hT : 0 < T)
    (row : ScalesRow) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T)
    {η Cη : ℝ} (hη : 0 ≤ η) (hCη : 0 ≤ Cη)
    (hM : ∀ t ∈ profileTimeInterval T, ∀ ξ : Phase,
      ∫ z : Phase, predictionM row N lval (position (ξ - z)) (velocity (ξ - z))
        ∂(vlasovMeasure f t) ≤ Cη * (N : ℝ) ^ η)
    (z : Phase) :
    ∫ z', predictionHPair row N lval flow.Φ s z z' ∂(vlasovMeasure f s) ≤
      (signH row N / (N : ℝ)) * (Cη * (N : ℝ) ^ η * signH row N) := by
  have hhpos : 0 < signH row N := signH_pos row hN
  have hh1 : signH row N ≤ 1 := signH_le_one (row := row) hrow hN
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  haveI hfin : IsFiniteMeasure (vlasovMeasure f s) :=
    ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let Mfun : ℝ → Phase → ℝ := fun u z' =>
    predictionM row N lval
      (position (independentRel flow.Φ s u z z'))
      (velocity (independentRel flow.Φ s u z z'))
  have hMmeas : Measurable (fun q : ℝ × Phase => Mfun q.1 q.2) :=
    measurable_predictionM_relative_u row N lval flow s z
  have hMbound : ∀ u z', Mfun u z' ≤ 1 + lval ^ (-3 + (row.d : ℝ)) := by
    intro u z'
    exact predictionM_le row hrow hN hl hlh _ _
  -- Fubini over the offset and the second mark
  have hInt : Integrable (Function.uncurry Mfun)
      ((volume.restrict (Set.uIoc (0 : ℝ) (signH row N))).prod (vlasovMeasure f s)) := by
    have hvol : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) (signH row N))) := by
      rw [Set.uIoc_of_le hhpos.le]
      exact Real.isFiniteMeasure_restrict_Ioc (0 : ℝ) (signH row N)
    haveI hprod : IsFiniteMeasure
        ((volume.restrict (Set.uIoc (0 : ℝ) (signH row N))).prod (vlasovMeasure f s)) := by
      infer_instance
    refine Integrable.of_bound hMmeas.aestronglyMeasurable
      (1 + lval ^ (-3 + (row.d : ℝ))) ?_
    filter_upwards with q
    change |Mfun q.1 q.2| ≤ 1 + lval ^ (-3 + (row.d : ℝ))
    rw [abs_of_nonneg (predictionM_nonneg row hN hl _ _)]
    exact hMbound q.1 q.2
  have hswap := intervalIntegral_integral_swap (f := Mfun) hInt
  have hpull : (∫ z', predictionHPair row N lval flow.Φ s z z' ∂(vlasovMeasure f s))
      = (signH row N / (N : ℝ)) *
          ∫ z', (∫ u in (0 : ℝ)..(signH row N), Mfun u z') ∂(vlasovMeasure f s) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z'
    rfl
  rw [hpull, ← hswap]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hhpos.le (Nat.cast_nonneg N))
  have hinner_le : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      ∫ z', Mfun u z' ∂(vlasovMeasure f s) ≤ Cη * (N : ℝ) ^ η := by
    intro u hu
    have hsu : s + u ∈ profileTimeInterval T :=
      s_add_mem_profileTimeInterval hs ⟨hu.1, le_trans hu.2 hh1⟩
    have hmeasg : AEStronglyMeasurable (fun y : Phase =>
        predictionM row N lval
          (position (independentPath flow.Φ s u z - y))
          (velocity (independentPath flow.Φ s u z - y))) (vlasovMeasure f (s + u)) := by
      have hcont : Continuous (fun y : Phase =>
          predictionM row N lval
            (position (independentPath flow.Φ s u z - y))
            (velocity (independentPath flow.Φ s u z - y))) := by
        have hy : Continuous (fun y : Phase => independentPath flow.Φ s u z - y) :=
          continuous_const.sub continuous_id
        have hpair : Continuous (fun y : Phase =>
            (position (independentPath flow.Φ s u z - y),
             velocity (independentPath flow.Φ s u z - y))) :=
          (continuous_fst.comp hy).prodMk (continuous_snd.comp hy)
        exact (continuous_predictionM row hN hl).comp hpair
      exact hcont.measurable.aestronglyMeasurable
    have hcomp := integral_comp_flow_ts hframe hT (profileTimeInterval_subset hs) hsu hmeasg
    have hrew : (∫ z', Mfun u z' ∂(vlasovMeasure f s)) =
        ∫ y, predictionM row N lval
          (position (independentPath flow.Φ s u z - y))
          (velocity (independentPath flow.Φ s u z - y)) ∂(vlasovMeasure f (s + u)) := by
      simpa [Mfun, independentRel, independentPath, Function.comp_def] using hcomp
    rw [hrew]
    exact hM (s + u) hsu (independentPath flow.Φ s u z)
  have hinner_meas : Measurable (fun u : ℝ =>
      ∫ z', Mfun u z' ∂(vlasovMeasure f s)) := by
    exact (StronglyMeasurable.integral_prod_right'
      (f := Function.uncurry Mfun) (ν := vlasovMeasure f s)
      hMmeas.stronglyMeasurable).measurable
  have hinner_int : IntervalIntegrable (fun u : ℝ =>
      ∫ z', Mfun u z' ∂(vlasovMeasure f s)) volume (0 : ℝ) (signH row N) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hhpos.le]
    haveI hvol : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (signH row N))) :=
      Real.isFiniteMeasure_restrict_Ioc (0 : ℝ) (signH row N)
    refine Integrable.of_bound ?_ (Cη * (N : ℝ) ^ η) ?_
    · exact hinner_meas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_eq_abs,
        abs_of_nonneg (integral_nonneg (fun z' => predictionM_nonneg row hN hl _ _))]
      exact hinner_le u ⟨le_of_lt hu.1, hu.2⟩
  calc ∫ u in (0 : ℝ)..(signH row N), ∫ z', Mfun u z' ∂(vlasovMeasure f s)
      ≤ ∫ u in (0 : ℝ)..(signH row N), (Cη * (N : ℝ) ^ η) :=
        intervalIntegral.integral_mono_on hhpos.le hinner_int intervalIntegrable_const hinner_le
    _ = (Cη * (N : ℝ) ^ η) * signH row N := by
        rw [intervalIntegral.integral_const]
        simp [sub_eq_add_neg, mul_comm]
