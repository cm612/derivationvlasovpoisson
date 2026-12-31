module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S3.GoodBounds
public import RieszChaos.ProofsB.TwoLaw.S3GoodMeasure

/-! Version for two laws of
`RieszChaos.ProofsB.S3.GoodBounds`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos

lemma integral_predictionHPair_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : GPack α T f lawN lawD)
    (flow : IndependentVlasovFlow α T f) (hframe : IsVlasovFrame α T f flow.Φ) (hT : 0 < T)
    (row : ScalesRow) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T)
    {η Cη : ℝ} (hη : 0 ≤ η) (hCη : 0 ≤ Cη)
    (hM : ∀ t ∈ profileTimeInterval T, ∀ ξ : Phase,
      ∫ z : Phase, predictionM row N lval (position (ξ - z)) (velocity (ξ - z))
        ∂(vlasovMeasure lawD t) ≤ Cη * (N : ℝ) ^ η)
    (z : Phase) :
    ∫ z', predictionHPair row N lval flow.Φ s z z' ∂(vlasovMeasure lawD s) ≤
      (signH row N / (N : ℝ)) * (Cη * (N : ℝ) ^ η * signH row N) := by
  have hhpos : 0 < signH row N := signH_pos row hN
  have hh1 : signH row N ≤ 1 := signH_le_one (row := row) hrow hN
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  haveI hprob : IsFiniteMeasure (vlasovMeasure lawD s) :=
    hbase.isFinite hsprof
  let Mfun : ℝ → Phase → ℝ := fun u z' =>
    predictionM row N lval
      (position (independentRel flow.Φ s u z z'))
      (velocity (independentRel flow.Φ s u z z'))
  have hMmeas : Measurable (fun q : ℝ × Phase => Mfun q.1 q.2) :=
    measurable_predictionM_relative_u row N lval flow s z
  have hMbound : ∀ u z', Mfun u z' ≤ 1 + lval ^ (-3 + (row.d : ℝ)) := by
    intro u z'
    exact predictionM_le row hrow hN hl hlh _ _
  
  have hInt : Integrable (Function.uncurry Mfun)
      ((volume.restrict (Set.uIoc (0 : ℝ) (signH row N))).prod (vlasovMeasure lawD s)) := by
    have hvol : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) (signH row N))) := by
      rw [Set.uIoc_of_le hhpos.le]
      exact Real.isFiniteMeasure_restrict_Ioc (0 : ℝ) (signH row N)
    haveI hprod : IsFiniteMeasure
        ((volume.restrict (Set.uIoc (0 : ℝ) (signH row N))).prod (vlasovMeasure lawD s)) := by
      infer_instance
    refine Integrable.of_bound hMmeas.aestronglyMeasurable
      (1 + lval ^ (-3 + (row.d : ℝ))) ?_
    filter_upwards with q
    change |Mfun q.1 q.2| ≤ 1 + lval ^ (-3 + (row.d : ℝ))
    rw [abs_of_nonneg (predictionM_nonneg row hN hl _ _)]
    exact hMbound q.1 q.2
  have hswap := intervalIntegral_integral_swap (f := Mfun) hInt
  have hpull : (∫ z', predictionHPair row N lval flow.Φ s z z' ∂(vlasovMeasure lawD s))
      = (signH row N / (N : ℝ)) *
          ∫ z', (∫ u in (0 : ℝ)..(signH row N), Mfun u z') ∂(vlasovMeasure lawD s) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z'
    rfl
  rw [hpull, ← hswap]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hhpos.le (Nat.cast_nonneg N))
  have hinner_le : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      ∫ z', Mfun u z' ∂(vlasovMeasure lawD s) ≤ Cη * (N : ℝ) ^ η := by
    intro u hu
    have hsu : s + u ∈ profileTimeInterval T :=
      s_add_mem_profileTimeInterval hs ⟨hu.1, le_trans hu.2 hh1⟩
    have hmeasg : AEStronglyMeasurable (fun y : Phase =>
        predictionM row N lval
          (position (independentPath flow.Φ s u z - y))
          (velocity (independentPath flow.Φ s u z - y))) (vlasovMeasure lawD (s + u)) := by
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
    have hcomp := integral_comp_flow_ts_gen hbase hframe hT (profileTimeInterval_subset hs) hsu hmeasg
    have hrew : (∫ z', Mfun u z' ∂(vlasovMeasure lawD s)) =
        ∫ y, predictionM row N lval
          (position (independentPath flow.Φ s u z - y))
          (velocity (independentPath flow.Φ s u z - y)) ∂(vlasovMeasure lawD (s + u)) := by
      simpa [Mfun, independentRel, independentPath, Function.comp_def] using hcomp
    rw [hrew]
    exact hM (s + u) hsu (independentPath flow.Φ s u z)
  have hinner_meas : Measurable (fun u : ℝ =>
      ∫ z', Mfun u z' ∂(vlasovMeasure lawD s)) := by
    exact (StronglyMeasurable.integral_prod_right'
      (f := Function.uncurry Mfun) (ν := vlasovMeasure lawD s)
      hMmeas.stronglyMeasurable).measurable
  have hinner_int : IntervalIntegrable (fun u : ℝ =>
      ∫ z', Mfun u z' ∂(vlasovMeasure lawD s)) volume (0 : ℝ) (signH row N) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hhpos.le]
    haveI hvol : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (signH row N))) :=
      Real.isFiniteMeasure_restrict_Ioc (0 : ℝ) (signH row N)
    refine Integrable.of_bound ?_ (Cη * (N : ℝ) ^ η) ?_
    · exact hinner_meas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_eq_abs,
        abs_of_nonneg (integral_nonneg (fun z' => predictionM_nonneg row hN hl _ _))]
      exact hinner_le u ⟨le_of_lt hu.1, hu.2⟩
  calc ∫ u in (0 : ℝ)..(signH row N), ∫ z', Mfun u z' ∂(vlasovMeasure lawD s)
      ≤ ∫ u in (0 : ℝ)..(signH row N), (Cη * (N : ℝ) ^ η) :=
        intervalIntegral.integral_mono_on hhpos.le hinner_int intervalIntegrable_const hinner_le
    _ = (Cη * (N : ℝ) ^ η) * signH row N := by
        rw [intervalIntegral.integral_const]
        simp [sub_eq_add_neg, mul_comm]

