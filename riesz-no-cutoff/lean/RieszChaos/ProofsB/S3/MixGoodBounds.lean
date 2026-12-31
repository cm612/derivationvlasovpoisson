module

public import RieszChaos.ProofsB.S3.MixGoodSetup
public import RieszChaos.ProofsB.S3.GoodBounds

/-!
# Conditional mean of the pair majorant under the mixture law
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.ProofsB

open RieszChaos

lemma mix_integral_predictionHPair_le {α T : ℝ} {g : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T g}
    {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hS : MixSetup α T g flow.Φ F G)
    (row : ScalesRow) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) T)
    {η Cη : ℝ} (hη : 0 ≤ η) (hCη : 0 ≤ Cη)
    (hM : ∀ t ∈ profileTimeInterval T, ∀ ξ : Phase,
      ∫ z : Phase, predictionM row N lval (position (ξ - z)) (velocity (ξ - z))
        ∂(vlasovMeasure (F N) t) ≤ Cη * (N : ℝ) ^ η)
    (z : Phase) :
    ∫ z', predictionHPair row N lval flow.Φ s z z'
        ∂(vlasovMeasure (F N) s) ≤
      (signH row N / (N : ℝ)) * (Cη * (N : ℝ) ^ η * signH row N) := by
  have hhpos : 0 < signH row N := signH_pos row hN
  have hh1 : signH row N ≤ 1 := signH_le_one (row := row) hrow hN
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  haveI hprob : IsProbabilityMeasure (vlasovMeasure (F N) s) :=
    hS.probF N hN s hsprof
  haveI hfin : IsFiniteMeasure (vlasovMeasure (F N) s) :=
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
  have hInt : Integrable (Function.uncurry Mfun)
      ((volume.restrict (Set.uIoc (0 : ℝ) (signH row N))).prod
        (vlasovMeasure (F N) s)) := by
    have hvol : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) (signH row N))) := by
      rw [Set.uIoc_of_le hhpos.le]
      exact Real.isFiniteMeasure_restrict_Ioc (0 : ℝ) (signH row N)
    haveI hprod : IsFiniteMeasure
        ((volume.restrict (Set.uIoc (0 : ℝ) (signH row N))).prod
          (vlasovMeasure (F N) s)) := by
      infer_instance
    refine Integrable.of_bound hMmeas.aestronglyMeasurable
      (1 + lval ^ (-3 + (row.d : ℝ))) ?_
    filter_upwards with q
    change |Mfun q.1 q.2| ≤ 1 + lval ^ (-3 + (row.d : ℝ))
    rw [abs_of_nonneg (predictionM_nonneg row hN hl _ _)]
    exact hMbound q.1 q.2
  have hswap := intervalIntegral_integral_swap (f := Mfun) hInt
  have hpull : (∫ z', predictionHPair row N lval flow.Φ s z z'
        ∂(vlasovMeasure (F N) s))
      = (signH row N / (N : ℝ)) *
          ∫ z', (∫ u in (0 : ℝ)..(signH row N), Mfun u z')
            ∂(vlasovMeasure (F N) s) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z'
    rfl
  rw [hpull, ← hswap]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hhpos.le (Nat.cast_nonneg N))
  have hinner_le : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      ∫ z', Mfun u z' ∂(vlasovMeasure (F N) s) ≤ Cη * (N : ℝ) ^ η := by
    intro u hu
    have hsu : s + u ∈ profileTimeInterval T :=
      s_add_mem_profileTimeInterval hs ⟨hu.1, le_trans hu.2 hh1⟩
    have hmeasg : AEStronglyMeasurable (fun y : Phase =>
        predictionM row N lval
          (position (independentPath flow.Φ s u z - y))
          (velocity (independentPath flow.Φ s u z - y)))
        (vlasovMeasure (F N) (s + u)) := by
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
    have hcomp := mix_integral_comp_flow_ts hS.frame (mix_lawframe_lemmas hS N)
      hS.flat.hT (profileTimeInterval_subset hs) hsu hmeasg
    have hrew : (∫ z', Mfun u z' ∂(vlasovMeasure (F N) s)) =
        ∫ y, predictionM row N lval
          (position (independentPath flow.Φ s u z - y))
          (velocity (independentPath flow.Φ s u z - y))
          ∂(vlasovMeasure (F N) (s + u)) := by
      simpa [Mfun, independentRel, independentPath, Function.comp_def] using hcomp
    rw [hrew]
    exact hM (s + u) hsu (independentPath flow.Φ s u z)
  have hinner_meas : Measurable (fun u : ℝ =>
      ∫ z', Mfun u z' ∂(vlasovMeasure (F N) s)) := by
    exact (StronglyMeasurable.integral_prod_right'
      (f := Function.uncurry Mfun) (ν := vlasovMeasure (F N) s)
      hMmeas.stronglyMeasurable).measurable
  have hinner_int : IntervalIntegrable (fun u : ℝ =>
      ∫ z', Mfun u z' ∂(vlasovMeasure (F N) s)) volume (0 : ℝ) (signH row N) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hhpos.le]
    haveI hvol : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) (signH row N))) :=
      Real.isFiniteMeasure_restrict_Ioc (0 : ℝ) (signH row N)
    refine Integrable.of_bound ?_ (Cη * (N : ℝ) ^ η) ?_
    · exact hinner_meas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [Real.norm_eq_abs,
        abs_of_nonneg (integral_nonneg (fun z' => predictionM_nonneg row hN hl _ _))]
      exact hinner_le u ⟨le_of_lt hu.1, hu.2⟩
  calc ∫ u in (0 : ℝ)..(signH row N), ∫ z', Mfun u z' ∂(vlasovMeasure (F N) s)
      ≤ ∫ u in (0 : ℝ)..(signH row N), (Cη * (N : ℝ) ^ η) :=
        intervalIntegral.integral_mono_on hhpos.le hinner_int intervalIntegrable_const hinner_le
    _ = (Cη * (N : ℝ) ^ η) * signH row N := by
        rw [intervalIntegral.integral_const]
        simp [sub_eq_add_neg, mul_comm]

end RieszChaos.ProofsB
