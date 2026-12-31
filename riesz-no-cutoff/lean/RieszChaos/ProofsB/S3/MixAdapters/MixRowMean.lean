module

public import RieszChaos.ProofsB.S3.MixAdapters.MixFlatBiasMix

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal InnerProductSpace BigOperators

namespace RieszChaos.ProofsB.MixAdapters

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

lemma integral_predictionHPair_le_of_law {α T : ℝ} {g f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T g)
    {s : ℝ} (hprob_s : IsProbabilityMeasure (vlasovMeasure f s))
    (hcomp : ∀ {t : ℝ}, t ∈ profileTimeInterval T →
      ∀ (φ : Phase → ℝ), AEStronglyMeasurable φ (vlasovMeasure f t) →
        ∫ z, φ (flow.Φ t s z) ∂(vlasovMeasure f s) =
          ∫ y, φ y ∂(vlasovMeasure f t))
    (hT : 0 < T)
    (row : ScalesRow) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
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
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) := hprob_s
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
    have hcomp' := hcomp hsu _ hmeasg
    have hrew : (∫ z', Mfun u z' ∂(vlasovMeasure f s)) =
        ∫ y, predictionM row N lval
          (position (independentPath flow.Φ s u z - y))
          (velocity (independentPath flow.Φ s u z - y)) ∂(vlasovMeasure f (s + u)) := by
      simpa [Mfun, independentRel, independentPath, Function.comp_def] using hcomp' 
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

/-- Application of the `H`-pair mean bound to the mixture law `F N`. -/
lemma mixture_integral_predictionHPair_le {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hα : IsRieszExponent α) (hflat : FlatProfile α T g)
    (hframe : IsVlasovFrame α T g Φ)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T g)) Φ)
    (hGcont : Continuous G) (hGint : Integrable G)
    (hGpos : ∀ z : Phase, 0 ≤ G z)
    (hGmass : (∫ z : Phase, G z) = 1)
    (hnonneg : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ g t z)
    (hF : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z)
    (flow : IndependentVlasovFlow α T g) (hflow : flow.Φ = Φ)
    (row : ScalesRow) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    {lval : ℝ} (hl : 0 < lval) (hlh : lval ≤ signH row N)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {η Cη : ℝ} (hη : 0 ≤ η) (hCη : 0 ≤ Cη)
    (hM : ∀ t ∈ profileTimeInterval T, ∀ ξ : Phase,
      ∫ z : Phase, predictionM row N lval (position (ξ - z)) (velocity (ξ - z))
        ∂(vlasovMeasure (F N) t) ≤ Cη * (N : ℝ) ^ η)
    (z : Phase) :
    ∫ z', predictionHPair row N lval flow.Φ s z z' ∂(vlasovMeasure (F N) s) ≤
      (signH row N / (N : ℝ)) * (Cη * (N : ℝ) ^ η * signH row N) := by
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  haveI hprob : IsProbabilityMeasure (vlasovMeasure (F N) s) :=
    mixture_F_probability hα hflat hframe hclamped hGcont hGint hGpos hGmass
      hnonneg hF N hN hsprof
  refine integral_predictionHPair_le_of_law flow hprob ?_ hflat.hT row hrow hN hl hlh hs hη hCη hM z
  intro t ht φ hφ
  rw [hflow]
  exact mixture_integral_comp_flow_ts hα hflat hframe hclamped hGcont hF N hsprof ht hφ

end RieszChaos.ProofsB.MixAdapters
