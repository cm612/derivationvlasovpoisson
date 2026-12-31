module

public import RieszChaos.ProofsB.S3.MixGoodBias
public import RieszChaos.ProofsB.S3.MixGoodMeanRep
public import RieszChaos.ProofsB.S3.MixGoodLawMeasure

/-!
# Centring shift of the force mean and the bias bound under the mixture law
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.ProofsB

open RieszChaos
open RieszChaos.ProofsB.MixAdapters

lemma mix_F_weight_eq {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hS : MixSetup α T g Φ F G) :
    ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
      F N t z = (1 - mixWeight N) * g t z + mixWeight N * mixComp G Φ t z := by
  intro N t z ht
  have h := hS.Gdata.F_eq N t z ht
  simpa [mixWeight, mixEta, mixComp] using h

set_option maxHeartbeats 600000 in
/-- Shift of the conditional force mean between the mixture law and `g`:
`O(η_N · sup |Q| / N)`. -/
lemma mix_predictionForcePairMean_shift_le {α T : ℝ} {g : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T g}
    {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hS : MixSetup α T g flow.Φ F G)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    {C_Q : ℝ} (hCQ : 0 ≤ C_Q)
    (hQb : ∀ Y W : Pos,
      ‖predictionQ α χ row N lval Y W‖ ≤ C_Q * lval ^ (-2 : ℝ))
    (z : Phase) :
    ‖predictionForcePairMean α χ row N lval flow.Φ s u
        (vlasovMeasure (F N) s) z
      - predictionForcePairMean α χ row N lval flow.Φ s u
        (vlasovMeasure g s) z‖
      ≤ 2 * mixEta N * (C_Q * lval ^ (-2 : ℝ)) / (N : ℝ) := by
  have hhpos : 0 < signH row N := signH_pos row hN
  have hh1 : signH row N ≤ 1 := signH_le_one (row := row) hrow hN
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hT : 0 ≤ T := by linarith [hS.flat.hT]
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hS.flat.hT]⟩
  have hprobF : IsProbabilityMeasure (vlasovMeasure (F N) s) := hS.probF N hN s hsprof
  have hprob_g : ∀ r ∈ Set.Icc (0 : ℝ) u,
      IsProbabilityMeasure (vlasovMeasure g (s + r)) := by
    intro r hr
    have hr1 : r ≤ 1 := le_trans (le_trans hr.2 hu.2) hh1
    have hsu : s + r ∈ profileTimeInterval T :=
      s_add_mem_profileTimeInterval hs ⟨hr.1, hr1⟩
    exact hS.frame.isProbabilityMeasure_vlasovMeasure
      (FlatProfile.isProbabilityMeasure_vlasovMeasure_zero hS.flat) hsu
  have hmpF : ∀ r ∈ Set.Icc (0 : ℝ) u,
      MeasurePreserving (flow.Φ (s + r) s) (vlasovMeasure (F N) s)
        (vlasovMeasure (F N) (s + r)) := by
    intro r hr
    have hr1 : r ≤ 1 := le_trans (le_trans hr.2 hu.2) hh1
    have hsu : s + r ∈ profileTimeInterval T :=
      s_add_mem_profileTimeInterval hs ⟨hr.1, hr1⟩
    exact mix_measurePreserving_flow_ts hS.frame (mix_lawframe_lemmas hS N)
      hS.flat.hT hsprof hsu
  have hmpg : ∀ r ∈ Set.Icc (0 : ℝ) u,
      MeasurePreserving (flow.Φ (s + r) s) (vlasovMeasure g s)
        (vlasovMeasure g (s + r)) := by
    intro r hr
    have hr1 : r ≤ 1 := le_trans (le_trans hr.2 hu.2) hh1
    have hsu : s + r ∈ profileTimeInterval T :=
      s_add_mem_profileTimeInterval hs ⟨hr.1, hr1⟩
    exact measurePreserving_flow_ts hS.frame hS.flat.hT hsprof hsu
  let ψ : ℝ → Phase := fun r => independentPath flow.Φ s r z
  let innerQF : ℝ → Pos := fun r =>
    ∫ y : Phase, predictionQ α χ row N lval
      (position (ψ r - y)) (velocity (ψ r - y))
      ∂(vlasovMeasure (F N) (s + r))
  let innerQg : ℝ → Pos := fun r =>
    ∫ y : Phase, predictionQ α χ row N lval
      (position (ψ r - y)) (velocity (ψ r - y))
      ∂(vlasovMeasure g (s + r))
  have hmeanF : predictionForcePairMean α χ row N lval flow.Φ s u
        (vlasovMeasure (F N) s) z =
      (1 / (N : ℝ)) • ∫ r in (0 : ℝ)..u, innerQF r := by
    rw [mix_predictionForcePairMean_eq_time_integral flow hS.flat.hT hχ row hrow
      hN hl hs hu hprobF hmpF hCQ hQb z]
    rfl
  have hmean_g : predictionForcePairMean α χ row N lval flow.Φ s u
        (vlasovMeasure g s) z =
      (1 / (N : ℝ)) • ∫ r in (0 : ℝ)..u, innerQg r := by
    rw [flat_predictionForcePairMean_eq_time_integral hS.flat flow hS.frame hχ row hrow
      hN hl hs hu hCQ hQb z]
    rfl
  have hTpos : 0 ≤ T := by linarith [hS.flat.hT]
  have hper_r : ∀ r ∈ Set.Icc (0 : ℝ) u,
      ‖innerQF r - innerQg r‖ ≤ 2 * mixEta N * (C_Q * lval ^ (-2 : ℝ)) := by
    intro r hr
    have hr1 : r ≤ 1 := le_trans (le_trans hr.2 hu.2) hh1
    have hsu : s + r ∈ profileTimeInterval T :=
      s_add_mem_profileTimeInterval hs ⟨hr.1, hr1⟩
    haveI hprobg_r := hprob_g r hr
    haveI hprobmix_r : IsProbabilityMeasure (vlasovMeasure (mixComp G flow.Φ) (s + r)) :=
      component_vlasovMeasure_prob hS.hα hS.flat hS.clamped
        hS.Gdata.contDiff.continuous hS.Gdata.integrable
        (fun z => (hS.Gdata.pos z).le) hS.Gdata.mass (s + r)
    let Qfun : Phase → Pos := fun y =>
      predictionQ α χ row N lval (position (ψ r - y)) (velocity (ψ r - y))
    have hQcont : Continuous Qfun := by
      have hy : Continuous (fun y : Phase => ψ r - y) :=
        continuous_const.sub continuous_id
      have hpair : Continuous (fun y : Phase =>
          (position (ψ r - y), velocity (ψ r - y))) :=
        (continuous_fst.comp hy).prodMk (continuous_snd.comp hy)
      exact (continuous_predictionQ (α := α) hχ row N lval).comp hpair
    have hQint_g : Integrable Qfun (vlasovMeasure g (s + r)) :=
      Integrable.of_bound hQcont.measurable.aestronglyMeasurable
        (C_Q * lval ^ (-2 : ℝ))
        (Filter.Eventually.of_forall fun y => hQb _ _)
    have hQint_h : Integrable Qfun (vlasovMeasure (mixComp G flow.Φ) (s + r)) :=
      Integrable.of_bound hQcont.measurable.aestronglyMeasurable
        (C_Q * lval ^ (-2 : ℝ))
        (Filter.Eventually.of_forall fun y => hQb _ _)
    have hBnn : 0 ≤ C_Q * lval ^ (-2 : ℝ) :=
      mul_nonneg hCQ (Real.rpow_nonneg hl.le _)
    have hshift := integral_mixture_sub_norm_le hS.flat hS.frame.characteristics
      hS.Gdata.contDiff.continuous hS.flat.nonnegative
      (fun z => (hS.Gdata.pos z).le) (mix_F_weight_eq hS) N hsu hprobg_r hprobmix_r
      Qfun hQint_g hQint_h (B := C_Q * lval ^ (-2 : ℝ))
      (fun y => hQb _ _)
    simpa [innerQF, innerQg, Qfun, mixWeight, mixEta] using hshift
  let Qrel : ℝ → Phase → Pos := fun r z' =>
    predictionQ α χ row N lval
      (position (independentRel flow.Φ s r z z'))
      (velocity (independentRel flow.Φ s r z z'))
  have hQrel_meas : Measurable (fun p : ℝ × Phase => Qrel p.1 p.2) := by
    simpa [Qrel] using measurable_predictionQ_relative_phase α hχ row N lval flow s z
  let GF : ℝ → Pos := fun r => ∫ z', Qrel r z' ∂(vlasovMeasure (F N) s)
  let Gg : ℝ → Pos := fun r => ∫ z', Qrel r z' ∂(vlasovMeasure g s)
  have hGF_meas : Measurable GF :=
    (StronglyMeasurable.integral_prod_right'
      (f := Function.uncurry Qrel) (ν := vlasovMeasure (F N) s)
      hQrel_meas.stronglyMeasurable).measurable
  have hGg_meas : Measurable Gg :=
    (StronglyMeasurable.integral_prod_right'
      (f := Function.uncurry Qrel) (ν := vlasovMeasure g s)
      hQrel_meas.stronglyMeasurable).measurable
  have hGF_bound : ∀ r, ‖GF r‖ ≤ C_Q * lval ^ (-2 : ℝ) := by
    intro r
    have hprob : IsProbabilityMeasure (vlasovMeasure (F N) s) := hprobF
    calc ‖GF r‖ ≤ ∫ z', ‖Qrel r z'‖ ∂(vlasovMeasure (F N) s) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Phase, (C_Q * lval ^ (-2 : ℝ))
            ∂(vlasovMeasure (F N) s) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun z' => hQb _ _)
      _ = C_Q * lval ^ (-2 : ℝ) := by simp [measure_univ]
  have hGg_bound : ∀ r, ‖Gg r‖ ≤ C_Q * lval ^ (-2 : ℝ) := by
    intro r
    have hprob : IsProbabilityMeasure (vlasovMeasure g s) :=
      hS.frame.isProbabilityMeasure_vlasovMeasure
        (FlatProfile.isProbabilityMeasure_vlasovMeasure_zero hS.flat) hsprof
    calc ‖Gg r‖ ≤ ∫ z', ‖Qrel r z'‖ ∂(vlasovMeasure g s) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Phase, (C_Q * lval ^ (-2 : ℝ)) ∂(vlasovMeasure g s) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun z' => hQb _ _)
      _ = C_Q * lval ^ (-2 : ℝ) := by simp [measure_univ]
  have hCQpow0 : 0 ≤ C_Q * lval ^ (-2 : ℝ) :=
    mul_nonneg hCQ (Real.rpow_nonneg hl.le _)
  have hGF_int : IntervalIntegrable GF volume (0 : ℝ) u := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1]
    haveI hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) u)) :=
      Real.isFiniteMeasure_restrict_Ioc (0 : ℝ) u
    exact Integrable.of_bound (hGF_meas.aestronglyMeasurable.mono_measure
      Measure.restrict_le_self) (C_Q * lval ^ (-2 : ℝ))
      (Filter.Eventually.of_forall fun r => hGF_bound r)
  have hGg_int : IntervalIntegrable Gg volume (0 : ℝ) u := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.1]
    haveI hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) u)) :=
      Real.isFiniteMeasure_restrict_Ioc (0 : ℝ) u
    exact Integrable.of_bound (hGg_meas.aestronglyMeasurable.mono_measure
      Measure.restrict_le_self) (C_Q * lval ^ (-2 : ℝ))
      (Filter.Eventually.of_forall fun r => hGg_bound r)
  have hrelF : ∀ r ∈ Set.Icc (0 : ℝ) u, GF r = innerQF r := by
    intro r hr
    let gy : Phase → Pos := fun y =>
      predictionQ α χ row N lval (position (ψ r - y)) (velocity (ψ r - y))
    have hgmeas : AEStronglyMeasurable gy (vlasovMeasure (F N) (s + r)) := by
      have hcont : Continuous gy := by
        have hy : Continuous (fun y : Phase => ψ r - y) :=
          continuous_const.sub continuous_id
        have hpair : Continuous (fun y : Phase =>
            (position (ψ r - y), velocity (ψ r - y))) :=
          (continuous_fst.comp hy).prodMk (continuous_snd.comp hy)
        exact (continuous_predictionQ (α := α) hχ row N lval).comp hpair
      exact hcont.measurable.aestronglyMeasurable
    have hmp := hmpF r hr
    calc GF r
        = ∫ z', gy (flow.Φ (s + r) s z') ∂(vlasovMeasure (F N) s) := by
          apply integral_congr_ae
          filter_upwards with z'
          simp [GF, Qrel, gy, ψ, independentRel, independentPath]
      _ = ∫ y, gy y ∂(Measure.map (flow.Φ (s + r) s)
            (vlasovMeasure (F N) s)) :=
          (integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])).symm
      _ = ∫ y, gy y ∂(vlasovMeasure (F N) (s + r)) := by rw [hmp.map_eq]
      _ = innerQF r := rfl
  have hrelg : ∀ r ∈ Set.Icc (0 : ℝ) u, Gg r = innerQg r := by
    intro r hr
    let gy : Phase → Pos := fun y =>
      predictionQ α χ row N lval (position (ψ r - y)) (velocity (ψ r - y))
    have hgmeas : AEStronglyMeasurable gy (vlasovMeasure g (s + r)) := by
      have hcont : Continuous gy := by
        have hy : Continuous (fun y : Phase => ψ r - y) :=
          continuous_const.sub continuous_id
        have hpair : Continuous (fun y : Phase =>
            (position (ψ r - y), velocity (ψ r - y))) :=
          (continuous_fst.comp hy).prodMk (continuous_snd.comp hy)
        exact (continuous_predictionQ (α := α) hχ row N lval).comp hpair
      exact hcont.measurable.aestronglyMeasurable
    have hmp := hmpg r hr
    calc Gg r
        = ∫ z', gy (flow.Φ (s + r) s z') ∂(vlasovMeasure g s) := by
          apply integral_congr_ae
          filter_upwards with z'
          simp [Gg, Qrel, gy, ψ, independentRel, independentPath]
      _ = ∫ y, gy y ∂(Measure.map (flow.Φ (s + r) s) (vlasovMeasure g s)) :=
          (integral_map hmp.measurable.aemeasurable (by rwa [hmp.map_eq])).symm
      _ = ∫ y, gy y ∂(vlasovMeasure g (s + r)) := by rw [hmp.map_eq]
      _ = innerQg r := rfl
  have hintF : (∫ r in (0 : ℝ)..u, innerQF r) = ∫ r in (0 : ℝ)..u, GF r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hu.1] at hr
    exact (hrelF r ⟨hr.1, hr.2⟩).symm
  have hintg : (∫ r in (0 : ℝ)..u, innerQg r) = ∫ r in (0 : ℝ)..u, Gg r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hu.1] at hr
    exact (hrelg r ⟨hr.1, hr.2⟩).symm
  have hdiff_eq : predictionForcePairMean α χ row N lval flow.Φ s u
        (vlasovMeasure (F N) s) z
        - predictionForcePairMean α χ row N lval flow.Φ s u
          (vlasovMeasure g s) z =
      (1 / (N : ℝ)) • (∫ r in (0 : ℝ)..u, (GF r - Gg r)) := by
    rw [hmeanF, hmean_g, ← smul_sub]
    congr 1
    rw [hintF, hintg, ← intervalIntegral.integral_sub hGF_int hGg_int]
  have hsub_int : IntervalIntegrable (fun r => GF r - Gg r) volume (0 : ℝ) u :=
    hGF_int.sub hGg_int
  have hnorm_int : IntervalIntegrable (fun r => ‖GF r - Gg r‖) volume (0 : ℝ) u :=
    ⟨hsub_int.1.norm, hsub_int.2.norm⟩
  have hpt : ∀ r ∈ Set.Icc (0 : ℝ) u,
      ‖GF r - Gg r‖ ≤ 2 * mixEta N * (C_Q * lval ^ (-2 : ℝ)) := by
    intro r hr
    rw [hrelF r hr, hrelg r hr]
    exact hper_r r hr
  have hC0 : 0 ≤ 2 * mixEta N * (C_Q * lval ^ (-2 : ℝ)) := by
    exact mul_nonneg (mul_nonneg (by norm_num) (mixEta_nonneg N)) hCQpow0
  have hbound_int : ‖∫ r in (0 : ℝ)..u, (GF r - Gg r)‖ ≤
      (2 * mixEta N * (C_Q * lval ^ (-2 : ℝ))) * u := by
    calc ‖∫ r in (0 : ℝ)..u, (GF r - Gg r)‖
        ≤ ∫ r in (0 : ℝ)..u, ‖GF r - Gg r‖ :=
          intervalIntegral.norm_integral_le_integral_norm hu.1
      _ ≤ ∫ _ in (0 : ℝ)..u, (2 * mixEta N * (C_Q * lval ^ (-2 : ℝ))) :=
          intervalIntegral.integral_mono_on hu.1 hnorm_int
            intervalIntegrable_const hpt
      _ = (2 * mixEta N * (C_Q * lval ^ (-2 : ℝ))) * u := by
          rw [intervalIntegral.integral_const]
          simp [sub_eq_add_neg, mul_comm]
  have hu1 : u ≤ 1 := by linarith [hu.2, hh1]
  have hbound' : ‖∫ r in (0 : ℝ)..u, (GF r - Gg r)‖ ≤
      2 * mixEta N * (C_Q * lval ^ (-2 : ℝ)) := by
    calc _ ≤ (2 * mixEta N * (C_Q * lval ^ (-2 : ℝ))) * u := hbound_int
      _ ≤ (2 * mixEta N * (C_Q * lval ^ (-2 : ℝ))) * 1 :=
          mul_le_mul_of_nonneg_left hu1 hC0
      _ = _ := mul_one _
  rw [hdiff_eq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
  calc (1 / (N : ℝ)) * ‖∫ r in (0 : ℝ)..u, (GF r - Gg r)‖
      ≤ (1 / (N : ℝ)) * (2 * mixEta N * (C_Q * lval ^ (-2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hbound' (by positivity)
    _ = 2 * mixEta N * (C_Q * lval ^ (-2 : ℝ)) / (N : ℝ) := by ring

/-- Bias bound under the mixture law, against the field of `g`. -/
lemma mix_predictionForceBias_F_norm_le {α T : ℝ} {g : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T g}
    {F : ℕ → ℝ → Phase → ℝ} {G : Phase → ℝ}
    (hS : MixSetup α T g flow.Φ F G)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    {C_Q Cclose Ccap : ℝ} (hCQ : 0 ≤ C_Q) (hCclose : 0 ≤ Cclose) (hCcap : 0 ≤ Ccap)
    (hQb : ∀ Y W : Pos, ‖predictionQ α χ row N lval Y W‖ ≤ C_Q * lval ^ (-2 : ℝ))
    (hclose_g : ∀ t ∈ profileTimeInterval T, ∀ ξ : Phase,
      ∫ z : Phase, ‖predictionQ α χ row N lval (position (ξ - z)) (velocity (ξ - z)) -
          rieszKernel α (position (ξ - z))‖ ∂(vlasovMeasure g t) ≤
        Cclose * lval ^ (1 + (row.d : ℝ)))
    (hcap : ∀ z z' : Phase, ∫ r in (0 : ℝ)..(signH row N),
      ‖predictionQ α χ row N lval
        (position (independentRel flow.Φ s r z z'))
        (velocity (independentRel flow.Φ s r z z'))‖ ≤
      Ccap * lval ^ (-1 + (row.d : ℝ)))
    (i j k : Fin N) (z : Phase) :
    ‖((predictionOmitIndex (N := N) i j k).card : ℝ) •
        predictionForcePairMean α χ row N lval flow.Φ s u
          (vlasovMeasure (F N) s) z
      - predictionFieldIntegral α T g flow.Φ s u z‖ ≤
      Cclose * (signH row N * lval ^ (1 + (row.d : ℝ))) +
        3 * (Ccap * lval ^ (-1 + (row.d : ℝ))) / (N : ℝ) +
        2 * mixEta N * (C_Q * lval ^ (-2 : ℝ)) := by
  let c : ℝ := ((predictionOmitIndex (N := N) i j k).card : ℝ)
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hcard : (predictionOmitIndex (N := N) i j k).card ≤ N := by
    have := Finset.card_le_card
      (Finset.subset_univ (predictionOmitIndex (N := N) i j k))
    simpa using this
  have hcN : c ≤ (N : ℝ) := by
    dsimp [c]
    exact_mod_cast hcard
  have hshift := mix_predictionForcePairMean_shift_le hS hχ row hrow hN hl hs hu
    hCQ hQb z
  have hbias_g := mix_predictionForceBias_g_norm_le hS.hα hS.flat flow hS.frame
    hχ row hrow hN hl hs hu hCQ hCclose hCcap hQb hclose_g hcap i j k z
  have hsplit : c • predictionForcePairMean α χ row N lval flow.Φ s u
        (vlasovMeasure (F N) s) z
      - predictionFieldIntegral α T g flow.Φ s u z =
      c • (predictionForcePairMean α χ row N lval flow.Φ s u
          (vlasovMeasure (F N) s) z
        - predictionForcePairMean α χ row N lval flow.Φ s u
          (vlasovMeasure g s) z) +
      (c • predictionForcePairMean α χ row N lval flow.Φ s u
          (vlasovMeasure g s) z
        - predictionFieldIntegral α T g flow.Φ s u z) := by
    rw [smul_sub]
    abel
  have hBnn : 0 ≤ 2 * mixEta N * (C_Q * lval ^ (-2 : ℝ)) :=
    mul_nonneg (mul_nonneg (by norm_num) (mixEta_nonneg N))
      (mul_nonneg hCQ (Real.rpow_nonneg hl.le _))
  have hs1 : ‖c • (predictionForcePairMean α χ row N lval flow.Φ s u
        (vlasovMeasure (F N) s) z
      - predictionForcePairMean α χ row N lval flow.Φ s u
        (vlasovMeasure g s) z)‖
      ≤ 2 * mixEta N * (C_Q * lval ^ (-2 : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
    calc c * ‖predictionForcePairMean α χ row N lval flow.Φ s u
            (vlasovMeasure (F N) s) z
          - predictionForcePairMean α χ row N lval flow.Φ s u
            (vlasovMeasure g s) z‖
        ≤ c * (2 * mixEta N * (C_Q * lval ^ (-2 : ℝ)) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hshift hc0
      _ ≤ (N : ℝ) * (2 * mixEta N * (C_Q * lval ^ (-2 : ℝ)) / (N : ℝ)) := by
          apply mul_le_mul_of_nonneg_right hcN
          positivity
      _ = 2 * mixEta N * (C_Q * lval ^ (-2 : ℝ)) := by
          field_simp
  calc ‖c • predictionForcePairMean α χ row N lval flow.Φ s u
          (vlasovMeasure (F N) s) z
        - predictionFieldIntegral α T g flow.Φ s u z‖
      ≤ ‖c • (predictionForcePairMean α χ row N lval flow.Φ s u
            (vlasovMeasure (F N) s) z
          - predictionForcePairMean α χ row N lval flow.Φ s u
            (vlasovMeasure g s) z)‖ +
        ‖c • predictionForcePairMean α χ row N lval flow.Φ s u
            (vlasovMeasure g s) z
          - predictionFieldIntegral α T g flow.Φ s u z‖ := by
        rw [hsplit]
        exact norm_add_le _ _
    _ ≤ 2 * mixEta N * (C_Q * lval ^ (-2 : ℝ)) +
        (Cclose * (signH row N * lval ^ (1 + (row.d : ℝ))) +
          3 * (Ccap * lval ^ (-1 + (row.d : ℝ))) / (N : ℝ)) :=
        add_le_add hs1 hbias_g
    _ = Cclose * (signH row N * lval ^ (1 + (row.d : ℝ))) +
        3 * (Ccap * lval ^ (-1 + (row.d : ℝ))) / (N : ℝ) +
        2 * mixEta N * (C_Q * lval ^ (-2 : ℝ)) := by ring

end RieszChaos.ProofsB
