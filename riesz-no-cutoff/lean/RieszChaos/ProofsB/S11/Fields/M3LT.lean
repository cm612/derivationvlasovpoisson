module

public import RieszChaos.ProofsB.S11.Fields.M3Bare
public import RieszChaos.ProofsB.S11DetBound

/-!
# m3 S11 integrability: LT fields (partial with explicit inputs)

Conditional proofs of `integrable_LT` and `interval_integrable_LT` from
explicit measurable/L¹ domination hypotheses, plus the exact `u = 0`
endpoint remainder.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

lemma m3_variationSize_nonneg (w : Phase) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ variationSize w u := by
  unfold variationSize
  have hdiv : 0 ≤ ‖position w‖ / u := div_nonneg (norm_nonneg _) hu
  linarith [norm_nonneg (velocity w)]

/-! ## Partial LT integrability from explicit variation-size integrability -/

lemma m3_integrable_LT_of_variation
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hmeas : ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
      ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N),
        Measurable (fun Z : Config N =>
          (1 - transEta χ row N u * switchCij χ row N i j Z) *
            |predictionLT α T f χ row flow n s N i j u Z|))
    (hvar : ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
      ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N),
        Integrable (fun Z : Config N =>
          variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u +
            variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u)
          (productLaw f s N)) :
    ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
      ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N),
        Integrable (fun Z : Config N =>
          (1 - transEta χ row N u * switchCij χ row N i j Z) *
            |predictionLT α T f χ row flow n s N i j u Z|) (productLaw f s N) := by
  obtain ⟨Cdet, hCdet0, hdet_ev⟩ := eventually_det_bound hbase hχ hrow hα hd hs
  filter_upwards [hmeas, hvar, hdet_ev, eventually_ge_atTop (1 : ℕ)]
    with N hmeasN hvarN hdetN hN
  intro i j hij u hu
  have hApos : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
  let c1 : ℝ := (signA row N) ^ (-3 + (row.d : ℝ))
  let c2 : ℝ := (signA row N) ^ (-2 + (row.d : ℝ))
  have hc10 : 0 ≤ c1 := Real.rpow_nonneg hApos.le _
  have hc20 : 0 ≤ c2 := Real.rpow_nonneg hApos.le _
  let M : ℝ := signH row N * c1 + c2
  have hH0 : 0 ≤ signH row N := (signH_pos'' row hN).le
  have hM0 : 0 ≤ M := add_nonneg (mul_nonneg hH0 hc10) hc20
  have hVsum_int := hvarN i j hij u hu
  have hdom : Integrable (fun Z : Config N =>
      (Cdet * M) * (variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u +
        variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u))
      (productLaw f s N) :=
    hVsum_int.const_mul (Cdet * M)
  refine hdom.mono' (hmeasN i j hij u hu).aestronglyMeasurable ?_
  filter_upwards with Z
  have hdet := hdetN i j hij u hu Z
  have hcut := m3_oneMinus_mem_Icc (χ := χ) hχ row hN hu.1.le i j Z
  have hD0 : 0 ≤ derivFactor row N u
      (predRelPos χ row flow n s N i j u Z) :=
    m3_derivFactor_nonneg row hN hu.1.le _
  have hDle : derivFactor row N u (predRelPos χ row flow n s N i j u Z) ≤
      u * c1 + c2 := m2_derivFactor_le hrow hN hu.1.le _
  have hDM : derivFactor row N u (predRelPos χ row flow n s N i j u Z) ≤ M := by
    dsimp [M]
    calc derivFactor row N u (predRelPos χ row flow n s N i j u Z)
        ≤ u * c1 + c2 := hDle
      _ ≤ signH row N * c1 + c2 := by
          have := mul_le_mul_of_nonneg_right hu.2 hc10
          linarith
      _ = signH row N * c1 + c2 := rfl
  let Vsum : ℝ :=
    variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u +
      variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u
  have hVsum0 : 0 ≤ Vsum :=
    add_nonneg (m3_variationSize_nonneg _ hu.1.le) (m3_variationSize_nonneg _ hu.1.le)
  have hcutD : (1 - transEta χ row N u * switchCij χ row N i j Z) *
      derivFactor row N u (predRelPos χ row flow n s N i j u Z) ≤ M := by
    have h := mul_le_mul hcut.2 hDM hD0 zero_le_one
    simpa using h
  have hLTnn : 0 ≤ (1 - transEta χ row N u * switchCij χ row N i j Z) *
      |predictionLT α T f χ row flow n s N i j u Z| :=
    mul_nonneg hcut.1 (abs_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hLTnn]
  calc (1 - transEta χ row N u * switchCij χ row N i j Z) *
        |predictionLT α T f χ row flow n s N i j u Z|
      ≤ Cdet * (1 - transEta χ row N u * switchCij χ row N i j Z) *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) * Vsum := hdet
    _ = Cdet * (((1 - transEta χ row N u * switchCij χ row N i j Z) *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z)) * Vsum) := by ring
    _ ≤ Cdet * (M * Vsum) := by
        refine mul_le_mul_of_nonneg_left ?_ hCdet0
        exact mul_le_mul_of_nonneg_right hcutD hVsum0
    _ = (Cdet * M) * Vsum := by ring

lemma m3_integrable_LT_proved_of_endpoint
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hmeas : ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
      ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N),
        Measurable (fun Z : Config N =>
          (1 - transEta χ row N u * switchCij χ row N i j Z) *
            |predictionLT α T f χ row flow n s N i j u Z|))
    (hvar : ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
      ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N),
        Integrable (fun Z : Config N =>
          variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u +
            variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u)
          (productLaw f s N))
    (hzero : ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
      Integrable (fun Z : Config N =>
        (1 - transEta χ row N 0 * switchCij χ row N i j Z) *
          |predictionLT α T f χ row flow n s N i j 0 Z|) (productLaw f s N)) :
    ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
      ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        Integrable (fun Z : Config N =>
          (1 - transEta χ row N u * switchCij χ row N i j Z) *
            |predictionLT α T f χ row flow n s N i j u Z|) (productLaw f s N) := by
  filter_upwards [m3_integrable_LT_of_variation hbase hχ hrow hα hd hs hmeas hvar,
    hzero] with N hIoc hZ
  intro i j hij u hu
  rcases eq_or_lt_of_le hu.1 with h0 | hpos
  · have hu0 : u = 0 := h0.symm
    subst hu0
    exact hZ i j hij
  · exact hIoc i j hij u ⟨hpos, hu.2⟩

lemma m3_interval_integrable_LT_of_uniform
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hmeasJoint : ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
      Measurable (fun p : Config N × ℝ =>
        (1 - m3_transEtaExt χ row N p.2 * switchCij χ row N i j p.1) *
          |predictionLT α T f χ row flow n s N i j p.2 p.1|))
    (hvarMajor : ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
      ∃ V : Config N → ℝ, Integrable V (productLaw f s N) ∧ (∀ Z, 0 ≤ V Z) ∧
        ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N), ∀ Z : Config N,
          variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u +
            variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u ≤ V Z) :
    ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
      IntervalIntegrable (fun u : ℝ =>
          ∫ Z : Config N,
            (1 - transEta χ row N u * switchCij χ row N i j Z) *
              |predictionLT α T f χ row flow n s N i j u Z|
            ∂(productLaw f s N)) volume 0 (signH row N) ∧
      IntervalIntegrable (fun u : ℝ =>
          ∫ Z : Config N,
            goodInd α T f χ flow s N Z *
              ((1 - transEta χ row N u * switchCij χ row N i j Z) *
                |predictionLT α T f χ row flow n s N i j u Z|)
            ∂(productLaw f s N)) volume 0 (signH row N) ∧
      IntervalIntegrable (fun u : ℝ =>
          ∫ Z : Config N,
            (1 - goodInd α T f χ flow s N Z) *
              ((1 - transEta χ row N u * switchCij χ row N i j Z) *
                |predictionLT α T f χ row flow n s N i j u Z|)
            ∂(productLaw f s N)) volume 0 (signH row N) := by
  obtain ⟨Cdet, hCdet0, hdet_ev⟩ := eventually_det_bound hbase hχ hrow hα hd hs
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  have hprob_v : IsProbabilityMeasure (vlasovMeasure f s) :=
    isProbabilityMeasure_vlasovMeasure_of_base hbase hsprof
  haveI : IsProbabilityMeasure (vlasovMeasure f s) := hprob_v
  have hprob : IsProbabilityMeasure (productLaw f s 10) := by
    rw [productLaw_eq_pi]
    infer_instance
  -- the proof instantiates at each N
  filter_upwards [hmeasJoint, hvarMajor, hdet_ev, eventually_ge_atTop (1 : ℕ)]
    with N hmeasN hvarN hdetN hN
  haveI : IsProbabilityMeasure (productLaw f s N) := by
    rw [productLaw_eq_pi]
    infer_instance
  intro i j hij
  have hH0 : 0 ≤ signH row N := (signH_pos'' row hN).le
  have hApos : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
  let c1 : ℝ := (signA row N) ^ (-3 + (row.d : ℝ))
  let c2 : ℝ := (signA row N) ^ (-2 + (row.d : ℝ))
  have hc10 : 0 ≤ c1 := Real.rpow_nonneg hApos.le _
  have hc20 : 0 ≤ c2 := Real.rpow_nonneg hApos.le _
  let M : ℝ := signH row N * c1 + c2
  have hM0 : 0 ≤ M := add_nonneg (mul_nonneg hH0 hc10) hc20
  let K : ℝ := Cdet * M
  have hK0 : 0 ≤ K := mul_nonneg hCdet0 hM0
  obtain ⟨V, hVint, hV0, hVbd⟩ := hvarN i j hij
  let F0 : Config N → ℝ → ℝ := fun Z u =>
    (1 - m3_transEtaExt χ row N u * switchCij χ row N i j Z) *
      |predictionLT α T f χ row flow n s N i j u Z|
  have hF0meas : Measurable (fun p : Config N × ℝ => F0 p.1 p.2) :=
    hmeasN i j hij
  have hbound0 : ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N), ∀ Z : Config N,
      0 ≤ F0 Z u ∧ F0 Z u ≤ K * V Z := by
    intro u hu Z
    have hEt := m3_transEtaExt_eq hχ row hN hu.1.le
    have hcut := m3_oneMinus_mem_Icc (χ := χ) hχ row hN hu.1.le i j Z
    have hdet := hdetN i j hij u hu Z
    have hD0 : 0 ≤ derivFactor row N u
        (predRelPos χ row flow n s N i j u Z) :=
      m3_derivFactor_nonneg row hN hu.1.le _
    have hDle : derivFactor row N u (predRelPos χ row flow n s N i j u Z) ≤
        u * c1 + c2 := m2_derivFactor_le hrow hN hu.1.le _
    have hDM : derivFactor row N u (predRelPos χ row flow n s N i j u Z) ≤ M := by
      dsimp [M]
      calc derivFactor row N u (predRelPos χ row flow n s N i j u Z)
          ≤ u * c1 + c2 := hDle
        _ ≤ signH row N * c1 + c2 := by
            have := mul_le_mul_of_nonneg_right hu.2 hc10
            linarith
        _ = signH row N * c1 + c2 := rfl
    have hVsum0 : 0 ≤ variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u +
        variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u :=
      add_nonneg (m3_variationSize_nonneg _ hu.1.le)
        (m3_variationSize_nonneg _ hu.1.le)
    have hVsum_le := hVbd u hu Z
    have hFeq : F0 Z u = (1 - transEta χ row N u * switchCij χ row N i j Z) *
        |predictionLT α T f χ row flow n s N i j u Z| := by
      unfold F0
      rw [hEt]
    have hnn : 0 ≤ F0 Z u := by
      rw [hFeq]
      exact mul_nonneg hcut.1 (abs_nonneg _)
    refine ⟨hnn, ?_⟩
    rw [hFeq]
    have hcutD : (1 - transEta χ row N u * switchCij χ row N i j Z) *
        derivFactor row N u (predRelPos χ row flow n s N i j u Z) ≤ M := by
      have h := mul_le_mul hcut.2 hDM hD0 zero_le_one
      simpa using h
    calc (1 - transEta χ row N u * switchCij χ row N i j Z) *
          |predictionLT α T f χ row flow n s N i j u Z|
        ≤ Cdet * (1 - transEta χ row N u * switchCij χ row N i j Z) *
            derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            (variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u +
              variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u) := hdet
      _ = Cdet * (((1 - transEta χ row N u * switchCij χ row N i j Z) *
            derivFactor row N u (predRelPos χ row flow n s N i j u Z)) *
            (variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u +
              variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u)) := by ring
      _ ≤ Cdet * (M * (variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u +
              variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u)) := by
          refine mul_le_mul_of_nonneg_left ?_ hCdet0
          exact mul_le_mul_of_nonneg_right hcutD hVsum0
      _ ≤ Cdet * (M * V Z) := by
          refine mul_le_mul_of_nonneg_left ?_ hCdet0
          exact mul_le_mul_of_nonneg_left hVsum_le hM0
      _ = K * V Z := by dsimp [K]; ring
  have hInt0 : IntervalIntegrable (fun u : ℝ => ∫ Z : Config N, F0 Z u
      ∂(productLaw f s N)) volume 0 (signH row N) :=
    m3_intervalIntegrable_inner_of_dom (μ := productLaw f s N)
      (F := F0) (A := V) (H := signH row N) (M := K)
      hH0 hK0 hF0meas hVint hV0 hbound0
  have hgood : MeasurableSet {Z : Config N | PredictionGood 1 α T f χ flow s N Z} :=
    measurableSet_predictionGood 1 hα hbase.toC2 hχ flow hs N
  have hGoodmeas : Measurable (fun Z : Config N => goodInd α T f χ flow s N Z) :=
    m3_goodInd_measurable hgood
  let Fg : Config N → ℝ → ℝ := fun Z u =>
    goodInd α T f χ flow s N Z * F0 Z u
  have hFgmeas : Measurable (fun p : Config N × ℝ => Fg p.1 p.2) :=
    (hGoodmeas.comp measurable_fst).mul hF0meas
  have hboundg : ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N), ∀ Z : Config N,
      0 ≤ Fg Z u ∧ Fg Z u ≤ K * V Z := by
    intro u hu Z
    have h0 := hbound0 u hu Z
    have hgin := m3_goodInd_mem_Icc (α := α) (T := T) (f := f) (χ := χ)
      (flow := flow) (s := s) (N := N) Z
    constructor
    · exact mul_nonneg hgin.1 h0.1
    · calc Fg Z u = goodInd α T f χ flow s N Z * F0 Z u := rfl
        _ ≤ 1 * F0 Z u := mul_le_mul_of_nonneg_right hgin.2 h0.1
        _ = F0 Z u := one_mul _
        _ ≤ K * V Z := h0.2
  have hIntg : IntervalIntegrable (fun u : ℝ => ∫ Z : Config N, Fg Z u
      ∂(productLaw f s N)) volume 0 (signH row N) :=
    m3_intervalIntegrable_inner_of_dom (μ := productLaw f s N)
      (F := Fg) (A := V) (H := signH row N) (M := K)
      hH0 hK0 hFgmeas hVint hV0 hboundg
  let Fb : Config N → ℝ → ℝ := fun Z u =>
    (1 - goodInd α T f χ flow s N Z) * F0 Z u
  have hBadmeas : Measurable (fun Z : Config N => 1 - goodInd α T f χ flow s N Z) :=
    measurable_const.sub hGoodmeas
  have hFbmeas : Measurable (fun p : Config N × ℝ => Fb p.1 p.2) :=
    (hBadmeas.comp measurable_fst).mul hF0meas
  have hboundb : ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N), ∀ Z : Config N,
      0 ≤ Fb Z u ∧ Fb Z u ≤ K * V Z := by
    intro u hu Z
    have h0 := hbound0 u hu Z
    have hgin := m3_goodInd_mem_Icc (α := α) (T := T) (f := f) (χ := χ)
      (flow := flow) (s := s) (N := N) Z
    have hb0 : 0 ≤ 1 - goodInd α T f χ flow s N Z := by linarith [hgin.2]
    have hb1 : 1 - goodInd α T f χ flow s N Z ≤ 1 := by linarith [hgin.1]
    constructor
    · exact mul_nonneg hb0 h0.1
    · calc Fb Z u = (1 - goodInd α T f χ flow s N Z) * F0 Z u := rfl
        _ ≤ 1 * F0 Z u := mul_le_mul_of_nonneg_right hb1 h0.1
        _ = F0 Z u := one_mul _
        _ ≤ K * V Z := h0.2
  have hIntb : IntervalIntegrable (fun u : ℝ => ∫ Z : Config N, Fb Z u
      ∂(productLaw f s N)) volume 0 (signH row N) :=
    m3_intervalIntegrable_inner_of_dom (μ := productLaw f s N)
      (F := Fb) (A := V) (H := signH row N) (M := K)
      hH0 hK0 hFbmeas hVint hV0 hboundb
  have hpos_u : ∀ u ∈ Set.uIoo (0 : ℝ) (signH row N), 0 < u := by
    intro u hu
    have hmin : min (0 : ℝ) (signH row N) = 0 := min_eq_left hH0
    have := hu.1
    rw [hmin] at this
    exact this
  refine ⟨?_, ?_, ?_⟩
  · refine hInt0.congr_uIoo ?_
    intro u hu
    have hu0 : 0 ≤ u := le_of_lt (hpos_u u hu)
    have hEt := m3_transEtaExt_eq hχ row hN hu0
    refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
    unfold F0
    rw [hEt]
  · refine hIntg.congr_uIoo ?_
    intro u hu
    have hu0 : 0 ≤ u := le_of_lt (hpos_u u hu)
    have hEt := m3_transEtaExt_eq hχ row hN hu0
    refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
    unfold Fg F0
    rw [hEt]
  · refine hIntb.congr_uIoo ?_
    intro u hu
    have hu0 : 0 ≤ u := le_of_lt (hpos_u u hu)
    have hEt := m3_transEtaExt_eq hχ row hN hu0
    refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
    unfold Fb F0
    rw [hEt]

end RieszChaos.ProofsB.S11
