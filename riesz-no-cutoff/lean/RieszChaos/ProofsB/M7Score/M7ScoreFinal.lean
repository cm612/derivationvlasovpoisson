module

public import RieszChaos.ProofsB.S11Migrate.M7.M7ScorePackage
public import RieszChaos.ProofsB.M7Score.M7ScoreInputBuild
public import RieszChaos.ProofsB.M7Score.Pair.S11Pair
public import RieszChaos.ProofsB.M7Score.RowUniformTiny

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11Migrate.M7

lemma m7sc_m7ScoreGoodPart_nonneg
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ} :
    0 ≤ m7ScoreGoodPart α T f χ row flow n s N := by
  unfold m7ScoreGoodPart
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
  refine Finset.sum_nonneg fun j _ => ?_
  refine intervalIntegral.integral_nonneg (signH_pos'' row (by
    have := i.isLt; omega : 1 ≤ N)).le fun u hu => ?_
  exact integral_nonneg fun Z =>
    mul_nonneg (goodIndRow_mem_Icc (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (s := s) (N := N) Z).1
      (mul_nonneg (m7sc_oneMinus_mem_Icc hχ row (by
        have := i.isLt; omega : 1 ≤ N) hu.1 i j Z).1 (abs_nonneg _))

lemma m7sc_m7ScoreTinyPart_nonneg
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ} :
    0 ≤ m7ScoreTinyPart α T f χ row flow n s N := by
  unfold m7ScoreTinyPart
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
  refine Finset.sum_nonneg fun j _ => ?_
  refine intervalIntegral.integral_nonneg (signH_pos'' row (by
    have := i.isLt; omega : 1 ≤ N)).le fun u hu => ?_
  exact integral_nonneg fun Z => by
    have hg := (goodIndRow_mem_Icc (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (s := s) (N := N) Z).1
    have hD := derivFactor_nonneg (row := row) (by
      have := i.isLt; omega : 1 ≤ N) hu.1 (predRelPos χ row flow n s N i j u Z)
    have hpow : 0 ≤ (N : ℝ) ^ (-100 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hdel : 0 ≤ ‖RieszChaos.ProofsB.S10.predictionDelta α f s N Z i‖ +
        ‖RieszChaos.ProofsB.S10.predictionDelta α f s N Z j‖ := by positivity
    exact mul_nonneg hg (mul_nonneg hD (mul_nonneg hpow hdel))

/-- Positive-profile score `M7ScoreCutFields` from the named B-II step
hypotheses and the explicit LT/bad fields (the m3/m4 targets). -/
theorem m7sc_score_cutFields
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α) {K : ℝ} (hK : 0 ≤ K)
    (hbg : ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∀ (i j : Fin N), i ≠ j → ∀ Z : Config N,
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7BackgroundSteps 2 K α T f χ row flow n s N i j Z)
    (htau : ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∀ (i j : Fin N), i ≠ j → ∀ Z : Config N,
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7TestedSteps 2 K α T f χ row flow n s N i j Z)
    (hIntLT : ∀ᶠ n : ℕ in atTop, ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∀ (i j : Fin N), i ≠ j → ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
          Integrable (fun Z : Config N =>
            (1 - cutEta χ row N u * cutSwitch χ row i j Z) *
              |RieszChaos.ProofsB.cut_LT flow (velocityScore f) χ row n s i j u Z|)
            (productLaw f s N))
    (hIIntLT : ∀ᶠ n : ℕ in atTop, ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∀ (i j : Fin N), i ≠ j →
          IntervalIntegrable (fun u : ℝ =>
              ∫ Z : Config N,
                (1 - cutEta χ row N u * cutSwitch χ row i j Z) *
                  |RieszChaos.ProofsB.cut_LT flow (velocityScore f) χ row n s i j u Z|
                ∂(productLaw f s N)) volume 0 (signH row N) ∧
          IntervalIntegrable (fun u : ℝ =>
              ∫ Z : Config N,
                goodIndRow α T f χ row flow s N Z *
                  ((1 - cutEta χ row N u * cutSwitch χ row i j Z) *
                    |RieszChaos.ProofsB.cut_LT flow (velocityScore f) χ row n s i j u Z|)
                ∂(productLaw f s N)) volume 0 (signH row N) ∧
          IntervalIntegrable (fun u : ℝ =>
              ∫ Z : Config N,
                (1 - goodIndRow α T f χ row flow s N Z) *
                  ((1 - cutEta χ row N u * cutSwitch χ row i j Z) *
                    |RieszChaos.ProofsB.cut_LT flow (velocityScore f) χ row n s i j u Z|)
                ∂(productLaw f s N)) volume 0 (signH row N))
    (hBad : ∀ᶠ n : ℕ in atTop, ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
          m7ScoreBadPart α T f χ row flow n s N ≤
            C * (N : ℝ) ^ η * transcostBound row N) :
    M7ScoreCutFields α T f χ row where
  integrable_LT := hIntLT
  intervalIntegrable_LT := by
    filter_upwards [hIIntLT] with n hn
    intro flow hflow
    filter_upwards [hn flow hflow] with N hN
    intro s hs i j hij
    exact ⟨(hN s hs i j hij).2.1, (hN s hs i j hij).2.2⟩
  bad_bound := hBad
  tiny_bound := by
    refine Filter.Eventually.of_forall fun n => ?_
    intro flow hflow η hη
    let hbase : BaseProfile α T f := hf.toBaseProfile
    have hframe : IsVlasovFrame α T f flow.Φ :=
      RieszChaos.ProofsB.isVlasovFrame_of_characteristic hα hbase flow
    obtain ⟨C, hC, hev⟩ := RieszChaos.ProofsB.S11RowMigrate.tiny_delta_row_uniform_proved
      (f := f) (χ := χ) (row := row) (flow := flow) (n := n)
      hbase hframe hχ hrow hα hd η hη
    refine ⟨C, hC, ?_⟩
    filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with N hN hN1
    intro s hs
    have hTB0 : 0 ≤ transcostBound row N := S11.transcostBound_nonneg row hrow hN1
    have hTBnorm : ‖transcostBound row N‖ = transcostBound row N := by
      rw [Real.norm_eq_abs, abs_of_nonneg hTB0]
    have hEq : (1 / (N : ℝ)) *
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
          ∫ u in (0 : ℝ)..(signH row N),
            ∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTinyTermRow
                α T f χ row flow n s N i j u Z ∂(productLaw f s N) =
          m7ScoreTinyPart α T f χ row flow n s N := rfl
    have hbound := hN s hs
    rw [hEq, hTBnorm] at hbound
    calc m7ScoreTinyPart α T f χ row flow n s N
        ≤ ‖m7ScoreTinyPart α T f χ row flow n s N‖ := by
          rw [Real.norm_eq_abs]
          exact le_abs_self _
      _ ≤ C * (N : ℝ) ^ η * transcostBound row N := hbound
  good_bound := by
    obtain ⟨n₀, hn₀, htail⟩ := RieszChaos.ProofsB.S10.M1.exists_nat_tailExp row hrow
    filter_upwards [eventually_ge_atTop n₀, hIntLT, hIIntLT] with n hn hIntLTn hIIntLTn
    intro flow hflow η hη
    have hn2 : 2 ≤ n := by omega
    have hexp : predictionA1 row + predictionKappa +
        (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100 := htail n hn
    let hbase : BaseProfile α T f := hf.toBaseProfile
    have hframe : IsVlasovFrame α T f flow.Φ :=
      RieszChaos.ProofsB.isVlasovFrame_of_characteristic hα hbase flow
    have hIntU := hIntLTn flow hflow
    have hIIntU := hIIntLTn flow hflow
    obtain ⟨hIn⟩ := m7sc_m7ScoreInput_of_bii
      (f := f) hα hf hχ hrow hd hn2 hexp hflow hK
      (hbg n hn2 flow hflow) (htau n hn2 flow hflow) hIntU hIIntU
    obtain ⟨C, hC, hev⟩ := m7sc_transcostGoodPart_starbound
      (f := f) hbase hframe hχ hrow hα hd (m7InitC_nonneg hbase) hIn η hη
    refine ⟨C, hC, ?_⟩
    filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with N hN hN1
    intro s hs
    have hTB0 : 0 ≤ transcostBound row N := S11.transcostBound_nonneg row hrow hN1
    have hTBnorm : ‖transcostBound row N‖ = transcostBound row N := by
      rw [Real.norm_eq_abs, abs_of_nonneg hTB0]
    have hEqGood : m7sc_scoreGoodPartRow α T f χ row flow n s N =
        m7ScoreGoodPart α T f χ row flow n s N := rfl
    have hbound := hN s hs
    rw [hEqGood, hTBnorm] at hbound
    have hpart : m7ScoreGoodPart α T f χ row flow n s N ≤
        ‖m7ScoreGoodPart α T f χ row flow n s N‖ := by
      rw [Real.norm_eq_abs]
      exact le_abs_self _
    have htiny : 0 ≤ m7ScoreTinyPart α T f χ row flow n s N :=
      m7sc_m7ScoreTinyPart_nonneg
    calc m7ScoreGoodPart α T f χ row flow n s N
        ≤ ‖m7ScoreGoodPart α T f χ row flow n s N‖ := hpart
      _ ≤ C * (N : ℝ) ^ η * transcostBound row N := hbound
      _ ≤ C * (N : ℝ) ^ η * transcostBound row N +
            m7ScoreTinyPart α T f χ row flow n s N := le_add_of_nonneg_right htiny

/-- Conditional positive-profile score `cut_transcost_input`. -/
theorem m7sc_cut_transcost_input
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α) {K : ℝ} (hK : 0 ≤ K)
    (hbg : ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∀ (i j : Fin N), i ≠ j → ∀ Z : Config N,
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7BackgroundSteps 2 K α T f χ row flow n s N i j Z)
    (htau : ∀ n : ℕ, 2 ≤ n → ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∀ (i j : Fin N), i ≠ j → ∀ Z : Config N,
          PredictionGoodRow 1 α T f χ row flow s N Z →
            M7TestedSteps 2 K α T f χ row flow n s N i j Z)
    (hIntLT : ∀ᶠ n : ℕ in atTop, ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∀ (i j : Fin N), i ≠ j → ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
          Integrable (fun Z : Config N =>
            (1 - cutEta χ row N u * cutSwitch χ row i j Z) *
              |RieszChaos.ProofsB.cut_LT flow (velocityScore f) χ row n s i j u Z|)
            (productLaw f s N))
    (hIIntLT : ∀ᶠ n : ℕ in atTop, ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∀ (i j : Fin N), i ≠ j →
          IntervalIntegrable (fun u : ℝ =>
              ∫ Z : Config N,
                (1 - cutEta χ row N u * cutSwitch χ row i j Z) *
                  |RieszChaos.ProofsB.cut_LT flow (velocityScore f) χ row n s i j u Z|
                ∂(productLaw f s N)) volume 0 (signH row N) ∧
          IntervalIntegrable (fun u : ℝ =>
              ∫ Z : Config N,
                goodIndRow α T f χ row flow s N Z *
                  ((1 - cutEta χ row N u * cutSwitch χ row i j Z) *
                    |RieszChaos.ProofsB.cut_LT flow (velocityScore f) χ row n s i j u Z|)
                ∂(productLaw f s N)) volume 0 (signH row N) ∧
          IntervalIntegrable (fun u : ℝ =>
              ∫ Z : Config N,
                (1 - goodIndRow α T f χ row flow s N Z) *
                  ((1 - cutEta χ row N u * cutSwitch χ row i j Z) *
                    |RieszChaos.ProofsB.cut_LT flow (velocityScore f) χ row n s i j u Z|)
                ∂(productLaw f s N)) volume 0 (signH row N))
    (hBad : ∀ᶠ n : ℕ in atTop, ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
          m7ScoreBadPart α T f χ row flow n s N ≤
            C * (N : ℝ) ^ η * transcostBound row N) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n ≥ n₀,
      ∀ flow : IndependentVlasovFlow α T f,
      CoulombCutoff.IsTimeDepFlow
        (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ →
      ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
          cut_transcost flow f (velocityScore f) χ row n N s ≤
            C * (N : ℝ) ^ η * transcostBound row N := by
  exact m7_cut_transcost_input_of_fields hα hf hrow hd hχ
    (m7sc_score_cutFields hα hf hχ hrow hd hK hbg htau hIntLT hIIntLT hBad)

end RieszChaos.ProofsB.S11
