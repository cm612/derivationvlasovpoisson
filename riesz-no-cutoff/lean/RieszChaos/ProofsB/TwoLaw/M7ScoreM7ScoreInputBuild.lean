module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M7Score.M7ScoreInputBuild
public import RieszChaos.ProofsB.TwoLaw.M6UniformM6RowBackgroundUniform
public import RieszChaos.ProofsB.TwoLaw.M6UniformM6RowSourceUniform
public import RieszChaos.ProofsB.TwoLaw.M7ScoreM1RowIcc
public import RieszChaos.ProofsB.TwoLaw.M7ScoreM7ScoreInput
public import RieszChaos.ProofsB.TwoLaw.M7ScoreRowUniformBare
public import RieszChaos.ProofsB.TwoLaw.M7ScoreRowUniformIntegrability
public import RieszChaos.ProofsB.TwoLaw.M7ScoreRowUniformRowMean
public import RieszChaos.ProofsB.TwoLaw.M7ScoreRowUniformSoft
public import RieszChaos.ProofsB.TwoLaw.M7ScoreRowUniformTiny
public import RieszChaos.ProofsB.TwoLaw.S11OneRowOneRowGood
public import RieszChaos.ProofsB.TwoLaw.S11MigrateM7M7TrpredGood
public import RieszChaos.ProofsB.TwoLaw.S11MigrateM7M7VariationAssembly
public import RieszChaos.ProofsB.TwoLaw.S11MigrateM7M7VariationCore
public import RieszChaos.ProofsB.TwoLaw.S9A4VlasovFrame

/-! Version for two laws of
`RieszChaos.ProofsB.M7Score.M7ScoreInputBuild`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected
open RieszChaos.ProofsB.S11Migrate.M7
open RieszChaos.ProofsB.S11RowMigrate

theorem m7sc_m7ScoreInput_of_bii_gen {symA : ℕ → ℝ → Phase → Pos} {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α) (hf : GPack α T f lawN lawD)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α)
    {flow : IndependentVlasovFlow α T f} {n : ℕ} (hn2 : 2 ≤ n)
    (hexp : predictionA1 row + predictionKappa +
      (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100)
    (hclamped : CoulombCutoff.IsTimeDepFlow
      (CoulombCutoff.vlasovField (flowClampedRieszField α T f)) flow.Φ)
    {K : ℝ} (hK : 0 ≤ K)
    (hbg : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ (i j : Fin N), i ≠ j → ∀ Z : Config N,
        PredictionGoodRow 1 α T f χ row flow s N Z →
          M7BackgroundSteps 2 K α T f χ row flow n s N i j Z)
    (htau : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ (i j : Fin N), i ≠ j → ∀ Z : Config N,
        PredictionGoodRow 1 α T f χ row flow s N Z →
          M7TestedSteps 2 K α T f χ row flow n s N i j Z)
    (hIntLT : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
      ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        Integrable (fun Z : Config N =>
          (1 - transEta χ row N u * switchCij χ row N i j Z) *
            |RieszChaos.ProofsB.cut_LT flow (symA N) χ row n s i j u Z|)
          (productLaw (lawN N) s N))
    (hIIntLT : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
      IntervalIntegrable (fun u : ℝ =>
          ∫ Z : Config N,
            (1 - transEta χ row N u * switchCij χ row N i j Z) *
              |RieszChaos.ProofsB.cut_LT flow (symA N) χ row n s i j u Z|
            ∂(productLaw (lawN N) s N)) volume 0 (signH row N) ∧
      IntervalIntegrable (fun u : ℝ =>
          ∫ Z : Config N,
            goodIndRow α T f χ row flow s N Z *
              ((1 - transEta χ row N u * switchCij χ row N i j Z) *
                |RieszChaos.ProofsB.cut_LT flow (symA N) χ row n s i j u Z|)
            ∂(productLaw (lawN N) s N)) volume 0 (signH row N) ∧
      IntervalIntegrable (fun u : ℝ =>
          ∫ Z : Config N,
            (1 - goodIndRow α T f χ row flow s N Z) *
              ((1 - transEta χ row N u * switchCij χ row N i j Z) *
                |RieszChaos.ProofsB.cut_LT flow (symA N) χ row n s i j u Z|)
            ∂(productLaw (lawN N) s N)) volume 0 (signH row N)) :
    Nonempty (M7ScoreInput_gen lawN symA α T f χ row flow n (m7InitC_gen hf.toGPath)) := by
  classical
  let hbase : GPack α T f lawN lawD := hf
  have hframe : IsVlasovFrame α T f flow.Φ :=
    RieszChaos.ProofsB.isVlasovFrame_of_characteristic_gen hα hbase.toGPath flow
  have hn1 : 1 ≤ n := by omega
  let C0 : ℝ := m7InitC_gen hbase.toGPath
  have hC0 : 0 ≤ C0 := m7InitC_nonneg_gen hbase.toGPath
  let M : ℝ := max 1 (max 2 K)
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  let Ctr : ℝ := 2 * (2 + K * M ^ (n + 1))
  have hCtr0 : 0 ≤ Ctr := by
    dsimp [Ctr]
    have h1 : 0 ≤ K * M ^ (n + 1) := mul_nonneg hK (pow_nonneg hM0 _)
    positivity
  
  have htr_ev : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ (i j : Fin N), i ≠ j → ∀ Z : Config N,
        PredictionGoodRow 1 α T f χ row flow s N Z →
        ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
          variationSize (testedVariationTs α T χ row flow.Φ n s N i j i n u Z) u ≤
              Ctr * (trpredSoft α f χ row N flow.Φ s n i j Z C0 +
                trpredBare α f χ row N flow.Φ s n i j Z C0) +
              (N : ℝ) ^ (-100 : ℝ) * ‖RieszChaos.ProofsB.S10.predictionDelta α f s N Z i‖ ∧
          variationSize (testedVariationTs α T χ row flow.Φ n s N i j j n u Z) u ≤
              Ctr * (trpredSoft α f χ row N flow.Φ s n j i Z C0 +
                trpredBare α f χ row N flow.Φ s n j i Z C0) +
              (N : ℝ) ^ (-100 : ℝ) * ‖RieszChaos.ProofsB.S10.predictionDelta α f s N Z j‖ := by
    filter_upwards [hbg, htau,
      m7_eq_trpred_good_row_uniform_JK_proved_gen (C := 1) (by norm_num)
        (flow := flow) hbase hframe hχ hrow hα hd hn2 hexp 2 K hK (by norm_num) C0 C0 hC0,
      eventually_ge_atTop (2 : ℕ)] with N hbgN htauN hjkN hN2
    intro s hs i j hij Z hgood u hu
    have hN1 : 1 ≤ N := by omega
    have hS5ij : M7VariationInputJK 2 K α T f χ row flow n s N i j Z C0 C0 := by
      exact Classical.choice (m7_variationInputJK_of_clamped_steps_gen (f := f) (χ := χ)
        (row := row) (flow := flow) (n := n) (s := s)
        hbase.toGPath hχ hrow hclamped hn1 (by norm_num : (0 : ℝ) ≤ 2) hK hs Z hN2 hij
        (hbgN s hs i j hij Z hgood) (htauN s hs i j hij Z hgood))
    have hS5ji : M7VariationInputJK 2 K α T f χ row flow n s N j i Z C0 C0 := by
      exact Classical.choice (m7_variationInputJK_of_clamped_steps_gen (f := f) (χ := χ)
        (row := row) (flow := flow) (n := n) (s := s)
        hbase.toGPath hχ hrow hclamped hn1 (by norm_num : (0 : ℝ) ≤ 2) hK hs Z hN2 (Ne.symm hij)
        (hbgN s hs j i (Ne.symm hij) Z hgood) (htauN s hs j i (Ne.symm hij) Z hgood))
    have hJK := hjkN s hs i j Z hij hgood hS5ij hS5ji
    have hcmp_i := m7sc_m7TrpredRHSJK_le_soft_add_bare
      (f := f) (χ := χ) (row := row) (flow := flow) (n := n) (s := s)
      (N := N) (i := i) (j := j) (Z := Z) (C0 := C0) (c := 2) (K := K)
      hrow hN1 hn1 (by norm_num : (0 : ℝ) ≤ 2) hK hC0 hij
    have hcmp_j := m7sc_m7TrpredRHSJK_le_soft_add_bare
      (f := f) (χ := χ) (row := row) (flow := flow) (n := n) (s := s)
      (N := N) (i := j) (j := i) (Z := Z) (C0 := C0) (c := 2) (K := K)
      hrow hN1 hn1 (by norm_num : (0 : ℝ) ≤ 2) hK hC0 (Ne.symm hij)
    have hSi : trpredSoft α f χ row N flow.Φ s n i j Z C0 +
        trpredBare α f χ row N flow.Φ s n i j Z C0 ≥ 0 := by
      rw [trpredSoft_eq_sourceRow_add_softJ]
      unfold trpredBare
      have hSr : 0 ≤ sourceRow α χ row N i j Z := by unfold sourceRow wbpQPair; positivity
      have hSb : 0 ≤ sourceBare α i j Z := by unfold sourceBare wbpKPair; positivity
      have hSJ : 0 ≤ softJ α f χ row N flow.Φ s n i j Z C0 :=
        m7sc_softJ_nonneg (flow := flow) hrow hN1 hC0 (i := i) (j := j)
      have hVB : 0 ≤ ∑ k ∈ predictionIndexSet i j,
          RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
            predictionVerrBare α χ row N flow.Φ s n i j Z C0 k :=
        Finset.sum_nonneg fun k hk => mul_nonneg
          (RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN1 (Or.inl rfl) flow.Φ s i k Z)
          (predictionVerrBare_nonneg hrow hN1 hC0 k hk)
      linarith
    have hSj : trpredSoft α f χ row N flow.Φ s n j i Z C0 +
        trpredBare α f χ row N flow.Φ s n j i Z C0 ≥ 0 := by
      rw [trpredSoft_eq_sourceRow_add_softJ]
      unfold trpredBare
      have hSr : 0 ≤ sourceRow α χ row N j i Z := by unfold sourceRow wbpQPair; positivity
      have hSb : 0 ≤ sourceBare α j i Z := by unfold sourceBare wbpKPair; positivity
      have hSJ : 0 ≤ softJ α f χ row N flow.Φ s n j i Z C0 :=
        m7sc_softJ_nonneg (flow := flow) hrow hN1 hC0 (i := j) (j := i)
      have hVB : 0 ≤ ∑ k ∈ predictionIndexSet j i,
          RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s j k Z *
            predictionVerrBare α χ row N flow.Φ s n j i Z C0 k :=
        Finset.sum_nonneg fun k hk => mul_nonneg
          (RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN1 (Or.inl rfl) flow.Φ s j k Z)
          (predictionVerrBare_nonneg hrow hN1 hC0 k hk)
      linarith
    constructor
    · have h1 := hJK.1 u hu
      have h2 : (2 : ℝ) * m7TrpredRHSJK 2 K α T f χ row flow n s N i j Z C0 ≤
          Ctr * (trpredSoft α f χ row N flow.Φ s n i j Z C0 +
            trpredBare α f χ row N flow.Φ s n i j Z C0) := by
        have := mul_le_mul_of_nonneg_left hcmp_i (by norm_num : (0 : ℝ) ≤ 2)
        dsimp [Ctr] at this ⊢
        nlinarith
      exact h1.trans (add_le_add h2 le_rfl)
    · have h1 := hJK.2 u hu
      rw [← m7_testedVariationTs_comm (Φ := flow.Φ) n s N i j j n u Z] at h1
      have h2 : (2 : ℝ) * m7TrpredRHSJK 2 K α T f χ row flow n s N j i Z C0 ≤
          Ctr * (trpredSoft α f χ row N flow.Φ s n j i Z C0 +
            trpredBare α f χ row N flow.Φ s n j i Z C0) := by
        have := mul_le_mul_of_nonneg_left hcmp_j (by norm_num : (0 : ℝ) ≤ 2)
        dsimp [Ctr] at this ⊢
        nlinarith
      exact h1.trans (add_le_add h2 le_rfl)
  
  refine ⟨{
    measurable_D := by
      intro N s i j u
      exact m2_measurable_D (α := α) (T := T) (f := f) (χ := χ) (row := row)
        (flow := flow) (n := n) (s := s) hχ N i j u
    measurable_cutoff := by
      intro N i j u
      have hN1 : 1 ≤ N := by have := i.isLt; omega
      exact measurable_const.sub
        (measurable_const.mul (m3_measurable_switchCij hχ row hN1 i j))
    good_meas := fun N s hs =>
      oneRow_good_measurableSet_gen 1 hα hbase.toGPath hχ row hrow flow hs N
    m1_unweighted := m7sc_m1_unweighted_icc_gen
      (f := f) hα hf hχ hrow hd (flow := flow) (n := n) hn1
    m1_weighted := m7sc_m1_weighted_icc_gen
      (f := f) hα hf hχ hrow hd (flow := flow) (n := n) hn1
    trpred := ⟨Ctr, hCtr0, htr_ev⟩
    row_mean := row_mean_row_field_of_tailExp_gen
      (f := f) (χ := χ) (row := row) (flow := flow) (n := n) (C0 := C0)
      hbase hframe hχ hrow hα hd hn2 hexp hC0
    row_source := RieszChaos.ProofsB.S11M6.m6_row_source_uniform_gen
      (f := f) (χ := χ) (row := row) (flow := flow)
      hbase hframe hχ hrow hα hd
    row_background := by
      have hRowMean : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
          ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
            (signH row N) ^ 2 *
                (∫ Z : Config N,
                  predictionRowMean (predictionIndexSet i j)
                    (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k)
                    ∂(productLaw (lawN N) s N)) ≤
              ((n : ℝ) + C0) * C * (N : ℝ) ^ η *
                ((signH row N) ^ 2 * signBPrime row N ^ (1 + (row.d : ℝ)) +
                  (signH row N) ^ 4 * signB row N ^ (1 + (row.d : ℝ)) +
                  (N : ℝ)⁻¹) :=
        row_mean_row_field_of_tailExp_gen (f := f) (χ := χ) (row := row)
          (flow := flow) (n := n) (C0 := C0) hbase hframe hχ hrow hα hd hn2 hexp hC0
      exact RieszChaos.ProofsB.S11M6.m6_row_background_proved_gen
        (f := f) (χ := χ) (row := row) (flow := flow) (n := n) (C0 := C0)
        hbase hframe hχ hrow hα hd hC0 hRowMean
    bare_decomp := bare_decomp_row_uniform_proved_gen
      (f := f) (χ := χ) (row := row) (flow := flow) (n := n) (C0 := C0)
      hbase hframe hχ hrow hα hd hC0
    soft_regular := soft_regular_row_uniform_proved_gen
      (f := f) (χ := χ) (row := row) (flow := flow) (n := n) (C0 := C0)
      hbase hframe hχ hrow hα hd hC0
    integrable_LT := hIntLT
    interval_integrable_LT := hIIntLT
    integrable_bare_term := integrable_bare_term_row_uniform_proved_gen
      (f := f) (χ := χ) (row := row) (flow := flow) (n := n) (C0 := C0)
      hbase hframe hχ hrow hα hd hC0
    interval_integrable_terms := interval_integrable_terms_row_uniform_proved_gen
      (f := f) (χ := χ) (row := row) (flow := flow) (n := n) (C0 := C0)
      hbase hframe hχ hrow hα hd hC0
    interval_integrable_source_soft := interval_integrable_source_soft_row_uniform_proved_gen
      (f := f) (χ := χ) (row := row) (flow := flow) (n := n) (C0 := C0)
      hbase hframe hχ hrow hα hd hC0
    tiny_regular := tiny_regular_row_uniform_proved_gen
      (f := f) (χ := χ) (row := row) (flow := flow) (n := n)
      hbase hχ hrow hα hd
    tiny_delta := by
      have h := tiny_delta_row_uniform_proved_gen
        (f := f) (χ := χ) (row := row) (flow := flow) (n := n)
        hbase hframe hχ hrow hα hd
      simpa only [goodTinyTermRow] using h
  }⟩

end RieszChaos.ProofsB.S11
