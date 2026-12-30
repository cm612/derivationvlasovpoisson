module

public import RieszChaos.ProofsB.S11.Fields.M3Bare

/-!
# m3 S11 integrability: closed fields

The three closed `S11Input` integrability fields:
`integrable_bare_term`, `interval_integrable_terms`,
`interval_integrable_source_soft`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

lemma m3_integrable_bare_term_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {C0 : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hC0 : 0 ≤ C0) :
    ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
      ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        Integrable (goodTerm α T f χ row flow n s N i j u
          (fun Z => trpredBare α f χ row N flow.Φ s n i j Z C0))
          (productLaw f s N) ∧
        Integrable (goodTerm α T f χ row flow n s N i j u
          (fun Z => trpredBare α f χ row N flow.Φ s n j i Z C0))
          (productLaw f s N) := by
  have hd0 : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hα2 : α ≤ 2 := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  intro i j hij u hu
  constructor
  · exact m3_integrable_goodTerm hbase hχ hrow hα hs hN i j hu
      (m3_trpredBare_measurable (flow := flow) (s := s) (n := n) hN i j C0)
      (m3_trpredBare_integrable (flow := flow) (n := n) (s := s)
        hbase hframe hrow hα hα2 hs hN i j hij C0)
      (m3_trpredBare_nonneg_all hrow hN hC0)
  · exact m3_integrable_goodTerm hbase hχ hrow hα hs hN i j hu
      (m3_trpredBare_measurable (flow := flow) (s := s) (n := n) hN j i C0)
      (m3_trpredBare_integrable (flow := flow) (n := n) (s := s)
        hbase hframe hrow hα hα2 hs hN j i (Ne.symm hij) C0)
      (m3_trpredBare_nonneg_all hrow hN hC0)

lemma m3_interval_integrable_terms_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {C0 : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hC0 : 0 ≤ C0) :
    ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
      IntervalIntegrable (fun u : ℝ =>
          ∫ Z : Config N,
            goodInd α T f χ flow s N Z *
              ((1 - transEta χ row N u * switchCij χ row N i j Z) *
                (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                  trpredSoft α f χ row N flow.Φ s n i j Z C0))
            ∂(productLaw f s N)) volume 0 (signH row N) ∧
      IntervalIntegrable (fun u : ℝ =>
          ∫ Z : Config N,
            goodInd α T f χ flow s N Z *
              ((1 - transEta χ row N u * switchCij χ row N i j Z) *
                (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                  trpredBare α f χ row N flow.Φ s n i j Z C0))
            ∂(productLaw f s N)) volume 0 (signH row N) ∧
      IntervalIntegrable (fun u : ℝ =>
          ∫ Z : Config N,
            goodInd α T f χ flow s N Z *
              ((1 - transEta χ row N u * switchCij χ row N i j Z) *
                (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                  trpredSoft α f χ row N flow.Φ s n j i Z C0))
            ∂(productLaw f s N)) volume 0 (signH row N) ∧
      IntervalIntegrable (fun u : ℝ =>
          ∫ Z : Config N,
            goodInd α T f χ flow s N Z *
              ((1 - transEta χ row N u * switchCij χ row N i j Z) *
                (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                  trpredBare α f χ row N flow.Φ s n j i Z C0))
            ∂(productLaw f s N)) volume 0 (signH row N) ∧
      IntervalIntegrable (fun u : ℝ =>
          ∫ Z : Config N,
            goodInd α T f χ flow s N Z *
              (derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
                ((N : ℝ) ^ (-100 : ℝ) *
                  (‖predictionDelta α f s N Z i‖ +
                    ‖predictionDelta α f s N Z j‖)))
            ∂(productLaw f s N)) volume 0 (signH row N) := by
  have hd0 : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hα2 : α ≤ 2 := by linarith
  filter_upwards [m2_soft_regular_proved hbase hframe hχ hrow hα hd hs hC0,
    eventually_ge_atTop (1 : ℕ)] with N hsoft hN
  intro i j hij
  obtain ⟨hS0_i, hSm_i, hSi_i, hSind_i, hT0_i, hTm_i, hTi_i, hTind_i⟩ :=
    hsoft i j hij
  obtain ⟨hS0_j, hSm_j, hSi_j, hSind_j, hT0_j, hTm_j, hTi_j, hTind_j⟩ :=
    hsoft j i (Ne.symm hij)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact m3_intervalIntegrable_goodTerm hbase hχ hrow hα hs hN i j
      hTm_i hTi_i hT0_i
  · exact m3_intervalIntegrable_goodTerm hbase hχ hrow hα hs hN i j
      (m3_trpredBare_measurable (flow := flow) (s := s) (n := n) hN i j C0)
      (m3_trpredBare_integrable (flow := flow) (n := n) (s := s)
        hbase hframe hrow hα hα2 hs hN i j hij C0)
      (m3_trpredBare_nonneg_all hrow hN hC0)
  · exact m3_intervalIntegrable_goodTerm hbase hχ hrow hα hs hN i j
      hTm_j hTi_j hT0_j
  · exact m3_intervalIntegrable_goodTerm hbase hχ hrow hα hs hN i j
      (m3_trpredBare_measurable (flow := flow) (s := s) (n := n) hN j i C0)
      (m3_trpredBare_integrable (flow := flow) (n := n) (s := s)
        hbase hframe hrow hα hα2 hs hN j i (Ne.symm hij) C0)
      (m3_trpredBare_nonneg_all hrow hN hC0)
  · exact m3_intervalIntegrable_tiny hbase hχ hrow hα hα2 hs hN i j

lemma m3_interval_integrable_source_soft_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {C0 : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hC0 : 0 ≤ C0) :
    ∀ᶠ N : ℕ in atTop, ∀ (i j : Fin N), i ≠ j →
      IntervalIntegrable (fun u : ℝ =>
          ∫ Z : Config N,
            goodTerm α T f χ row flow n s N i j u
              (fun Z => sourceRow α χ row N i j Z) Z
            ∂(productLaw f s N)) volume 0 (signH row N) ∧
      IntervalIntegrable (fun u : ℝ =>
          ∫ Z : Config N,
            goodTerm α T f χ row flow n s N i j u
              (fun Z => softJ α f χ row N flow.Φ s n i j Z C0) Z
            ∂(productLaw f s N)) volume 0 (signH row N) := by
  have hd0 : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hα2 : α ≤ 2 := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  intro i j hij
  constructor
  · exact m3_intervalIntegrable_goodTerm hbase hχ hrow hα hs hN i j
      (m2_sourceRow_measurable α hχ row N i j)
      (m2_integrable_sourceRow hbase hχ hrow hα hα2 hs hN i j)
      (fun Z => m2_sourceRow_nonneg α χ row hN i j Z)
  · exact m3_intervalIntegrable_goodTerm hbase hχ hrow hα hs hN i j
      (m2_measurable_softJ (flow := flow) (n := n) (s := s)
        hbase hχ hrow hN hs i j C0)
      (m2_integrable_softJ (flow := flow) (n := n) (s := s)
        hbase hframe hχ hrow hα hα2 hs hN i j C0)
      (fun Z => m2_softJ_nonneg (flow := flow) (n := n) (s := s)
        (Z := Z) hrow hN hC0)

end RieszChaos.ProofsB.S11
