module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M7Score.RowUniformIntegrability
public import RieszChaos.ProofsB.TwoLaw.M7ScoreRowBoundedTerm
public import RieszChaos.ProofsB.TwoLaw.M7ScoreRowUniformSoft
public import RieszChaos.ProofsB.TwoLaw.S11FieldsM3Bare
public import RieszChaos.ProofsB.TwoLaw.S11FieldsSoftRegularCore
public import RieszChaos.ProofsB.TwoLaw.S11FieldsTinySupport
public import RieszChaos.ProofsB.TwoLaw.S11OneRowOneRowGood

/-! Version for two laws of
`RieszChaos.ProofsB.M7Score.RowUniformIntegrability`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11RowMigrate

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

theorem integrable_bare_term_row_uniform_proved_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {C0 : ℝ}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α) (hC0 : 0 ≤ C0) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ (i j : Fin N), i ≠ j →
      ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        Integrable (goodTermRow α T f χ row flow n s N i j u
          (fun Z => trpredBare α f χ row N flow.Φ s n i j Z C0))
          (productLaw (lawN N) s N) ∧
        Integrable (goodTermRow α T f χ row flow n s N i j u
          (fun Z => trpredBare α f χ row N flow.Φ s n j i Z C0))
          (productLaw (lawN N) s N) := by
  have hd0 : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hα2 : α ≤ 2 := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  intro s hs i j hij u hu
  have hgoodmeas : MeasurableSet
      {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z} :=
    oneRow_good_measurableSet_gen 1 hα hbase.toGPath hχ row hrow flow hs N
  have hθ_meas : Measurable (goodIndRow α T f χ row flow s N) :=
    goodIndRow_measurable hgoodmeas
  have hθ := goodIndRow_bounds (α := α) (T := T) (f := f) (χ := χ)
    (row := row) (flow := flow) (s := s) (N := N)
  constructor
  · have h := integrable_goodTermGen_gen (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (n := n) (s := s) (N := N)
      hbase hχ hrow hα hs hN i j hu hθ_meas hθ.1 hθ.2
      (θ := goodIndRow α T f χ row flow s N)
      (A := fun Z => trpredBare α f χ row N flow.Φ s n i j Z C0)
      (m3_trpredBare_measurable (flow := flow) (s := s) (n := n) hN i j C0)
      (m3_trpredBare_integrable_gen (flow := flow) (n := n) (s := s)
        hbase hframe hrow hα hα2 hs hN i j hij C0)
      (m3_trpredBare_nonneg_all hrow hN hC0)
    exact h
  · have h := integrable_goodTermGen_gen (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (n := n) (s := s) (N := N)
      hbase hχ hrow hα hs hN i j hu hθ_meas hθ.1 hθ.2
      (θ := goodIndRow α T f χ row flow s N)
      (A := fun Z => trpredBare α f χ row N flow.Φ s n j i Z C0)
      (m3_trpredBare_measurable (flow := flow) (s := s) (n := n) hN j i C0)
      (m3_trpredBare_integrable_gen (flow := flow) (n := n) (s := s)
        hbase hframe hrow hα hα2 hs hN j i (Ne.symm hij) C0)
      (m3_trpredBare_nonneg_all hrow hN hC0)
    exact h

theorem interval_integrable_terms_row_uniform_proved_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {C0 : ℝ}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α) (hC0 : 0 ≤ C0) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ (i j : Fin N), i ≠ j →
      IntervalIntegrable (fun u : ℝ =>
          ∫ Z : Config N,
            goodTermRow α T f χ row flow n s N i j u
              (fun Z => trpredSoft α f χ row N flow.Φ s n i j Z C0) Z
            ∂(productLaw (lawN N) s N)) volume 0 (signH row N) ∧
      IntervalIntegrable (fun u : ℝ =>
          ∫ Z : Config N,
            goodTermRow α T f χ row flow n s N i j u
              (fun Z => trpredBare α f χ row N flow.Φ s n i j Z C0) Z
            ∂(productLaw (lawN N) s N)) volume 0 (signH row N) ∧
      IntervalIntegrable (fun u : ℝ =>
          ∫ Z : Config N,
            goodTermRow α T f χ row flow n s N i j u
              (fun Z => trpredSoft α f χ row N flow.Φ s n j i Z C0) Z
            ∂(productLaw (lawN N) s N)) volume 0 (signH row N) ∧
      IntervalIntegrable (fun u : ℝ =>
          ∫ Z : Config N,
            goodTermRow α T f χ row flow n s N i j u
              (fun Z => trpredBare α f χ row N flow.Φ s n j i Z C0) Z
            ∂(productLaw (lawN N) s N)) volume 0 (signH row N) ∧
      IntervalIntegrable (fun u : ℝ =>
          ∫ Z : Config N,
            goodTinyTermRow α T f χ row flow n s N i j u Z ∂(productLaw (lawN N) s N))
        volume 0 (signH row N) := by
  have hd0 : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hα2 : α ≤ 2 := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    soft_regular_row_uniform_proved_gen (α := α) (T := T) (f := f) (χ := χ)
      (row := row) (flow := flow) (n := n) (C0 := C0)
      hbase hframe hχ hrow hα hd hC0] with N hN hsoftN
  intro s hs i j hij
  have hgoodmeas : MeasurableSet
      {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z} :=
    oneRow_good_measurableSet_gen 1 hα hbase.toGPath hχ row hrow flow hs N
  have hθ_meas : Measurable (goodIndRow α T f χ row flow s N) :=
    goodIndRow_measurable hgoodmeas
  have hθ := goodIndRow_bounds (α := α) (T := T) (f := f) (χ := χ)
    (row := row) (flow := flow) (s := s) (N := N)
  obtain ⟨hS0_i, hSm_i, hSi_i, hSind_i, hT0_i, hTm_i, hTi_i, hTind_i⟩ :=
    hsoftN s hs i j hij
  obtain ⟨hS0_j, hSm_j, hSi_j, hSind_j, hT0_j, hTm_j, hTi_j, hTind_j⟩ :=
    hsoftN s hs j i (Ne.symm hij)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact intervalIntegrable_goodTermGen_gen hbase hχ hrow hα hs hN i j
      (θ := goodIndRow α T f χ row flow s N) hθ_meas hθ.1 hθ.2
      hTm_i hTi_i hT0_i
  · exact intervalIntegrable_goodTermGen_gen hbase hχ hrow hα hs hN i j
      (θ := goodIndRow α T f χ row flow s N) hθ_meas hθ.1 hθ.2
      (m3_trpredBare_measurable (flow := flow) (s := s) (n := n) hN i j C0)
      (m3_trpredBare_integrable_gen (flow := flow) (n := n) (s := s)
        hbase hframe hrow hα hα2 hs hN i j hij C0)
      (m3_trpredBare_nonneg_all hrow hN hC0)
  · exact intervalIntegrable_goodTermGen_gen hbase hχ hrow hα hs hN i j
      (θ := goodIndRow α T f χ row flow s N) hθ_meas hθ.1 hθ.2
      hTm_j hTi_j hT0_j
  · exact intervalIntegrable_goodTermGen_gen hbase hχ hrow hα hs hN i j
      (θ := goodIndRow α T f χ row flow s N) hθ_meas hθ.1 hθ.2
      (m3_trpredBare_measurable (flow := flow) (s := s) (n := n) hN j i C0)
      (m3_trpredBare_integrable_gen (flow := flow) (n := n) (s := s)
        hbase hframe hrow hα hα2 hs hN j i (Ne.symm hij) C0)
      (m3_trpredBare_nonneg_all hrow hN hC0)
  · obtain ⟨CΔ, hCΔ0, hΔunif⟩ := m2_predictionDelta_L1_uniform_gen hbase hα hα2
    have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
    have hΔi := hΔunif s hsprof N i hs
    have hΔj := hΔunif s hsprof N j hs
    let A : Config N → ℝ := fun Z =>
      (N : ℝ) ^ (-100 : ℝ) *
        (‖predictionDelta α f s N Z i‖ + ‖predictionDelta α f s N Z j‖)
    have hAmeas : Measurable A := by
      have hi := m2_measurable_predictionDelta_norm_gen (hbase := hbase.toGPath) hs N i
      have hj := m2_measurable_predictionDelta_norm_gen (hbase := hbase.toGPath) hs N j
      exact (hi.add hj).const_mul _
    have hAint : Integrable A (productLaw (lawN N) s N) :=
      (hΔi.1.add hΔj.1).const_mul _
    have hA0 : ∀ Z : Config N, 0 ≤ A Z := by
      intro Z
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have h := intervalIntegrable_tinyGen_gen (α := α) (T := T) (f := f)
      (χ := χ) (row := row) (flow := flow) (n := n) (s := s) (N := N)
      hbase hχ hrow hα hs hN i j
      (θ := goodIndRow α T f χ row flow s N) hθ_meas hθ.1 hθ.2
      hAmeas hAint hA0
    exact h

theorem interval_integrable_source_soft_row_uniform_proved_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {C0 : ℝ}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α) (hC0 : 0 ≤ C0) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ (i j : Fin N), i ≠ j →
      IntervalIntegrable (fun u : ℝ =>
          ∫ Z : Config N,
            goodTermRow α T f χ row flow n s N i j u
              (fun Z => sourceRow α χ row N i j Z) Z
            ∂(productLaw (lawN N) s N)) volume 0 (signH row N) ∧
      IntervalIntegrable (fun u : ℝ =>
          ∫ Z : Config N,
            goodTermRow α T f χ row flow n s N i j u
              (fun Z => softJ α f χ row N flow.Φ s n i j Z C0) Z
            ∂(productLaw (lawN N) s N)) volume 0 (signH row N) := by
  have hd0 : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hα2 : α ≤ 2 := by linarith
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  intro s hs i j hij
  have hgoodmeas : MeasurableSet
      {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z} :=
    oneRow_good_measurableSet_gen 1 hα hbase.toGPath hχ row hrow flow hs N
  have hθ_meas : Measurable (goodIndRow α T f χ row flow s N) :=
    goodIndRow_measurable hgoodmeas
  have hθ := goodIndRow_bounds (α := α) (T := T) (f := f) (χ := χ)
    (row := row) (flow := flow) (s := s) (N := N)
  constructor
  · exact intervalIntegrable_goodTermGen_gen hbase hχ hrow hα hs hN i j
      (θ := goodIndRow α T f χ row flow s N) hθ_meas hθ.1 hθ.2
      (m2_sourceRow_measurable α hχ row N i j)
      (m2_integrable_sourceRow_gen hbase hχ hrow hα hα2 hs hN i j)
      (fun Z => m2_sourceRow_nonneg α χ row hN i j Z)
  · exact intervalIntegrable_goodTermGen_gen hbase hχ hrow hα hs hN i j
      (θ := goodIndRow α T f χ row flow s N) hθ_meas hθ.1 hθ.2
      (m2_measurable_softJ_gen (flow := flow) (n := n) (s := s)
        hbase.toGPath hχ hrow hN hs i j C0)
      (m2_integrable_softJ_gen (flow := flow) (n := n) (s := s)
        hbase hframe hχ hrow hα hα2 hs hN i j C0)
      (fun Z => m2_softJ_nonneg (flow := flow) (n := n) (s := s)
        (Z := Z) hrow hN hC0)

end RieszChaos.ProofsB.S11RowMigrate
