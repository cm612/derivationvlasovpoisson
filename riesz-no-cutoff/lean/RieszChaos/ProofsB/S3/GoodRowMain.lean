module

public import RieszChaos.ProofsB.S3.GoodRowAssembly
public import RieszChaos.ProofsB.S3.GoodS1Uniform
public import RieszChaos.ProofsB.S2.S2StatementsProved

/-!
# D3 for S3: `eq:good` for a single scale row with `row.d ≤ 2 - α`

Unconditional one-row good-event probability bound.  The only inputs are
the uniform S1 pointwise bracket bound (`predictionQ_norm_le_bracket_uniform`)
and the five S2 conditional estimates of `S2StatementsProved`, each applied
at the fixed row with hypothesis `(row.d : ℝ) ≤ 2 - α`.  No bound
`α ≤ maxSubcriticalAlpha` is assumed; the only exponent hypothesis is
`IsRieszExponent α` together with `(row.d : ℝ) ≤ 2 - α` (which forces
`α ≤ 2` since `row.d ≥ 0` for both sign rows), exactly as in PLAN-SIGN A3.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos

/-- Both sign rows have nonnegative `d`. -/
lemma row_d_nonneg_of_isSignScaleRow {row : ScalesRow} (hrow : IsSignScaleRow row) :
    0 ≤ (row.d : ℝ) := by
  rcases hrow with rfl | rfl <;>
    norm_num [scalesRowSubcritical, scalesRowCoulomb]

/-- `(row.d : ℝ) ≤ 2 - α` and `row.d ≥ 0` force `α ≤ 2`. -/
lemma row_alpha_le_two_of_d_le {α : ℝ} {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α) : α ≤ 2 := by
  have hd0 := row_d_nonneg_of_isSignScaleRow hrow
  linarith

/-- Construct the explicit one-row S1/S2 input structure from the uniform
S1 bracket bound and the five S2 conditional theorems at the fixed row. -/
lemma predictionInputsRow_of_S1_S2 {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hα : IsRieszExponent α) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) :
    PredictionInputsRow α T f χ flow row := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- q_norm (S1)
    obtain ⟨C, hC0, hC⟩ := predictionQ_norm_le_bracket_uniform hα hχ
    refine ⟨C, hC0, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN lval hS2 Y W
    have hl : 0 < lval := by
      rcases hS2 with hEq | hEq
      · rw [hEq]; exact signB_pos row hN
      · rw [hEq]; exact signBPrime_pos row hN
    have hlh : lval ≤ signH row N := by
      rcases hS2 with hEq | hEq
      · rw [hEq]; exact signB_le_signH row hrow hN
      · rw [hEq]; exact signBPrime_le_signH row hrow hN
    exact hC row hrow hN hl hlh Y W
  · -- q_close (S2)
    obtain ⟨C, hC0, hC⟩ := s2_conditional_Q_close_proved (row := row)
      hbase hχ hrow hα hd
    refine ⟨C, hC0, ?_⟩
    filter_upwards [hC] with N hN lval hS2 t ht ξ
    have h := hN lval hS2 t ht ξ
    calc ∫ z : Phase, ‖predictionQ α χ row N lval
            (position (ξ - z)) (velocity (ξ - z)) -
          rieszKernel α (position (ξ - z))‖ ∂(vlasovMeasure f t)
        = ∫ z : Phase, ‖predictionQ α χ row N lval
              (ξ.1 - z.1) (ξ.2 - z.2) -
            rieszKernel α (ξ.1 - z.1)‖ ∂(vlasovMeasure f t) := by
            apply integral_congr_ae
            filter_upwards with z
            rfl
      _ ≤ C * lval ^ (1 + (row.d : ℝ)) := h
  · -- M_mean (S2)
    intro η hη
    obtain ⟨C, hC0, hC⟩ := s2_conditional_M_proved (row := row)
      hbase hχ hrow hα hd η hη
    refine ⟨C, hC0, ?_⟩
    filter_upwards [hC] with N hN lval hS2 t ht ξ
    have h := hN lval hS2 t ht ξ
    calc ∫ z : Phase, predictionM row N lval
            (position (ξ - z)) (velocity (ξ - z)) ∂(vlasovMeasure f t)
        = ∫ z : Phase, predictionM row N lval
              (ξ.1 - z.1) (ξ.2 - z.2) ∂(vlasovMeasure f t) := by
            apply integral_congr_ae
            filter_upwards with z
            rfl
      _ ≤ C * (N : ℝ) ^ η := h
  · -- Q_time_sq (S2)
    intro η hη
    obtain ⟨C, hC0, hC⟩ := s2_conditional_Q_time_sq_proved (Φ := flow.Φ) (row := row)
      hbase hframe hχ hrow hα hd η hη
    refine ⟨C, hC0, ?_⟩
    filter_upwards [hC] with N hN lval hS2 s hs hsadd w'
    exact hN lval hS2 s hs hsadd w'
  · -- caps_force (S2)
    obtain ⟨C, hC0, hC⟩ := s2_caps_force_proved (Φ := flow.Φ) (row := row)
      hbase hframe hχ hrow hα hd
    refine ⟨C, hC0, ?_⟩
    filter_upwards [hC] with N hN lval hS2 s hs hsadd zi zk
    exact hN lval hS2 s hs hsadd zi zk
  · -- caps_M (S2)
    obtain ⟨C, hC0, hC⟩ := s2_caps_M_proved (Φ := flow.Φ) (row := row)
      hbase hframe hχ hrow hα hd
    refine ⟨C, hC0, ?_⟩
    filter_upwards [hC] with N hN lval hS2 s hs hsadd zi zk
    exact hN lval hS2 s hs hsadd zi zk

/-- **D3 for S3**: `eq:good` for one fixed sign row `row` with
`(row.d : ℝ) ≤ 2 - α`, with no hypothesis `α ≤ maxSubcriticalAlpha` and
arbitrary bad-event exponent `D`.  The event is the row-restricted
`PredictionGoodRow`; `PredictionGood` is its conjunction over the two sign
rows (`predictionGood_iff_forall_rows`). -/
theorem prediction_good_probability_row {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f} {row : ScalesRow}
    (hα : IsRieszExponent α) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∀ D : ℝ, ∀ᶠ N : ℕ in atTop,
      (productLaw f s N).real
        {Z : Config N | ¬ PredictionGoodRow 1 α T f χ row flow s N Z}
        ≤ (N : ℝ) ^ (-D) := by
  have hα2 : α ≤ 2 := row_alpha_le_two_of_d_le hrow hd
  exact prediction_row_good_probability_of_inputs hα hα2 hrow hbase hframe hχ
    (predictionInputsRow_of_S1_S2 hα hrow hd hbase hframe hχ) hs

/-- Two-row corollary: if both sign rows satisfy `row.d ≤ 2 - α` then the
full event `PredictionGood` holds with probability `1 - O_D(N^{-D})`.
This recovers the range `α ≤ maxSubcriticalAlpha` of the earlier
`prediction_good_probability` from the one-row theorem. -/
theorem prediction_good_probability_of_both_rows {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    (hα : IsRieszExponent α)
    (hd_sub : (scalesRowSubcritical.d : ℝ) ≤ 2 - α)
    (hd_coul : (scalesRowCoulomb.d : ℝ) ≤ 2 - α)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∀ D : ℝ, ∀ᶠ N : ℕ in atTop,
      (productLaw f s N).real
        {Z : Config N | ¬ PredictionGood 1 α T f χ flow s N Z}
        ≤ (N : ℝ) ^ (-D) := by
  intro D
  have hsub := prediction_good_probability_row hα (Or.inl rfl) hd_sub
    hbase hframe hχ hs (D + 1)
  have hcoul := prediction_good_probability_row hα (Or.inr rfl) hd_coul
    hbase hframe hχ hs (D + 1)
  filter_upwards [hsub, hcoul, eventually_ge_atTop (2 : ℕ)] with N hNsub hNcoul hN2
  have hsprof : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  haveI hprob_s : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  haveI hprob_prod : IsProbabilityMeasure (productLaw f s N) := by
    rw [productLaw_eq_pi]
    infer_instance
  haveI hfin_prod : IsFiniteMeasure (productLaw f s N) := by infer_instance
  have hNpos : 0 < (N : ℝ) := by
    have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  have hsubset : {Z : Config N | ¬ PredictionGood 1 α T f χ flow s N Z} ⊆
      {Z : Config N |
        ¬ PredictionGoodRow 1 α T f χ scalesRowSubcritical flow s N Z} ∪
      {Z : Config N |
        ¬ PredictionGoodRow 1 α T f χ scalesRowCoulomb flow s N Z} := by
    intro Z hZ
    by_contra hnot
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hnot
    apply hZ
    rw [predictionGood_iff_forall_rows]
    intro row hrow
    rcases hrow with rfl | rfl
    · exact hnot.1
    · exact hnot.2
  have hfin : (productLaw f s N)
      ({Z : Config N |
        ¬ PredictionGoodRow 1 α T f χ scalesRowSubcritical flow s N Z} ∪
       {Z : Config N |
        ¬ PredictionGoodRow 1 α T f χ scalesRowCoulomb flow s N Z}) ≠ ⊤ :=
    measure_ne_top _ _
  have h1 := measureReal_mono hsubset hfin
  have h2 := measureReal_union_le (μ := productLaw f s N)
    {Z : Config N |
      ¬ PredictionGoodRow 1 α T f χ scalesRowSubcritical flow s N Z}
    {Z : Config N |
      ¬ PredictionGoodRow 1 α T f χ scalesRowCoulomb flow s N Z}
  have h2le : (productLaw f s N).real
        ({Z : Config N |
          ¬ PredictionGoodRow 1 α T f χ scalesRowSubcritical flow s N Z} ∪
         {Z : Config N |
          ¬ PredictionGoodRow 1 α T f χ scalesRowCoulomb flow s N Z}) ≤
      (N : ℝ) ^ (-(D + 1)) + (N : ℝ) ^ (-(D + 1)) :=
    le_trans h2 (add_le_add hNsub hNcoul)
  have hN2le : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hmul : (2 : ℝ) * (N : ℝ) ^ (-(D + 1)) ≤
      (N : ℝ) * (N : ℝ) ^ (-(D + 1)) :=
    mul_le_mul_of_nonneg_right hN2le (Real.rpow_nonneg hNpos.le _)
  have hpow : (2 : ℝ) * (N : ℝ) ^ (-(D + 1)) ≤ (N : ℝ) ^ (-D) := by
    calc (2 : ℝ) * (N : ℝ) ^ (-(D + 1))
        ≤ (N : ℝ) * (N : ℝ) ^ (-(D + 1)) := hmul
      _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(D + 1)) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ ((1 : ℝ) + (-(D + 1))) :=
          (Real.rpow_add hNpos (1 : ℝ) (-(D + 1))).symm
      _ = (N : ℝ) ^ (-D) := by congr 1; ring
  have hsum : (N : ℝ) ^ (-(D + 1)) + (N : ℝ) ^ (-(D + 1)) =
      (2 : ℝ) * (N : ℝ) ^ (-(D + 1)) := by ring
  calc (productLaw f s N).real
        {Z : Config N | ¬ PredictionGood 1 α T f χ flow s N Z}
      ≤ (N : ℝ) ^ (-(D + 1)) + (N : ℝ) ^ (-(D + 1)) := le_trans h1 h2le
    _ = (2 : ℝ) * (N : ℝ) ^ (-(D + 1)) := hsum
    _ ≤ (N : ℝ) ^ (-D) := hpow

end RieszChaos
