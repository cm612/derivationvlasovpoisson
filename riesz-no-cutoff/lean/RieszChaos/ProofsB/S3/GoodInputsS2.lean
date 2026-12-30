module

public import RieszChaos.ProofsB.S3.GoodAssembly
public import RieszChaos.ProofsB.S3.GoodS1Uniform
public import RieszChaos.ProofsB.S2.S2StatementsProved

/-!
# Discharging `PredictionInputs` from S1 and S2

The adapter proves `PredictionInputs α T f χ flow` from the integrated
S1 pointwise bracket estimate (with its uniform constant extracted in
`GoodS1Uniform.lean`) and the five integrated S2 theorems in
`RieszChaos.ProofsB.S2.S2StatementsProved`.  The two sign rows have
separate constants in S2; they are combined by taking the maximum over
`scalesRowSubcritical` and `scalesRowCoulomb`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos

lemma position_sub_phase_eq (ξ z : Phase) : position (ξ - z) = ξ.1 - z.1 := rfl
lemma velocity_sub_phase_eq (ξ z : Phase) : velocity (ξ - z) = ξ.2 - z.2 := rfl

/-- The S2 hypothesis `row.d ≤ 2 - α` holds for both sign rows under
`α ≤ maxSubcriticalAlpha = 2 - subcriticalD`. -/
lemma row_d_le_two_sub_alpha {α : ℝ} (hα2 : α ≤ maxSubcriticalAlpha)
    {row : ScalesRow} (hrow : IsSignScaleRow row) :
    (row.d : ℝ) ≤ 2 - α := by
  have hmax : maxSubcriticalAlpha = 2 - subcriticalD :=
    maxSubcriticalAlpha_eq_two_sub_subcriticalD
  have hα_le2 : α ≤ 2 := by
    have : maxSubcriticalAlpha ≤ 2 := by norm_num [maxSubcriticalAlpha]
    linarith
  rcases hrow with rfl | rfl
  · have hd : (scalesRowSubcritical.d : ℝ) = subcriticalD :=
      scalesRowSubcritical_d_eq_subcriticalD
    linarith
  · have hd : (scalesRowCoulomb.d : ℝ) = 0 := by norm_num [scalesRowCoulomb]
    linarith

/-- Construct the explicit S1/S2 input structure from the integrated S1 and
S2 theorems. -/
lemma predictionInputs_of_S1_S2 {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f}
    (hα : IsRieszExponent α) (hα2 : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) :
    PredictionInputs α T f χ flow := by
  have hd_sub : (scalesRowSubcritical.d : ℝ) ≤ 2 - α :=
    row_d_le_two_sub_alpha hα2 (Or.inl rfl)
  have hd_coul : (scalesRowCoulomb.d : ℝ) ≤ 2 - α :=
    row_d_le_two_sub_alpha hα2 (Or.inr rfl)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- q_norm (S1)
    obtain ⟨C, hC0, hC⟩ := predictionQ_norm_le_bracket_uniform hα hχ
    refine ⟨C, hC0, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    intro row hrow lval hS2 Y W
    rcases hS2 with hEq | hEq
    · rw [hEq]
      exact hC row hrow hN (signB_pos row hN) (signB_le_signH row hrow hN) Y W
    · rw [hEq]
      exact hC row hrow hN (signBPrime_pos row hN) (signBPrime_le_signH row hrow hN) Y W
  · -- q_close
    obtain ⟨Csub, hCsub0, hsub⟩ := s2_conditional_Q_close_proved
      (row := scalesRowSubcritical) hbase hχ (Or.inl rfl) hα hd_sub
    obtain ⟨Ccoul, hCcoul0, hcoul⟩ := s2_conditional_Q_close_proved
      (row := scalesRowCoulomb) hbase hχ (Or.inr rfl) hα hd_coul
    refine ⟨max Csub Ccoul, le_trans hCsub0 (le_max_left _ _), ?_⟩
    filter_upwards [hsub, hcoul, eventually_ge_atTop (1 : ℕ)] with N hNsub hNcoul hN1
    intro row hrow lval hS2 t ht ξ
    have hl0 : 0 ≤ lval := by
      rcases hS2 with hEq | hEq
      · rw [hEq]; exact (signB_pos row hN1).le
      · rw [hEq]; exact (signBPrime_pos row hN1).le
    rcases hrow with rfl | rfl
    · have h := hNsub lval hS2 t ht ξ
      calc ∫ z : Phase, ‖predictionQ α χ scalesRowSubcritical N lval
              (position (ξ - z)) (velocity (ξ - z)) -
            rieszKernel α (position (ξ - z))‖ ∂(vlasovMeasure f t)
          = ∫ z : Phase, ‖predictionQ α χ scalesRowSubcritical N lval
              (ξ.1 - z.1) (ξ.2 - z.2) -
            rieszKernel α (ξ.1 - z.1)‖ ∂(vlasovMeasure f t) := by
              apply integral_congr_ae
              filter_upwards with z
              rw [position_sub_phase_eq, velocity_sub_phase_eq]
        _ ≤ Csub * lval ^ (1 + (scalesRowSubcritical.d : ℝ)) := h
        _ ≤ max Csub Ccoul * lval ^ (1 + (scalesRowSubcritical.d : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _)
              (Real.rpow_nonneg hl0 _)
    · have h := hNcoul lval hS2 t ht ξ
      calc ∫ z : Phase, ‖predictionQ α χ scalesRowCoulomb N lval
              (position (ξ - z)) (velocity (ξ - z)) -
            rieszKernel α (position (ξ - z))‖ ∂(vlasovMeasure f t)
          = ∫ z : Phase, ‖predictionQ α χ scalesRowCoulomb N lval
              (ξ.1 - z.1) (ξ.2 - z.2) -
            rieszKernel α (ξ.1 - z.1)‖ ∂(vlasovMeasure f t) := by
              apply integral_congr_ae
              filter_upwards with z
              rw [position_sub_phase_eq, velocity_sub_phase_eq]
        _ ≤ Ccoul * lval ^ (1 + (scalesRowCoulomb.d : ℝ)) := h
        _ ≤ max Csub Ccoul * lval ^ (1 + (scalesRowCoulomb.d : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _)
              (Real.rpow_nonneg hl0 _)
  · -- M_mean
    intro η hη
    obtain ⟨Csub, hCsub0, hsub⟩ := s2_conditional_M_proved
      (row := scalesRowSubcritical) hbase hχ (Or.inl rfl) hα hd_sub η hη
    obtain ⟨Ccoul, hCcoul0, hcoul⟩ := s2_conditional_M_proved
      (row := scalesRowCoulomb) hbase hχ (Or.inr rfl) hα hd_coul η hη
    refine ⟨max Csub Ccoul, le_trans hCsub0 (le_max_left _ _), ?_⟩
    filter_upwards [hsub, hcoul, eventually_ge_atTop (1 : ℕ)] with N hNsub hNcoul hN1
    intro row hrow lval hS2 t ht ξ
    rcases hrow with rfl | rfl
    · have h := hNsub lval hS2 t ht ξ
      calc ∫ z : Phase, predictionM scalesRowSubcritical N lval
              (position (ξ - z)) (velocity (ξ - z)) ∂(vlasovMeasure f t)
          = ∫ z : Phase, predictionM scalesRowSubcritical N lval
              (ξ.1 - z.1) (ξ.2 - z.2) ∂(vlasovMeasure f t) := by
              apply integral_congr_ae
              filter_upwards with z
              rw [position_sub_phase_eq, velocity_sub_phase_eq]
        _ ≤ Csub * (N : ℝ) ^ η := h
        _ ≤ max Csub Ccoul * (N : ℝ) ^ η :=
            mul_le_mul_of_nonneg_right (le_max_left _ _)
              (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    · have h := hNcoul lval hS2 t ht ξ
      calc ∫ z : Phase, predictionM scalesRowCoulomb N lval
              (position (ξ - z)) (velocity (ξ - z)) ∂(vlasovMeasure f t)
          = ∫ z : Phase, predictionM scalesRowCoulomb N lval
              (ξ.1 - z.1) (ξ.2 - z.2) ∂(vlasovMeasure f t) := by
              apply integral_congr_ae
              filter_upwards with z
              rw [position_sub_phase_eq, velocity_sub_phase_eq]
        _ ≤ Ccoul * (N : ℝ) ^ η := h
        _ ≤ max Csub Ccoul * (N : ℝ) ^ η :=
            mul_le_mul_of_nonneg_right (le_max_right _ _)
              (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  · -- Q_time_sq
    intro η hη
    obtain ⟨Csub, hCsub0, hsub⟩ := s2_conditional_Q_time_sq_proved
      (Φ := flow.Φ) (row := scalesRowSubcritical) hbase hframe hχ (Or.inl rfl)
      hα hd_sub η hη
    obtain ⟨Ccoul, hCcoul0, hcoul⟩ := s2_conditional_Q_time_sq_proved
      (Φ := flow.Φ) (row := scalesRowCoulomb) hbase hframe hχ (Or.inr rfl)
      hα hd_coul η hη
    refine ⟨max Csub Ccoul, le_trans hCsub0 (le_max_left _ _), ?_⟩
    filter_upwards [hsub, hcoul, eventually_ge_atTop (1 : ℕ)] with N hNsub hNcoul hN1
    intro row hrow lval hS2 s hs hsadd w'
    rcases hrow with rfl | rfl
    · have h := hNsub lval hS2 s hs hsadd w'
      have hNη : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg (Nat.cast_nonneg N) _
      have hH : 0 ≤ signH scalesRowSubcritical N := (signH_pos _ hN1).le
      exact le_trans h (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hNη) hH)
    · have h := hNcoul lval hS2 s hs hsadd w'
      have hNη : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg (Nat.cast_nonneg N) _
      have hH : 0 ≤ signH scalesRowCoulomb N := (signH_pos _ hN1).le
      exact le_trans h (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hNη) hH)
  · -- caps_force
    obtain ⟨Csub, hCsub0, hsub⟩ := s2_caps_force_proved
      (Φ := flow.Φ) (row := scalesRowSubcritical) hbase hframe hχ (Or.inl rfl)
      hα hd_sub
    obtain ⟨Ccoul, hCcoul0, hcoul⟩ := s2_caps_force_proved
      (Φ := flow.Φ) (row := scalesRowCoulomb) hbase hframe hχ (Or.inr rfl)
      hα hd_coul
    refine ⟨max Csub Ccoul, le_trans hCsub0 (le_max_left _ _), ?_⟩
    filter_upwards [hsub, hcoul, eventually_ge_atTop (1 : ℕ)] with N hNsub hNcoul hN1
    intro row hrow lval hS2 s hs hsadd zi zk
    have hl0 : 0 ≤ lval := by
      rcases hS2 with hEq | hEq
      · rw [hEq]; exact (signB_pos row hN1).le
      · rw [hEq]; exact (signBPrime_pos row hN1).le
    rcases hrow with rfl | rfl
    · have h := hNsub lval hS2 s hs hsadd zi zk
      exact le_trans h (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hl0 _))
    · have h := hNcoul lval hS2 s hs hsadd zi zk
      exact le_trans h (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg hl0 _))
  · -- caps_M
    obtain ⟨Csub, hCsub0, hsub⟩ := s2_caps_M_proved
      (Φ := flow.Φ) (row := scalesRowSubcritical) hbase hframe hχ (Or.inl rfl)
      hα hd_sub
    obtain ⟨Ccoul, hCcoul0, hcoul⟩ := s2_caps_M_proved
      (Φ := flow.Φ) (row := scalesRowCoulomb) hbase hframe hχ (Or.inr rfl)
      hα hd_coul
    refine ⟨max Csub Ccoul, le_trans hCsub0 (le_max_left _ _), ?_⟩
    filter_upwards [hsub, hcoul, eventually_ge_atTop (1 : ℕ)] with N hNsub hNcoul hN1
    intro row hrow lval hS2 s hs hsadd zi zk
    have hl0 : 0 ≤ lval := by
      rcases hS2 with hEq | hEq
      · rw [hEq]; exact (signB_pos row hN1).le
      · rw [hEq]; exact (signBPrime_pos row hN1).le
    rcases hrow with rfl | rfl
    · have h := hNsub lval hS2 s hs hsadd zi zk
      exact le_trans h (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hl0 _))
    · have h := hNcoul lval hS2 s hs hsadd zi zk
      exact le_trans h (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg hl0 _))

/-- Unconditional `eq:good`: no S1/S2 input is assumed; the hypotheses are
only the base profile, the Vlasov frame, the smooth cutoff and
`α ≤ maxSubcriticalAlpha = 2 - subcriticalD` (which contains the intended
subcritical range `α < 9 - sqrt 51`). -/
theorem prediction_good_probability {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    (hα : IsRieszExponent α) (hα2 : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∀ D : ℝ, ∀ᶠ N : ℕ in atTop,
      (productLaw f s N).real
        {Z : Config N | ¬ PredictionGood 1 α T f χ flow s N Z}
        ≤ (N : ℝ) ^ (-D) := by
  have hα_le2 : α ≤ 2 := by
    have hmax : maxSubcriticalAlpha ≤ 2 := by norm_num [maxSubcriticalAlpha]
    linarith
  exact prediction_good_probability_of_inputs hα hα_le2 hbase hframe hχ
    (predictionInputs_of_S1_S2 hα hα2 hbase hframe hχ) hs

/-- Existential-constant unconditional form of `eq:good`. -/
theorem prediction_good_probability_exists {α T : ℝ}
    {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {flow : IndependentVlasovFlow α T f}
    (hα : IsRieszExponent α) (hα2 : α ≤ maxSubcriticalAlpha)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, ∀ᶠ N : ℕ in atTop,
      (productLaw f s N).real
        {Z : Config N | ¬ PredictionGood C α T f χ flow s N Z}
        ≤ (N : ℝ) ^ (-D) :=
  ⟨1, by norm_num, prediction_good_probability hα hα2 hbase
    hframe hχ hs⟩

end RieszChaos
