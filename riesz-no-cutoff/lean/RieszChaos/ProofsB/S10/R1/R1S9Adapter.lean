module

public import RieszChaos.ProofsB.S10.R1.R1Int
public import RieszChaos.ProofsB.S10.R1.R1S9Uniform

@[expose] public section
/-!
# Adapter from the proved S9 estimates to the off-diagonal `S9JInput`

The integrated `S9JInput` of `S10Defs` is stated for the raw off-diagonal
kernel `predictionJKernelOffDiag` (without the `1/N` prefactor of
`predictionJAt`).  The proved S9 theorems speak about `predictionJAt` /
`predictionJExpectation` / `predictionJWeightedExpectation`.  This module
removes the diagonal a.e. (the Vlasov measure is atomless) and multiplies
by `N`, constructing `S9JInput` for the paper range
`α ≤ maxSubcriticalAlpha`.
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB

/-- `predictionJAt 1` is `(1/N)` times the raw kernel. -/
lemma predictionJAt_one_eq (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) :
    RieszChaos.predictionJAt 1 row N lval Φ s z z' =
      (1 / (N : ℝ)) * predictionJKernel row N lval Φ s z z' := by
  unfold RieszChaos.predictionJAt RieszChaos.predictionJBracket
  rw [show predictionJKernel row N lval Φ s z z' =
      ∫ u in (0 : ℝ)..(signH row N),
        (u * predictionM row N lval
          (position (independentRel Φ s u z z'))
          (velocity (independentRel Φ s u z z')) +
          (if ‖position (independentRel Φ s u z z')‖ ≤
              3 * predictionRadius row N lval (velocity (independentRel Φ s u z z'))
            then (1 : ℝ) else 0) /
            (predictionRho row N lval (velocity (independentRel Φ s u z z')) *
              predictionRadius row N lval (velocity (independentRel Φ s u z z')) ^
                (2 - (row.d : ℝ)))) from rfl]

/-- The raw kernel and its off-diagonal version have the same integral
(since the Vlasov measure has no atoms). -/
lemma integral_predictionJKernelOffDiag_eq (f : ℝ → Phase → ℝ) (s : ℝ)
    (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (z : Phase) :
    (∫ z' : Phase, predictionJKernelOffDiag row N lval Φ s z z'
        ∂(vlasovMeasure f s)) =
      ∫ z' : Phase, predictionJKernel row N lval Φ s z z'
        ∂(vlasovMeasure f s) := by
  refine integral_congr_ae ?_
  filter_upwards [RieszChaos.ProofsB.S10.vlasovMeasure_ae_ne f s z] with z' hz'
  unfold predictionJKernelOffDiag
  rw [ite_eq_right hz']

/-- The same a.e. identification for the weighted kernel. -/
lemma integral_predictionJKernelOffDiag_mul_eq (f : ℝ → Phase → ℝ) (s : ℝ)
    (α : ℝ) (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (z : Phase) (ζ : Pos) :
    (∫ z' : Phase, predictionJKernelOffDiag row N lval Φ s z z' *
        ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s)) =
      ∫ z' : Phase, predictionJKernel row N lval Φ s z z' *
        ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s) := by
  refine integral_congr_ae ?_
  filter_upwards [RieszChaos.ProofsB.S10.vlasovMeasure_ae_ne f s z] with z' hz'
  unfold predictionJKernelOffDiag
  rw [ite_eq_right hz']

lemma row_d_le_two_sub_alpha_of_maxSubcriticalAlpha {α : ℝ} {row : ScalesRow}
    (hrow : IsSignScaleRow row) (hαmax : α ≤ maxSubcriticalAlpha) :
    (row.d : ℝ) ≤ 2 - α := by
  rcases hrow with rfl | rfl
  · have hmax : maxSubcriticalAlpha = 2 - subcriticalD :=
      maxSubcriticalAlpha_eq_two_sub_subcriticalD
    rw [hmax] at hαmax
    rw [scalesRowSubcritical_d_eq_subcriticalD]
    linarith
  · rw [maxSubcriticalAlpha_eq] at hαmax
    norm_num [scalesRowCoulomb]
    linarith

/-- The first `eq:J` estimate in the exact `S9JInput` normalisation
(`∫ predictionJKernelOffDiag ≤ C N^η h²`, without the `1/N` of
`predictionJAt`). -/
lemma s9JInput_eqJ_first_of_maxSubcriticalAlpha
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hα : IsRieszExponent α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∀ (row : ScalesRow), IsSignScaleRow row → ∀ η : ℝ, 0 < η →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
        ∀ lval : ℝ, IsS2Radius row N lval → ∀ z : Phase,
          (∫ z' : Phase, predictionJKernelOffDiag row N lval flow.Φ s z z'
              ∂(vlasovMeasure f s)) ≤
            C * (N : ℝ) ^ η * (signH row N) ^ 2 := by
  intro row hrow η hη
  have hd2 : (row.d : ℝ) ≤ 2 - α := row_d_le_two_sub_alpha_of_maxSubcriticalAlpha hrow hαmax
  obtain ⟨K, hK0, hK⟩ :=
    predictionJExpectation_le_uniform hbase flow hframe hrow hα hd2
      (C := 1) (by norm_num) (s := s) hs η hη
  refine ⟨K, hK0, ?_⟩
  filter_upwards [hK, eventually_ge_atTop 1] with N hKN hN
  intro lval hlval z
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hE : (∫ z' : Phase, predictionJKernelOffDiag row N lval flow.Φ s z z'
        ∂(vlasovMeasure f s)) =
      ∫ z' : Phase, predictionJKernel row N lval flow.Φ s z z'
        ∂(vlasovMeasure f s) :=
    integral_predictionJKernelOffDiag_eq f s row N lval flow.Φ z
  have hJ : (∫ z' : Phase, predictionJKernel row N lval flow.Φ s z z'
        ∂(vlasovMeasure f s)) =
      (N : ℝ) * predictionJExpectation f 1 row N lval flow.Φ s z := by
    unfold predictionJExpectation
    have hcongr : (fun z' : Phase => predictionJKernel row N lval flow.Φ s z z') =
        fun z' : Phase => (N : ℝ) *
          RieszChaos.predictionJAt 1 row N lval flow.Φ s z z' := by
      funext z'
      rw [predictionJAt_one_eq]
      field_simp [hNne]
    rw [hcongr, integral_const_mul]
  rw [hE, hJ]
  calc (N : ℝ) * predictionJExpectation f 1 row N lval flow.Φ s z
      ≤ (N : ℝ) * (K * (N : ℝ) ^ η * (signH row N) ^ 2 / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (hKN lval hlval z) hNpos.le
    _ = K * (N : ℝ) ^ η * (signH row N) ^ 2 := by
        field_simp [hNne]

/-- The weighted `eq:J` estimate in the exact `S9JInput` normalisation. -/
lemma s9JInput_eqJ_weighted_of_maxSubcriticalAlpha
    {α T : ℝ} {f : ℝ → Phase → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hα : IsRieszExponent α) (hαmax : α ≤ maxSubcriticalAlpha)
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∀ (row : ScalesRow), IsSignScaleRow row → ∀ η : ℝ, 0 < η →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
        ∀ lval : ℝ, IsS2Radius row N lval → ∀ z : Phase, ∀ ζ : Pos,
          (∫ z' : Phase, predictionJKernelOffDiag row N lval flow.Φ s z z' *
              ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s)) ≤
            C * (N : ℝ) ^ η := by
  intro row hrow η hη
  have hS : MicJSpatialShellBound α T f flow :=
    micJSpatialShellBound_proved_of_maxSubcriticalAlpha hbase flow hframe hα.one_lt hαmax
  have hV : MicJVelocityShellBound α T f flow :=
    micJVelocityShellBound_proved_of_maxSubcriticalAlpha hbase flow hframe hα.one_lt hαmax
  obtain ⟨K, hK0, hK⟩ :=
    predictionJWeightedExpectation_le_uniform hbase flow hframe hα hS hV hrow
      (C := 1) (by norm_num) (s := s) hs η hη
  refine ⟨K, hK0, ?_⟩
  filter_upwards [hK, eventually_ge_atTop 1] with N hKN hN
  intro lval hlval z ζ
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hE : (∫ z' : Phase, predictionJKernelOffDiag row N lval flow.Φ s z z' *
        ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s)) =
      ∫ z' : Phase, predictionJKernel row N lval flow.Φ s z z' *
        ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s) :=
    integral_predictionJKernelOffDiag_mul_eq f s α row N lval flow.Φ z ζ
  have hW : (∫ z' : Phase, predictionJKernel row N lval flow.Φ s z z' *
        ‖rieszKernel α (position z' - ζ)‖ ∂(vlasovMeasure f s)) =
      (N : ℝ) * predictionJWeightedExpectation f α 1 row N lval flow.Φ s z ζ := by
    unfold predictionJWeightedExpectation
    have hcongr : (fun z' : Phase => predictionJKernel row N lval flow.Φ s z z' *
          ‖rieszKernel α (position z' - ζ)‖) =
        fun z' : Phase => (N : ℝ) *
          (RieszChaos.predictionJAt 1 row N lval flow.Φ s z z' *
            ‖rieszKernel α (position z' - ζ)‖) := by
      funext z'
      rw [predictionJAt_one_eq]
      field_simp [hNne]
    rw [hcongr, integral_const_mul]
  rw [hE, hW]
  calc (N : ℝ) * predictionJWeightedExpectation f α 1 row N lval flow.Φ s z ζ
      ≤ (N : ℝ) * (K * (N : ℝ) ^ η / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (hKN lval hlval z ζ) hNpos.le
    _ = K * (N : ℝ) ^ η := by
        field_simp [hNne]

/-- The proved S9 estimates packaged as the exact `S9JInput` used by S10. -/
theorem s9JInput_proved_of_maxSubcriticalAlpha
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {flow : IndependentVlasovFlow α T f} {s : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hα : IsRieszExponent α)
    (hαmax : α ≤ maxSubcriticalAlpha) (hs : s ∈ Set.Icc (0 : ℝ) T) :
    S9JInput α T f χ flow s where
  le_H := by
    refine ⟨65, by norm_num, ?_⟩
    intro row hrow N hN lval hlval i k Z
    have h := predictionJ_le_predictionHPair (flow := flow) hframe hs row hrow
      hN hlval i k Z
    simpa [predictionH, predictionHPair, predictionMAt] using h
  eqJ_first := s9JInput_eqJ_first_of_maxSubcriticalAlpha hbase hframe hα hαmax hs
  eqJ_weighted :=
    s9JInput_eqJ_weighted_of_maxSubcriticalAlpha hbase hframe hα hαmax hs

end RieszChaos.ProofsB.S10.R1
