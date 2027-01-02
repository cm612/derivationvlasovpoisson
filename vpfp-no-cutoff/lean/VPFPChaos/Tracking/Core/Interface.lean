module

public import VPFPChaos.Tracking.BackwardRefData

/-!
# Interface between the two halves of the backward core

`trkC_FlowSmooth`: for a smooth field whose derivatives are bounded on `[0,T] × Pos`, the endpoint map of the
reference flow for fixed noise is `Cⁿ` in the phase for every `n`, with derivatives of orders `1, …, n` bounded uniformly in the
noise, the times and the phase. The constant is qualitative: it may depend on everything (also `n`) except `w, s, t, z`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.S2
open scoped NNReal ENNReal

/-- Smoothness of the fixed-noise flow with uniform bounds. -/
def trkC_FlowSmooth : Prop :=
  ∀ (T C₀ ν : ℝ) (E : ℝ → Pos → Pos) (hT : 0 ≤ T) (hν0 : 0 ≤ ν) (hField : trkS2_FieldData T C₀ E),
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2) →
    (∀ j : ℕ, ∃ M : ℝ, ∀ q ∈ Icc (0 : ℝ) T ×ˢ (univ : Set Pos),
      ‖iteratedFDeriv ℝ j (fun p : ℝ × Pos => E p.1 p.2) q‖ ≤ M) →
    ∀ n : ℕ, ∃ M : ℝ, ∀ (w : C(ℝ≥0, Pos)) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ T →
      ContDiff ℝ n (trkS2_flowMap hField hT hν0 w s t) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ n → ∀ z : Phase,
        ‖iteratedFDeriv ℝ j (trkS2_flowMap hField hT hν0 w s t) z‖ ≤ M

end VPFPChaos.Tracking.Core
