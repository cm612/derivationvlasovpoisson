module

public import VPFPChaos.Tracking.Core.Kolm.Bridge

/-!
# Hypotheses of the backward-equation step (L8)

Named propositions for the four inputs of the backward equation, each stated for a fixed `RefData`
datum: the Markov property (L6), the generator expansion (L7), the uniform bounds on the phase
derivatives (L3) and the joint continuity of the derivatives (L5).  The proofs of these inputs are
the open lemmas of the plan; the backward equation (L8) is proved from them.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.S2 VPFPChaos.Tracking.Interface VPFPChaos.Tracking.P3
open scoped NNReal ENNReal

variable {T C₀ ν : ℝ} {E : ℝ → Pos → Pos}

/-- (L6) The Markov property of the backward test. -/
def trkCK_MarkovProp (hField : trkS2_FieldData T C₀ E) (hT : 0 < T) (hν0 : 0 ≤ ν)
    (φ : Pos → ℝ) (a : ℝ) (y : Pos) (jc : Fin 3) (W : Measure C(ℝ≥0, Pos)) (t : ℝ) : Prop :=
  ∀ (s r : ℝ) (z : Phase), 0 ≤ s → s ≤ r → r ≤ t → t ≤ T →
    trkCK_U hField hT.le hν0 φ a y jc W t s z =
      ∫ w : C(ℝ≥0, Pos), trkCK_U hField hT.le hν0 φ a y jc W t r
        (trkS2_flowMap hField hT.le hν0 w s r z) ∂W

/-- (L7) The one-step generator expansion, uniform in the test function of the class. -/
def trkCK_GenProp (hField : trkS2_FieldData T C₀ E) (hT : 0 < T) (hν0 : 0 ≤ ν)
    (W : Measure C(ℝ≥0, Pos)) : Prop :=
  ∀ (K : ℝ), 0 ≤ K → ∀ (z : Phase) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ g : Phase → ℝ, ContDiff ℝ 3 g →
      (∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ y : Phase, ‖iteratedFDeriv ℝ j g y‖ ≤ K) →
      (∀ y : Phase, |g y| ≤ K) →
      ∀ (s h : ℝ), 0 ≤ s → 0 < h → h ≤ δ → s + h ≤ T →
        |(∫ w : C(ℝ≥0, Pos), g (trkS2_flowMap hField hT.le hν0 w s (s + h) z) ∂W)
          - g z - h * trkCK_Lop E ν s g z| ≤ ε * h

/-- (L3) Uniform bounds of all `z`-derivatives of the backward test, on `[0,t]`. -/
def trkCK_BoundProp (hField : trkS2_FieldData T C₀ E) (hT : 0 < T) (hν0 : 0 ≤ ν)
    (φ : Pos → ℝ) (a : ℝ) (y : Pos) (jc : Fin 3) (W : Measure C(ℝ≥0, Pos)) (t : ℝ) : Prop :=
  ∀ n : ℕ, ∃ K : ℝ, ∀ s ∈ Icc (0 : ℝ) t,
    ContDiff ℝ n (trkCK_U hField hT.le hν0 φ a y jc W t s) ∧
      ∀ j : ℕ, j ≤ n → ∀ z : Phase,
        ‖iteratedFDeriv ℝ j (trkCK_U hField hT.le hν0 φ a y jc W t s) z‖ ≤ K

/-- (L5) Joint continuity on `[0,t] × Phase` of all `z`-derivatives of the backward test. -/
def trkCK_ContProp (hField : trkS2_FieldData T C₀ E) (hT : 0 < T) (hν0 : 0 ≤ ν)
    (φ : Pos → ℝ) (a : ℝ) (y : Pos) (jc : Fin 3) (W : Measure C(ℝ≥0, Pos)) (t : ℝ) : Prop :=
  ∀ j : ℕ, ContinuousOn (fun p : ℝ × Phase =>
    iteratedFDeriv ℝ j (trkCK_U hField hT.le hν0 φ a y jc W t p.1) p.2) (Icc 0 t ×ˢ univ)

end VPFPChaos.Tracking.Core
