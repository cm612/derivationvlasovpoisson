module

public import VPFPChaos.Stops.Defs
public import VPFPChaos.Stops.AngularProfile
public import VPFPChaos.Setting.MainStatement
public import VPFPChaos.Setting.SecondaryStatements

/-!
# Interfaces between the exit estimates and the total exit probability

The statements of `exit_R_attractive` and of `exit_total`, as propositions. They allow the proofs of `exit_total` and of
`stop_in_original_variables` to be written before the last exit estimate is proved. They are hypotheses of
intermediate theorems only and disappear in the final ones.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace VPFPChaos.Stops
open VPFPChaos VPFPChaos.Hierarchy

/-- The statement of `exit_R_attractive` (eq:survive), for given `(l0, C0, CA, T0)`. -/
def ExitRAttractiveStatement (I : Interaction) : Prop :=
  I.ε = -1 → ∀ (l0 C0 CA : ℝ) (T0 : ℝ≥0),
    ∃ C : ℝ, ∀ M : ℝ, 1 ≤ M → ∃ N0 : ℕ, ∀ D : ExitData I, D.l0 = l0 → D.C0 = C0 → D.CA = CA → D.M = M → D.T ≤ T0 →
      N0 ≤ D.N → D.exitMass (fun _ z => BadR I.geom D.N (rStarE D.N I.ε) z) ≤
        ENNReal.ofReal (C * Real.exp (4 * M ^ 2) / Lg D.N)

/-- The statement of `exit_total`. -/
def ExitTotalStatement (I : Interaction) : Prop :=
  ∀ (α Mα Λ : ℝ), 0 < α →
    ∃ A0m : ℝ, ∀ l0 C0 : ℝ, ∃ A1 M1 : ℝ, ∀ M : ℝ, max M1 1 ≤ M → ∀ (CA : ℝ) (T0 : ℝ≥0) (Cs0 : ℝ), ∃ C : ℝ, ∃ N0 : ℕ, ∀ D : ExitData I,
      D.α = α → D.Mα = Mα → D.Λ = Λ → D.l0 = l0 → D.C0 = C0 → D.CA = CA → D.M = M → D.T ≤ T0 → D.Cs ≤ Cs0 →
        A0m ≤ D.A0 → A1 ≤ D.A → N0 ≤ D.N →
        D.totalExit ≤ ENNReal.ofReal (C * failureRate I D.N)

end VPFPChaos.Stops
