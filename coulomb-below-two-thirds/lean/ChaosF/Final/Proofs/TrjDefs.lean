module

public import ChaosF.Section4.Proofs.FrameNearInputs
public import ChaosF.Section4.StepDefs

/-! # Part F, `main_trajectories`: the propositions used as hypotheses (prefix `trj_`)

The open inputs of the trajectory argument are written here as `def`s, each a verbatim copy of a frozen statement:
* `FrameRunExistsStatement` (copy of `run_exists`, Section4/Frame.lean L58; reused from Section4/Proofs/FrameNearInputs.lean);
* `FrameInnerListsStatement` (copy of `inner_lists`, Section4/StepNodes.lean L212; no copy existed in Section4/Proofs);
* `TrjSmallStmt`, `TrjLargeStmt`, `TrjFarStmt`, `TrjNearStmt`: the four trajectory estimates of the brief, all in `Tested` form.

`TrjSmallStmt` has no run in it: its inner steps are given by `startOf`/`endOf`, and the run is only
used inside the proof of `trj_small`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

/-- Copy of `ChaosF.inner_lists` (Section4/StepNodes.lean L212), verbatim. -/
def FrameInnerListsStatement : Prop :=
  ∀ (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos),
    ∃ C : ℝ, 0 < C ∧ ∃ m m₁ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te,
        ∃ S₀ S : Finset (Fin N), S4.InnerLists (R.inner E Z te j) E χ Z (C * logScale N ^ m) m₁ S₀ S

/-- The number of pairs `i < i'` whose positions come within `r` at some time of `[a,b]`. -/
noncomputable def trjPairCount {N : ℕ} (Z : ℝ → Config N) (a b r : ℝ) : ℕ :=
  ((Finset.univ : Finset (Fin N × Fin N)).filter fun p => p.1 < p.2 ∧ ∃ u ∈ Icc a b, ‖(Z u p.1).1 - (Z u p.2).1‖ ≤ r).card

/-- Small-scale pair counts on the inner steps of the first `te` (the estimate `TrjSmall`). The inner
steps are the intervals `[startOf (innerLen T N) j, endOf (innerLen T N) te j]`; no run appears here
(the run is produced inside the proof, by `run_exists`, which needs `E.ζ = ζ`). -/
def TrjSmallStmt (ζ : ℝ → ℝ) (T pad Cf cf a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    Tested (N := N) E a mt fun Z te => ∀ r : ℝ, E.ε N ≤ r → r ≤ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) →
      ∑ j ∈ Finset.range (nSteps (innerLen T N) te),
        (trjPairCount Z (startOf (innerLen T N) j) (endOf (innerLen T N) te j) r : ℝ) ≤
        C * (N : ℝ) ^ 2 * r ^ 2

/-- Large-scale pair counts over the whole interval `[0, te]`. -/
def TrjLargeStmt (T pad Cf cf a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    Tested (N := N) E a mt fun Z te => ∀ r : ℝ, (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ r → r ≤ 2 →
      (trjPairCount Z 0 te r : ℝ) ≤ C * (N : ℝ) ^ 2 * r ^ 2

/-- The far force: `∫_0^te ∑_i ‖∑_{j≠i, r_ij ≥ r_c} q K_ε(x_ij) - E_u(X_i)‖ du ≤ C N D`, with `r_c = N^{-31/50}`, `D = N^{-1/3}`. -/
def TrjFarStmt (T pad Cf cf a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    Tested (N := N) E a mt fun Z te =>
      ∫ u in (0 : ℝ)..te, ∑ i : Fin N,
        ‖∑ j ∈ (Finset.univ.erase i).filter (fun j => (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ ‖(Z u i).1 - (Z u j).1‖),
            charge N • E.K N ((Z u i).1 - (Z u j).1) - ChaosF.E E.f u (Z u i).1‖ ≤ C * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))

/-- The near force: `∫_0^te ∑_i ∑_{j≠i, r_ij < r_c} q ‖K_ε(x_ij)‖ du ≤ C N D`. -/
def TrjNearStmt (T pad Cf cf a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    Tested (N := N) E a mt fun Z te =>
      ∫ u in (0 : ℝ)..te, ∑ i : Fin N, ∑ j ∈ (Finset.univ.erase i).filter (fun j => ‖(Z u i).1 - (Z u j).1‖ < (N : ℝ) ^ (-(31 / 50 : ℝ))),
        charge N * ‖E.K N ((Z u i).1 - (Z u j).1)‖ ≤ C * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ))

end ChaosF.Proofs
