module

public import CoulombCutoff.Short.S2Log.Defs
public import CoulombCutoff.Short.S1Intro.LogBound
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# The entropy bound (Theorem 1, step 7)

Realises step 7 of the proof of rev4 Theorem 1 and R4.2.9 (node A.S2.14): since
`|λ̇| ≲ N ε⁻²` deterministically, `Ent(F_N(t) | f_t^{⊗N}) = E λ(t) ≲ p` uniformly in `t ∈ [0,T]`.

Lean form: `EntropyBoundStatement` bounds the relative entropy `klDiv` of the law of `Z(t)`
against `f_t^{⊗N}` by `C p`, `p = N^{7/50}`, and `entropy_le_of_log_bound` deduces it from
`eq:log` (`LogBoundStatement`): on the good event `λ ≤ C p`, on the bad event of probability
`C_D N^{-D}` use `|λ| ≲ N ε⁻² T` (Q7).  The identity `Ent = E λ` is A.I6.10.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `Ent(F_N(t) | f_t^{⊗N}) ≤ C N^{7/50}` for `t ∈ [0,T]` (R4.2.9; A.S2.14). -/
def EntropyBoundStatement : Prop :=
  ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ, ∃ C : ℝ,
    ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
      IsClassicalVPSolution ω f → f 0 = fin →
      ∀ N : ℕ, 2 ≤ N → ∀ Φ : ℝ → Config N → Config N,
        IsParticleFlow (maxCutoffKernel ω (shortCutoff N)) Φ →
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          InformationTheory.klDiv ((initialLaw fin N).map (Φ t)) (productLaw f t N) ≤
            ENNReal.ofReal (C * pScale N)

/-- rev4 Theorem 1, step 7 (A.S2.14): `eq:log` implies the entropy bound. -/
theorem entropy_le_of_log_bound (h : LogBoundStatement) : EntropyBoundStatement := by
  sorry

end CoulombCutoff
