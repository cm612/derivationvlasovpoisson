module

public import CoulombCutoff.MainTheoremLong
public import CoulombCutoff.Long.S2Law.Conventions

/-!
# Theorem 1: the return from the reference density `g` to `f` near vacuum (rev3 §2.3, step 6)

Realises the paragraph "It remains to return to `f_t`, in particular near its zeros" of the proof of
Theorem 1 (rev3 L737-751; node B.1.8, Q9): write `z_i = Z_i(0)`, `y_i(t) = φ_{0,t}(Z_i(t))`. With the
same probability `max_i sup_t |y_i(t) - z_i| ≲_D η` and `min_i a_in(z_i) ≥ N^{-D-2}`
(`a_in = f_in/W`, `∫_{a_in < b} f_in ≤ b`); with `s(D+2) < (1-β)/2`, Lipschitz continuity of `a_in^s` gives
`a_in(y_i(t)) ≳_s a_in(z_i)`, hence
`-C ≤ ∑_i log (g_0/f_in)(y_i(t)) ≤ ∑_i log(1 + C_D/(N a_in(z_i)))`; the exponential of the right-hand
side has expectation `≤ (1 + C_D/N)^N` by independence, so the additional logarithm costs
`O_D(log N)` with the required probability: this proves the likelihood estimate in the presence of
vacuum.

Lean form (`return_from_g_to_f`): given the conclusion of the comparison with `g`
(`eq:max` and `|log(F_N/G_t)| ≤ C_s p` with probability `≥ 1 - C_s N^{-D}`, the first part of
`long_deduction`, B.2.12), the event of Theorem 1 (`eq:max`, positivity of `F_N(t, Z(t))` and
`f_t^{⊗N}(Z(t))`, and `|log(F_N/f_t^{⊗N})| ≤ C N^{α_β + ν}`) has probability `≥ 1 - C N^{-D}`. Here
`g = referenceDensity ϕ Cg W fin φ N`, `p = pLong β κ N`, with `κ < ν` (so `p ≤ N^{α_β + ν}`, L610).

Reading: the hypothesis is the printed "same probability" event for `g` (the `initialLaw`-measure
of its complement is `≤ C_s N^{-D}`), for a given `N`; the conclusion constant `C` depends on `C_s`,
`D, ν` and the data, chosen before the solution, `N`, `K_ε`, `Φ`; the positivity clause is the
D15 reading of "`|log| = +∞` when the denominator vanishes" (Q3).

Main declarations: `return_from_g_to_f`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Return from `g` to `f`** (rev3 L737-751, Theorem 1 step 6; B.1.8, Q3, Q9). -/
theorem return_from_g_to_f :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ D ν : ℝ, 0 < D → 0 < ν → κ < ν → ∀ Cs : ℝ, ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      initialLaw fin N {Z₀ | ¬ ((∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
            phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ Cs * etaScale β N) ∧
          ∀ t ∈ Set.Icc (0 : ℝ) T,
            |logRatio Φ (referenceDensity ϕ Cg W fin φ N) fin t Z₀| ≤ Cs * pLong β κ N)} ≤
        ENNReal.ofReal (Cs * (N : ℝ) ^ (-D)) →
      initialLaw fin N {Z₀ | ¬ ((∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
            phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ C * etaScale β N) ∧
          ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < jointDensity Φ fin t (Φ t Z₀) ∧
            0 < ∏ i, f t (Φ t Z₀ i) ∧
            |logRatio Φ f fin t Z₀| ≤ C * (N : ℝ) ^ (alphaBeta β + ν))} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-D)) := by
  sorry

end CoulombCutoff
