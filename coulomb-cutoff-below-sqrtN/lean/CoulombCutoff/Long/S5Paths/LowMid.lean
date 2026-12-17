module

public import CoulombCutoff.Long.S5Paths.Pathtube
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# rev3 §5.2: low and mid speeds (node B.5.6)

Realises L1656-1670.  Contacts between groups at speeds below `L^δ η` involve at most `m_D`
partners (inverse stability, `L^δ η ≪ N^{-1/5}`), with impulse `≤ C_{m_D} η²/η_a`.  At speeds
`L^δ η ≲ W ≤ L^{-4.73}` the original characteristics must approach within `C η` with initial phase
distance `O(W)`; by `eq:pathtube` and binomial tails the impulse per particle is at most
`C_D ∑_W (η²/W)(N η² W⁴ + log N) ≲_D η(L^{-0.015} + L^{-δ} log N) = o(η)`, using `N η³ ≤ L^{14.175}`.

Lean form: `mid_speed_count` (the count of partners at dyadic speed `W` of reference paths
approaching within `C_c η` over `[0,T]` from the independent time-zero marks is
`≤ C_D (N η² W⁴ + log N)` outside probability `C_D N^{-D}`) and `low_mid_sum` (the arithmetic of the
sum over dyadic `W`, for `β ≤ 67/120`), `low_mid_sum_ext` (the same in the extended range
`67/120 < β ≤ 14/25`: threshold `L^{-4.77}`, gain `L^{-0.03}` from `N η³ ≤ L^{14.28}`, L1957-1959;
the exponents are `low_mid_exponent_std/ext` of B.5.12).  The low-speed clause is covered by
`initial_components_small` (B.5.3), clause 4 of `impulse_of_speed` (B.5.4) and the exponent
comparison `L^δ η ≤ N^{-1/5}` (`delta_eta`, B.5.12).
Differs from the paper: "`O(η)`-approach" is "within `C_c η`"; the dyadic speeds are
`W_k = L^δ η 2^k ≤ C_c L^{-eSlow}` in `MidSpeedCountStatement` (the factor `C_c ≥ 1` covers the
contacts at speed just below `L^{-eSlow}`, the lowest speed of `PathCountStatement`, whose initial
phase distance is up to `L_T L^{-eSlow}`, `L_T` the Lipschitz constant of the characteristics;
widened by the orchestrator, see DEVLOG) and `W_k = L^{-eSlow} 2^{-k} ≥ L^δ η` in the sums.

Main declarations: `MidSpeedCountStatement`, `mid_speed_count`, `low_mid_sum`, `low_mid_sum_ext`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Mid speeds** (rev3 L1662-1668; B.5.6); see the module docstring. -/
def MidSpeedCountStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ D Cc : ℝ, 0 < D → 1 ≤ Cc → ∃ CD : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε →
      initialLaw fin N {Z₀ | ∃ i : Fin N, ∃ k : ℕ,
          lScale N ^ deltaPath * etaScale β N * 2 ^ k ≤ Cc * lScale N ^ (-(rangeOf β).eSlow) ∧
          CD * ((N : ℝ) * etaScale β N ^ 2 * (lScale N ^ deltaPath * etaScale β N * 2 ^ k) ^ 4 +
              Real.log N) <
            (Set.ncard {j : Fin N | j ≠ i ∧
              lScale N ^ deltaPath * etaScale β N * 2 ^ k ≤ phaseDist (Z₀ i) (Z₀ j) ∧
              phaseDist (Z₀ i) (Z₀ j) ≤ 2 * (lScale N ^ deltaPath * etaScale β N * 2 ^ k) ∧
              ∃ s ∈ Set.Icc (0 : ℝ) T,
                ‖refPos φ 0 s (Z₀ i) - refPos φ 0 s (Z₀ j)‖ ≤ Cc * etaScale β N} : ℝ)} ≤
        ENNReal.ofReal (CD * (N : ℝ) ^ (-D))

/-- rev3 L1662-1668 (B.5.6). Route: `eq:pathtube`, binomial tails. -/
theorem mid_speed_count : MidSpeedCountStatement := by
  sorry

/-- The sum over dyadic speeds: for `β ≤ 67/120`,
`∑_W (η²/W)(N η² W⁴ + log N) ≤ C η (L^{-0.015} + L^{-δ} log N)` over `W_k = L^{-4.73} 2^{-k}`,
`W_k ≥ L^δ η`, using `N η³ ≤ L^{14.175}` (rev3 L1665-1668; B.5.6). -/
theorem low_mid_sum : ∃ C : ℝ, ∀ β ∈ Set.Icc (1 / 2 : ℝ) (67 / 120), ∀ N : ℕ, 2 ≤ N →
    ∑ k ∈ Finset.range ⌈Real.logb 2 (lScale N ^ (-(4.73 : ℝ)) /
        (lScale N ^ deltaPath * etaScale β N))⌉₊,
      (etaScale β N ^ 2 / (lScale N ^ (-(4.73 : ℝ)) / 2 ^ k)) *
        (N * etaScale β N ^ 2 * (lScale N ^ (-(4.73 : ℝ)) / 2 ^ k) ^ 4 + Real.log N) ≤
      C * etaScale β N * (lScale N ^ (-(0.015 : ℝ)) + lScale N ^ (-deltaPath) * Real.log N) := by
  sorry

/-- The sum over dyadic speeds in the extended range (rev3 L1957-1959: `4.73` replaced by `4.77`,
`N η³ ≤ L^{14.28}`): for `67/120 < β ≤ 14/25`,
`∑_W (η²/W)(N η² W⁴ + log N) ≤ C η (L^{-0.03} + L^{-δ} log N)` over `W_k = L^{-4.77} 2^{-k}`,
`W_k ≥ L^δ η` (B.5.6). -/
theorem low_mid_sum_ext : ∃ C : ℝ, ∀ β ∈ Set.Ioc (67 / 120 : ℝ) (14 / 25), ∀ N : ℕ, 2 ≤ N →
    ∑ k ∈ Finset.range ⌈Real.logb 2 (lScale N ^ (-(4.77 : ℝ)) /
        (lScale N ^ deltaPath * etaScale β N))⌉₊,
      (etaScale β N ^ 2 / (lScale N ^ (-(4.77 : ℝ)) / 2 ^ k)) *
        (N * etaScale β N ^ 2 * (lScale N ^ (-(4.77 : ℝ)) / 2 ^ k) ^ 4 + Real.log N) ≤
      C * etaScale β N * (lScale N ^ (-(0.03 : ℝ)) + lScale N ^ (-deltaPath) * Real.log N) := by
  sorry

end CoulombCutoff
