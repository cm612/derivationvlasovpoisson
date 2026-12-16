module

public import CoulombCutoff.Short.S4Average.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Numerology of §4

Realises the exponent checks of rev4 §4 (node A.S4.24; Q15, all margins tight), with
`ε = N^{-0.51}`, `p = N^{0.14}`, `τ = N^{-2/15}`, `m = N^{-1/3}`, `r₀ = N^{-13/30}`,
`M = N^{0.02}`, `D₀ = N^{0.005}`, `b = N^{-0.36}`:
* `p τ → ∞` (`N^{1/150}`), `p/(N τ ε) → 0`, `m (pM)² → 0` (`N^{-0.0133}`), `N τ r₀² = N m³ = 1`;
* `τ⁻¹ + τ p M/r₀ + p/m ≤ 3 N^{0.474}` (the largest is `p/m = N^{0.4733}`), the five terms of the long
  sum `D₀(1/(Nε) + b/(N r₀²)) + τ b + √(pτ/N) + p/(N b)` are each `≤ N^{-0.485}`, and for every
  `κ` `(log N)^κ N^{0.474} N^{-0.485} → 0`;
* `D₀ τ³ M/ε = N^{0.135}`, `D₀² τ M² = N^{-1/12}`, and `D₀ τ M²`, `D₀² τ M²` tend to `0`;
* the Laplace-trick exponents: `N^{0.002} D₀² τ M² ≤ 1`, `(N^{0.002})² N^{0.135} = N^{0.139}`,
  `N^{0.002} p N^{-0.001} = N^{0.141}`.
Lean form: one conjunction of explicit statements about `rpow`, for `N ≥ 1`, plus the limits.
Differs from the paper: the last conjunct (REVIEW_FINDINGS F26') adds the `(log N)^κ` versions
of `p/(N m ε)`, `m (pM)²`, `m τ p M`, `p/(N τ ε)` (all `→ 0`; `p/(N m ε) = N^{-1/60}`); the logarithmic slack is carried by the `(log N)^κ` factors of the
statements (the `≲` of §3), so the exponent inequalities above are the ones to check.

Main declaration: `averaging_exponent_inequalities`.
-/

@[expose] public section

namespace CoulombCutoff

open Filter

/-- **Exponent inequalities of §4** (A.S4.24; Q15). -/
theorem averaging_exponent_inequalities :
    Tendsto (fun N : ℕ => pScale N * tauScale N) atTop atTop ∧
    Tendsto (fun N : ℕ => pScale N / ((N : ℝ) * tauScale N * shortCutoff N)) atTop (nhds 0) ∧
    Tendsto (fun N : ℕ => mScale N * (pScale N * Mscale N) ^ 2) atTop (nhds 0) ∧
    (∀ N : ℕ, 1 ≤ N → (N : ℝ) * tauScale N * r0Scale N ^ 2 = 1 ∧ (N : ℝ) * mScale N ^ 3 = 1) ∧
    (∀ N : ℕ, 1 ≤ N → (tauScale N)⁻¹ + tauScale N * pScale N * Mscale N / r0Scale N +
        pScale N / mScale N ≤ 3 * (N : ℝ) ^ (474 / 1000 : ℝ)) ∧
    (∀ N : ℕ, 1 ≤ N →
      D0Scale N * (((N : ℝ) * shortCutoff N)⁻¹ + (N : ℝ) ^ (-(36 / 100 : ℝ)) /
          ((N : ℝ) * r0Scale N ^ 2)) + tauScale N * (N : ℝ) ^ (-(36 / 100 : ℝ)) +
        Real.sqrt (pScale N * tauScale N / N) + pScale N / ((N : ℝ) * (N : ℝ) ^ (-(36 / 100 : ℝ)))
        ≤ 5 * (N : ℝ) ^ (-(485 / 1000 : ℝ))) ∧
    (∀ κ : ℝ, Tendsto (fun N : ℕ => Real.log N ^ κ * (N : ℝ) ^ (474 / 1000 : ℝ) *
        (N : ℝ) ^ (-(485 / 1000 : ℝ))) atTop (nhds 0)) ∧
    (∀ N : ℕ, 1 ≤ N → D0Scale N * tauScale N ^ 3 * Mscale N / shortCutoff N =
        (N : ℝ) ^ (135 / 1000 : ℝ) ∧
      D0Scale N ^ 2 * tauScale N * Mscale N ^ 2 = (N : ℝ) ^ (-(1 / 12 : ℝ))) ∧
    (∀ κ : ℝ, Tendsto (fun N : ℕ => Real.log N ^ κ * (D0Scale N * tauScale N * Mscale N ^ 2))
        atTop (nhds 0) ∧
      Tendsto (fun N : ℕ => Real.log N ^ κ * (D0Scale N ^ 2 * tauScale N * Mscale N ^ 2))
        atTop (nhds 0)) ∧
    (∀ N : ℕ, 1 ≤ N → (N : ℝ) ^ (2 / 1000 : ℝ) * (D0Scale N ^ 2 * tauScale N * Mscale N ^ 2) ≤ 1 ∧
      ((N : ℝ) ^ (2 / 1000 : ℝ)) ^ 2 * (N : ℝ) ^ (135 / 1000 : ℝ) = (N : ℝ) ^ (139 / 1000 : ℝ) ∧
      (N : ℝ) ^ (2 / 1000 : ℝ) * ((N : ℝ) ^ (-(1 / 1000 : ℝ)) * pScale N) =
        (N : ℝ) ^ (141 / 1000 : ℝ)) ∧
    -- REVIEW_FINDINGS F26': the `(log N)^κ` versions
    (∀ κ : ℝ, Tendsto (fun N : ℕ => Real.log N ^ κ *
        (pScale N / ((N : ℝ) * mScale N * shortCutoff N))) atTop (nhds 0) ∧
      Tendsto (fun N : ℕ => Real.log N ^ κ * (mScale N * (pScale N * Mscale N) ^ 2))
        atTop (nhds 0) ∧
      Tendsto (fun N : ℕ => Real.log N ^ κ * (mScale N * tauScale N * pScale N * Mscale N))
        atTop (nhds 0) ∧
      Tendsto (fun N : ℕ => Real.log N ^ κ *
        (pScale N / ((N : ℝ) * tauScale N * shortCutoff N))) atTop (nhds 0)) := by
  sorry

end CoulombCutoff
