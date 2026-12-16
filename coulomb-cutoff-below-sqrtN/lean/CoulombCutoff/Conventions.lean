module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Conventions and scales

Standing conventions of the formalisation, with the paper's terminology.

* `ω ∈ {1, -1}`: sign of the interaction (repulsive/attractive); `coulombKernel ω x = ω x/|x|³`.
* `coulombKernel ω 0 = 0` (junk value): harmless, the field integrates `K` against densities.
* `Phase = Pos × Pos` carries the product (max) norm; the paper's `d(z,z')` is `phaseDist` (sum).
* `N ≥ 2` is a hypothesis of the theorems, not built into the definitions; sums over `j ≠ i`.
* `ε = N^{-51/100}` is `shortCutoff N` (rev4 §2); `cutoffScale β N = N^{-β}` is rev3's `ε`.
* `≲` with constants: statements are `∃ C` after the printed dependence of constants (S9).
* Total variation: Mathlib's `tvDist μ ν` is the full `L¹` mass `|μ - ν|(univ)`, which is the paper's
  "total variation" (the paper does not define `‖·‖_TV`); no factor `1/2` is involved.
* Time is `ℝ` (deviation D1), not `[0,∞)`.

The exponent scales of rev4 §2 (A.Set.8, A.Set.20) are plain definitions with the paper's exponents.
-/

@[expose] public section

namespace CoulombCutoff

/-- rev3's cutoff `ε = N^{-β}` (A.Set.8). -/
noncomputable def cutoffScale (β : ℝ) (N : ℕ) : ℝ := (N : ℝ) ^ (-β)

/-- rev4's cutoff `ε = N^{-51/100}` (A.Set.8). -/
noncomputable def shortCutoff (N : ℕ) : ℝ := (N : ℝ) ^ (-(51 / 100 : ℝ))

/-- rev4 §2: `p = N^{7/50}` (A.Set.20). -/
noncomputable def pScale (N : ℕ) : ℝ := (N : ℝ) ^ (7 / 50 : ℝ)
/-- rev4 §4: `τ = N^{-2/15}` (A.Set.20). -/
noncomputable def tauScale (N : ℕ) : ℝ := (N : ℝ) ^ (-(2 / 15 : ℝ))
/-- rev4 §4: `m = N^{-1/3}` (A.Set.20). -/
noncomputable def mScale (N : ℕ) : ℝ := (N : ℝ) ^ (-(1 / 3 : ℝ))
/-- rev4 §3: `M = N^{1/50}` (A.Set.20; Q15). -/
noncomputable def MScale (N : ℕ) : ℝ := (N : ℝ) ^ (1 / 50 : ℝ)
/-- rev4 §3-4: `D₀ = N^{1/200}` (A.Set.20). -/
noncomputable def D0Scale (N : ℕ) : ℝ := (N : ℝ) ^ (1 / 200 : ℝ)
/-- rev4 §4: `r₀ = (Nτ)^{-1/2} = N^{-13/30}` (A.Set.20). -/
noncomputable def r0Scale (N : ℕ) : ℝ := (N : ℝ) ^ (-(13 / 30 : ℝ))

end CoulombCutoff
