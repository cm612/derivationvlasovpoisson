module

public import CoulombCutoff.Long.S4Pair.ADiff
public import CoulombCutoff.Long.S3Shift.Transfer
public import CoulombCutoff.Long.S3Shift.Projection
public import CoulombCutoff.Long.S2Law.LogDerivative

/-!
# Proposition 5 of rev3 from the pieces of §§3-4 (assembly of node B.2.1)

The assembly of Proposition 5 (`prop:log`, `LogCorrectionStatement`, L668-681) from the statements
of §3 (the change of velocities, B.3.x) and §4 (the pair terms, B.4.1-B.4.15); rev3 L1073-1517,
in particular the averaging over colourings at the end of §4.6 (L1440-1446: "averaging proves
`eq:fixed`").

Route (informal), with the loose ends of G51 resolved without a change of statement:
* constants: the regimes `c₁ ∈ (0, c₁⁰]`, `cc ∈ (0, θ c₁]` of `velocityChange_exists` (B.3.7),
  `int_R_small` (B.4.14) and `P_locally_lipschitz` (B.4.15) are each of the form `∀ c₁ ≤ c₁⁰`,
  `∀ cc ≤ θ c₁`; take the minimum of the thresholds;
* `P := Pfull N tl` for the map `tl` of `IsShiftMap` (B.3.7) and the maximal row-good set `𝒢` of
  `goodSet_maximal` (B.4.10), both independent of `A`;
* `Q(t, Z)` is the derivative of `P` at `(t, Z)` in the direction `(1, particleField K_ε Z)` where
  it exists and has absolute value `≤ N^k`, and `0` otherwise. `P` is locally Lipschitz (B.4.15
  (1)), so along every trajectory `s ↦ P(s, Φ_s Z₀)` is Lipschitz on `[0, T]`, hence the integral
  of its a.e. derivative, and at every differentiability point that derivative is the
  directional derivative (local Lipschitz bound on `P` and `Φ_{s} Z₀ = Z + (s-t) F + o(s-t)`);
  B.4.15 (3) bounds it by `N^k` at those points in `(0, T)`;
* `R(t, Z)` is `Rlong` (`eq:R`) with `e_i = eVelPath` along the path `s ↦ tl(s, Φ_{s-t} Z)` (the
  flow of `K_ε` exists and is unique, I1) where that path is differentiable at `t` and
  `t ∈ (0, T)`, and `N^k` elsewhere; then `|Q| + R ≤ N^k` everywhere on `[0, T] × Config N`; along
  each trajectory the second case occurs only on a null set of times (Rademacher in one
  variable), so `∫_0^{t_*} R` is the integral of B.4.14; for bounded measurable `R` the Bochner
  integral of Proposition 5 is the `toReal` of the lower Lebesgue integral of B.4.14; at the
  points of the second case the fixed-time inequality `|𝓡 - Q| ≤ C A p + R` holds trivially
  for `k` large (`|𝓡| ≤ C_σ N^{1+σ} ε^{-2}`, B.2.10);
* measurability of `R`: the set of `(t, Z)` where the path is differentiable at `t` is Borel
  (`measurableSet_of_differentiableAt_with_param`), the membership sets of `𝒢` are measurable
  (B.4.10);
* the fixed-time clause: `eq:replace` (B.4.11), `eq:pairtotal` (B.4.5), the common-label terms
  (B.4.12), the conditional second moment (B.4.13) averaged over colourings, transferred through
  the change of variables (B.3.10); `|P| ≪ p` from `|P_0| ≪ p` (B.4.5, B.4.10) and `|T_1| ≼ 1`
  (B.4.11); `𝓡 + 𝔇_N T_1` by `taylor_identity` (B.4.11), whose regularity hypotheses on `g` are
  the first two clauses of `referenceDensity_bounds` (B.2.8, G51).

Main declarations: `log_correction_of_pieces`.
-/

@[expose] public section

namespace CoulombCutoff

/-- **Proposition 5 from the pieces of §§3-4** (rev3 L668-681, L1073-1517; B.2.1). Route in the
module docstring. -/
theorem log_correction_of_pieces : LogCorrectionStatement := by
  sorry

end CoulombCutoff
