# LONG-CHORD: proof of `long_chord_lower` (paper: Lemma V:lower), split by the chief, 2026-12-24

Statement: `Long/Observations.lean`, G5. **Import order**: the ingredients are in `Long/ChordLength.lean`, which imports
`Long/Observations.lean`. So the theorem `long_chord_lower` (docstring and statement textually unchanged, same name and namespace)
moves to a new file `Long/ChordLower.lean`, imported by `Long/Groups.lean`. Nothing in `Observations.lean` uses it.
No regularity hypothesis is missing: `FullStress.Valid` has `f = 0` and distinct positions, the force is continuous (`sigma < 1`), so
`scaledV` is C¹ and `x` is C² on `[0,Hs]` (the derivatives of `scaledR` needed are in `Long/RadialProof.lean`).

**Notation.** `t ∈ e`, `h = tentHeight t > 0` (`tent_height_facts`), `η = tentEta`, `a₀ = ell h² ≤ η`, `n₀ = η/a₀ ≥ 1`, `τ(y) = t + h y`, `y ∈ [-1,1]`,
`r_l(y) = scaledR i l` and `X_l(y) = x_i - x_l` at `τ(y)`, `M(y) = prefixFullM (τ(y)) i`, `ρ = observationRadius p c`, `δ₀ = 1/L`.
Do not use `radial_groundstate_transform` nor `convex_shell_time`: L4 replaces them without change of variable.

* **L1 (base and mass, 100).** `[t-h, t+h] ⊆ [0,Hs]` (cleanLong: the extended cell has margins `3U`, `h < 2U`). For measurable `S`:
  `ν_t S = ∑_{l≠i} ∫⁻_{[-1,1]} 1_S(τ(y),l) n₀⁻¹ (1-|y|) (1+r_l)^{-3} dy` (`τ = t + h y`, `dτ = h dy`, tent `= h(1-|y|)`). `ν_t univ ≤ 1` (`observations_univ_eq`,
  `tent_height_facts`). Put `m_l = ν_t(univ × {l})`, `∑ m_l ≤ 1`.
* **L2 (small potential, 60).** `∫_{[-1,1]} (1-|y|) a₀ M(y) dy = ell ∫ tent · prefixFullM ≤ δ₀` (`negativeTentBudget`). `M` is continuous on `[-1,1]`, `≥ 0`.
* **L3 (acceleration, 80).** `X_l` is C² on `[-1,1]`, `X_l'' = h² (scaledAccel_i - scaledAccel_l)`, and `‖X_l''(y)‖ ≤ C a₀ M(y)` when `r_l(y) ≤ 1/4` (`full_relative_force`, `R = 1/4`).
  For `affine_green_error` (global C²) use the extension: clamp the acceleration (`projIcc`), integrate twice; it agrees with `X_l` on `[-1,1]`.
* **L4 (weighted traversal, 120, pure analysis).** Let `u, w : ℝ → ℝ` be continuous on `Icc b d`, `1 ≤ g ≤ 2`, on `Ioo b d`: `HasDerivAt u (w/g²)`, `HasDerivAt w w'`, `w' ≥ 0`.
  Let `S ⊆ Ioo b d` be measurable, `R/2 < u ≤ R` and `κ ≤ w'` on `S`, `κ, V, R > 0`. Then `volume S ≤ ofReal (8R/V + 2V/κ)`.
  Proof: `w` is monotone. `{w > V}` is an interval at the right end; there `u' ≥ V/4`, so `u` runs through `(R/2,R]` in time `≤ 2R/V`; the same for `{w < -V}` on the left.
  `{|w| ≤ V}` is an interval, `∫ w' ≤ 2V` on it (monotone function: `MonotoneOn.intervalIntegral_deriv_le` or the FTC on compact subintervals), so `S` takes `≤ 2V/κ` of it.
* **L5 (labels that stay close, 130).** `G = {l ≠ i : r_l ≤ 1/4 on [-1,1]}`. `#G ≤ 2 n₀` (`m_l ≥ n₀⁻¹ (4/5)³`, `∑ m_l ≤ 1`). Let `C` be the constant of `radial_repulsion_lower`,
  `f = C a₀ M`, `∫ (1-|y|) f ≤ C δ₀ ≤ 1/2`, `g` from `green_neumann`. For `l ∈ G`: `u = r_l/g`, `w = g r_l' - g' r_l`. Then `u' = w/g²`,
  `w' = g r_l'' - g'' r_l = g (r_l'' + f r_l) ≥ c₁ a₀ N_l r_l^{1-σ} ≥ c₁ a₀ N_l u^{1-σ} ≥ 0` with `N_l = nearRanks`. On `S_R = {R/2 < u ≤ R, N_l ≥ α n₀}`: `w' ≥ κ = (c₁/2) α η R^{1-σ}` (as `a₀ n₀ = η`).
  L4 with `V = √(αη) R^{1-σ/2}`: `|S_R| ≤ C₂ R^{σ/2}/√(αη)`.
* **L6 (dyadic sum, 60).** `0 < u ≤ r_l ≤ ρ` is covered by `R = 2^{-j} ρ`, `j ≥ 0`; `∑_j (2^{-j}ρ)^{σ/2} = C_σ ρ^{σ/2}`. So for `l ∈ G`: `|{r_l ≤ ρ, N_l ≥ α n₀}| ≤ C₃ ρ^{σ/2}/√(αη)`.
  Sum over `G` with the factor `n₀⁻¹` and `#G ≤ 2n₀`: contribution `≤ 2C₃ ρ^{σ/2}/√(αη) = 2 C₃ c^{σ/2}/√α`, since `ρ = c η^{1/σ}`.
* **L7 (small ranks, 40).** At each `y`: `#{l ≠ i : N_l < α n₀} ≤ α n₀` (take the `l` of the set with the largest `r_l`: its rank is at least the number of elements). Contribution `≤ ∫ (1-|y|) α dy = α`.
* **L8 (labels that leave, 180, two lemmas).** `l ≠ i`, `l ∉ G`. The open set `{y ∈ (-1,1) : r_l < 1/4}` is a countable disjoint union of open intervals `(b,d)` (`Set.ordConnectedComponent`, or the excursion lemmas of `Infra/Coarea`);
  since `r_l > 1/4` somewhere, one end, say `z`, has `r_l(z) = 1/4`.
  (a) On `(b,d)`: `affine_green_error` and L2, L3 give `‖X_l - A‖ ≤ δ := Cδ₀`, `A` affine with `A(z) = X_l(z)`. With the unit vector `E = X_l(z)/‖X_l(z)‖`, `q(y) = ⟨A(y),E⟩` is affine, `q(z) = 1/4`, and `|q| ≤ ρ+δ ≤ 1/8` where `r_l ≤ ρ`.
  If there is such a point, the slope is `≥ 1/(8(d-b))` in absolute value, so `{|q| ≤ ρ+δ}` has length `≤ 16(ρ+δ)(d-b)`.
  (b) On an interval the mean of `1-|y|` is at least half of its supremum, and `(1+r_l)^{-3} ≥ 1/2` for `r_l ≤ 1/4`. So the weighted mass of `{r_l ≤ ρ}` in `(b,d)` is `≤ 64(ρ+δ)` times the mass `m_l` has there. Sum over the intervals and over `l`: `≤ 64(ρ+δ)`.
* **L9 (assembly, 100).** `ν_t{r ≤ ρ} ≤ 64(ρ + Cδ₀) + α + 2C₃ c^{σ/2}/√α`. Choose `α = κ₀/4` (`κ₀ = obsKappa`), then `c` with the last term `≤ κ₀/4`, then `N₀` with `ρ + Cδ₀ ≤ min(1/8, κ₀/512)` and `Cδ₀ ≤ 1/2` (`η, δ₀ → 0`).
  `c` depends on `σ` only and `N₀` on `σ` and `c`: both before the data, as in the statement.
