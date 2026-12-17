module

public import CoulombCutoff.Long.S1Intro.Fluct
public import CoulombCutoff.Long.S7Fluct.Adjoint

/-!
# Regularity of the fluctuation fields (rev3 Theorem 4, `𝒵_N ∈ C([0,T], H^{-r})`)

Realises the regularity implicit in rev3 Theorem 4 (`theo:fluct`, L304-320: "`𝒵_N` converges in
law in `C([0,T], H^{-r}(ℝ⁶))`", "`E sup_{0 ≤ t ≤ T} ‖𝒵_N(t) - 𝒴_N(t)‖²`"); node B.1.5, regularity
clause (G4, G5). Statement: `FluctRegularityStatement` (`Long/S1Intro/Fluct.lean`).

Route (informal):
* `fluctFourier f t Z` is continuous in `ξ` and bounded by `2 √N` (`|e^{-i⟨ξ,z⟩}| = 1`,
  `∫ f_t = 1`); `(1 + |ξ|²)^{-r}` is integrable on `ℝ⁶` for `r > 3`, so it is in `L²` of the
  weight;
* `linFluctFourier f b t Z₀` is bounded by `2 √N C` by the `j = 0` bound of `adjoint_bounds` and
  `adjoint_unique` (every `IsAdjointFamily` agrees with the solution of `adjoint_bounds` at
  `s = 0 ∈ (-1, T+1)`), and measurable in `ξ` (continuity of `ξ ↦ b_0^{t, cos⟨ξ,·⟩}(z)` by the
  Duhamel formula along characteristics and dominated convergence);
* `t ↦ 𝒵_N(t)` is continuous: dominated convergence on the Fourier side (the particle paths are
  continuous, `t ↦ ∫ e^{-i⟨ξ, z⟩} f_t dz = ∫ e^{-i⟨ξ, φ_{t,0} z⟩} f_in dz` is continuous by
  Liouville), with the integrable bound `4N (1 + |ξ|²)^{-r}`;
* `Z₀ ↦ 𝒵_N(·)` is continuous into `C([0,T], H^{-r})` (uniform continuity of the flow on
  `[0, T] × K` for compact `K`), hence Borel measurable;
* the supremum is a supremum over rational times of measurable functions (continuity of both
  fields in `t`; `linFluctPath_eq_unshearPath` for `𝒴_N`).

Main declarations: `fluct_regularity`.
-/

@[expose] public section

namespace CoulombCutoff

/-- **Regularity of the fluctuation fields** (rev3 L304-320; B.1.5, G4, G5): no junk values,
continuity of `t ↦ 𝒵_N(t)`, measurability of the path map and of the supremum in the rate. -/
theorem fluct_regularity : FluctRegularityStatement := by
  sorry

end CoulombCutoff
