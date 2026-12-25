module

public import RepulsiveChaos.Final.Example.RegDefs

/-! # The setup for a general datum `g` (`I:thermal`, `main_thermal_example`)

Copy of Part D's `ExSetup` with `exampleDensity` replaced by a general density `g`.

* `TheSetup g f φ`: `f` is a classical solution of `eq:vp` (`ω = 1`) with `f 0 = g`, `φ` its characteristics.
  `ExSetup` obtained two Part A inputs from `IsShortDatum` (`short`): the regularity `MS f φ 2` (`ex_ms_two`, via
  `vp_regularity_chain`) and the mass `∫ f_t = 1` (`vp_mass_eq_one`).  These two are now fields `base` and `mass`.
  Reason: `IsShortDatum c M B` asks `‖∇ log g‖ ≤ B` and `‖∇² log g‖ ≤ B`, which fails for the thermal datum
  (`∇_v log g = -γ v + ∇_v ψ`, unbounded for `γ > 0`).
* `smooth`, `pos`, `decay`: the facts on `g` used by the ladder (`exampleDensity_derivs` and `exa_derivs` of `ExaDatum`).
  `decay` is `‖D^j g(z)‖ ≤ C e^{-c‖z‖}` for `j ≤ m`, every `m`.

The positivity of `f_t` is not a field: `f t z = g (φ 0 t z)` (see `TheFlow.lean`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- The setup of the general datum `g` (replaces `ExSetup f φ`). -/
structure TheSetup (g : Phase → ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) : Prop where
  sol : CoulombCutoff.IsClassicalVPSolution 1 f
  datum : f 0 = g
  char : CoulombCutoff.IsVlasovCharacteristic 1 f φ
  base : MS f φ 2
  mass : ∀ t, Integrable (f t) ∧ ∫ z, f t z = 1
  smooth : ContDiff ℝ ∞ g
  pos : ∀ z, 0 < g z
  decay : ∀ m : ℕ, ∃ C c : ℝ, 0 < c ∧ ∀ j ≤ m, ∀ z : Phase, ‖iteratedFDeriv ℝ j g z‖ ≤ C * expW c z

end ChaosF.Proofs
