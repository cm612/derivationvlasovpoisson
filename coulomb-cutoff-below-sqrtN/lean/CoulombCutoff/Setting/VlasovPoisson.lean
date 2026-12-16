module

public import CoulombCutoff.Setting.Kernel
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The Vlasov--Poisson system

Realises `eq:vp` (R4.1.4), nodes A.Set.9, A.Set.10, A.Set.19. Differs from the paper (deviation
D1): solutions are assumed on all of `ℝ` (the paper extends from `t ≥ 0` by time reversal).
`IsVlasovCharacteristic` is a predicate, not a `choose`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Spatial density `ρ(t, x) = ∫ f(t, x, v) dv` (A.Set.9). -/
noncomputable def spatialDensity (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : ℝ := ∫ v, f t (x, v)

/-- Self-consistent field `E(t, x) = ∫ K(x - y) ρ(t, y) dy` (A.Set.9). -/
noncomputable def selfField (ω : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : Pos :=
  ∫ y, spatialDensity f t y • coulombKernel ω (x - y)

/-- Classical solutions of `∂ₜ f + v·∇ₓ f + E·∇ᵥ f = 0` (rev4 `eq:vp`, R4.1.4; A.Set.10):
`C¹` in `(t, z)`, nonnegative, integrable, with locally bounded density, for all `t ∈ ℝ`. -/
structure IsClassicalVPSolution (ω : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  /-- Joint `C¹` regularity. -/
  contDiff : ContDiff ℝ 1 (fun p : ℝ × Phase => f p.1 p.2)
  /-- Nonnegativity. -/
  nonneg : ∀ t z, 0 ≤ f t z
  /-- Integrability in phase space. -/
  integrable : ∀ t, Integrable (f t)
  /-- The density is bounded on compact time intervals. -/
  density_bounded : ∀ T : ℝ, ∃ C : ℝ, ∀ t ∈ Set.Icc (-T) T, ∀ x, |spatialDensity f t x| ≤ C
  /-- The equation, pointwise. -/
  equation : ∀ t x v, fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, (x, v))
    (1, (v, selfField ω f t x)) = 0

/-- `φ s t z` is the position in phase space at time `s` of the characteristic of the field
`(v, E(t, x))` passing through `z` at time `t` (the paper's `φ_{s,t}`, R4.1.x; A.Set.19). -/
structure IsVlasovCharacteristic (ω : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) :
    Prop where
  /-- `φ_{t,t} = id`. -/
  self : ∀ t z, φ t t z = z
  /-- The characteristic ODE `ẋ = v`, `v̇ = E(s, x)`. -/
  deriv : ∀ t z s, HasDerivAt (fun r => φ r t z)
    ((φ s t z).2, selfField ω f s (φ s t z).1) s

end CoulombCutoff
