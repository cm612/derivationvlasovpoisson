module

public import VPFPChaos.Setting.Particles
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# The limiting equation and the one-particle law

Decisions C6 and C7 of `harness/DECISIONS.md`, plan D6 and D7.

* `IsInitialDensity`: the class of initial data of the theorem (bounded probability density on
  `Ω` with moment `∫ e^{α|v|²} f_in ≤ M_α`, eq:initial, L113-115 of the paper).
* `IsProbSolution`: a probability solution of eq:pde on `[0,T]` with a bounded Borel field `E`
  (C6). The weak equation is tested with `IsPhaseTest` functions and written with `E`.
* `canonicalField`: the field `E_t(x) = ∫ K(x - y) ρ_t(dy)` of a family of measures (C7).
* `IsOneParticleSol`, `onePath`, `onePathLaw`: the one-particle path `Z = (X, V)` with
  `X' = V`, `V' = E_t(X) + √(2σ) Ẇ`, and its law `P` (C7, paper L99-101).

Uniqueness is stated on `[0,T]` only (C6): `f t = f' t` for `t ∈ [0,T]`, never `∃!` for functions
on `ℝ`.

Default values (C10). `canonicalField` is a Bochner integral and is `0` where the integral does
not converge absolutely; part (a) of the main statement asserts absolute convergence for all
`x` and `t ∈ [0,T]`, so the default does not occur. `onePath` uses `Classical.choose` and the
constant path `z0` when no solution exists; part (a) asserts existence and uniqueness for all
starting points and noise paths. `IsPhaseTest` functions are smooth, so `pdeOp` uses the true
derivatives. The `gradient` and `Laplacian` are `0` at points where a function is not
differentiable, which does not occur for smooth test functions.
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory
open scoped NNReal ENNReal

/-- The class of initial data (decision C6/D9, paper L113-115): a bounded probability density
`f` on `Ω = domain` (zero outside `Ω`) with `∫ e^{α|v|²} f ≤ M_α`. Here `α`, `M_α`, `Λ` are the
data parameters, and `Λ` bounds `‖f_in‖_∞`. The density is with respect to Lebesgue measure on
`Phase = ℝ³ × ℝ³`. -/
def IsInitialDensity (G : Geometry) (α Mα Λ : ℝ) (f : Phase → ℝ) : Prop :=
  Measurable f ∧ (∀ z, 0 ≤ f z) ∧ (∀ z, f z ≤ Λ) ∧ (∀ z ∉ G.domain, f z = 0) ∧
    ∫⁻ z, ENNReal.ofReal (f z) ∂volume = 1 ∧
    ∫⁻ z, ENNReal.ofReal (Real.exp (α * ‖z.2‖ ^ 2) * f z) ∂volume ≤ ENNReal.ofReal Mα

/-- The probability measure with density `f` on `Phase`. -/
noncomputable def initialMeasure (f : Phase → ℝ) : Measure Phase :=
  volume.withDensity (fun z => ENNReal.ofReal (f z))

/-- The position marginal `ρ(dx) = ∫ μ(dx, dv)` of a measure on phase space. -/
noncomputable def marginalX (μ : Measure Phase) : Measure Pos :=
  μ.map Prod.fst

/-- The test functions of the weak formulation of eq:pde (C6): `C_c^∞(Ω)` on the whole space,
and smooth functions that are `ℤ³`-periodic in `x` with compact support in `v` on the torus
(decision C1). -/
def IsPhaseTest (G : Geometry) (φ : Phase → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ IsPeriodicPhase G φ ∧
    (∃ R : ℝ, ∀ z : Phase, R < ‖z.2‖ → φ z = 0) ∧
    (G = .whole → ∃ R : ℝ, ∀ z : Phase, R < ‖z.1‖ → φ z = 0)

/-- The bounded continuous test functions for narrow convergence on phase space (periodic in
`x` on the torus). -/
def IsPhaseBCF (G : Geometry) (φ : Phase → ℝ) : Prop :=
  Continuous φ ∧ (∃ C : ℝ, ∀ z : Phase, |φ z| ≤ C) ∧ IsPeriodicPhase G φ

/-- The operator of eq:pde applied to `φ` at `z = (x, v)`, with the field `E` in place of
`E_t`: `v·∇_x φ + E·∇_v φ + σ Δ_v φ` (paper L91-96). -/
noncomputable def pdeOp (I : Interaction) (E : Pos → Pos) (φ : Phase → ℝ) (z : Phase) : ℝ :=
  inner ℝ z.2 (gradient (fun x => φ (x, z.2)) z.1)
    + inner ℝ (E z.1) (gradient (fun v => φ (z.1, v)) z.2)
    + I.σ * Laplacian.laplacian (fun v => φ (z.1, v)) z.2

/-- A probability solution of eq:pde on `[0,T]` (decision C6, plan D7), with initial density
`fIn`, a family `f t` of probability measures on `Phase`, and a field `E`:
* `f t` is a probability measure, carried by the domain `Ω` (on the torus this is the measure
  of the cell representation, decision C1), and `f 0 = f_in`;
* `t ↦ ∫ φ df_t` is continuous on `[0,T]` for bounded continuous test functions `φ`;
* `E` is a bounded Borel field on `[0,T] × ℝ³` (C6: "bounded field");
* for a.e. `t` and `ρ_t`-a.e. `x`, the integral `∫ K(x - y) ρ_t(dy)` converges absolutely and
  equals `E_t(x)`;
* the weak equation holds for every test function on `[0,T]`:
  `∫ φ df_t = ∫ φ df_in + ∫_0^t ∫ (v·∇_xφ + E_s·∇_vφ + σΔ_vφ) df_s ds`. -/
structure IsProbSolution (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ)
    (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos) : Prop where
  /-- Each `f t` is a probability measure. -/
  isProbabilityMeasure : ∀ t ∈ Set.Icc (0 : ℝ) T, IsProbabilityMeasure (f t)
  /-- Each `f t` is carried by the domain `Ω`. -/
  carried : ∀ t ∈ Set.Icc (0 : ℝ) T, f t I.geom.domainᶜ = 0
  /-- The initial trace is the initial density. -/
  initial : f 0 = initialMeasure fIn
  /-- Narrow continuity on `[0,T]`. -/
  narrowContinuous : ∀ φ : Phase → ℝ, IsPhaseBCF I.geom φ →
    ContinuousOn (fun t => ∫ z, φ z ∂(f t)) (Set.Icc (0 : ℝ) T)
  /-- The field is bounded on `[0,T] × ℝ³`. -/
  fieldBounded : ∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ M
  /-- The field is Borel. -/
  fieldBorel : Measurable (fun p : ℝ × Pos => E p.1 p.2)
  /-- `E` is the Coulomb field of `ρ_t`, for a.e. `t` and `ρ_t`-a.e. `x`, where the integral
  converges absolutely. -/
  fieldIdentified : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
    ∀ᵐ x ∂(marginalX (f t)),
      Integrable (fun y => I.K (x - y)) (marginalX (f t)) ∧
        E t x = ∫ y, I.K (x - y) ∂(marginalX (f t))
  /-- The weak equation, for test functions `φ` of `IsPhaseTest`. -/
  weakForm : ∀ φ : Phase → ℝ, IsPhaseTest I.geom φ → ∀ t ∈ Set.Icc (0 : ℝ) T,
    IntervalIntegrable (fun s => ∫ z, pdeOp I (E s) φ z ∂(f s)) volume 0 t ∧
      ∫ z, φ z ∂(f t) = ∫ z, φ z ∂(initialMeasure fIn)
        + ∫ s in (0 : ℝ)..t, ∫ z, pdeOp I (E s) φ z ∂(f s)

/-- The canonical field of a family of measures: `E_t(x) = ∫ K(x - y) ρ_t(dy)`, with
`ρ_t` the position marginal of `f t` (C7, paper L93-94). -/
noncomputable def canonicalField (I : Interaction) (f : ℝ → Measure Phase) : ℝ → Pos → Pos :=
  fun t x => ∫ y, I.K (x - y) ∂(marginalX (f t))

/-- A pathwise solution of the one-particle equation `X' = V`, `V' = E_t(X) + √(2σ) Ẇ`, on
`[0,T]`, with field `E`, start `z0` and noise path `w` (decision C7). -/
structure IsOneParticleSol (I : Interaction) (E : ℝ → Pos → Pos) (T : ℝ≥0) (z0 : Phase)
    (w : C(ℝ≥0, Pos)) (γ : ℝ → Phase) : Prop where
  /-- The path is continuous on `[0,T]`. -/
  continuousOn : ContinuousOn γ (Set.Icc (0 : ℝ) T)
  /-- The initial condition. -/
  start : γ 0 = z0
  /-- The field along the path is integrable, so the time integral is genuine. -/
  intervalIntegrable_field : IntervalIntegrable (fun s => E s (γ s).1) volume 0 T
  /-- `X(t) = X(0) + ∫_0^t V(s) ds`. -/
  position : ∀ t ∈ Set.Icc (0 : ℝ) T, (γ t).1 = z0.1 + ∫ s in (0 : ℝ)..t, (γ s).2
  /-- `V(t) = V(0) + ∫_0^t E_s(X(s)) ds + √(2σ) w(t)`. -/
  velocity : ∀ t ∈ Set.Icc (0 : ℝ) T,
    (γ t).2 = z0.2 + (∫ s in (0 : ℝ)..t, E s (γ s).1) + Real.sqrt (2 * I.σ) • noiseAt w t

open Classical in
/-- The one-particle path (C7): a chosen solution on `[0,T]`. The choice is canonical because
solutions are unique on `[0,T]` (part (a) of the main statement). Default: the constant path
`z0`, which is never used under the hypotheses of part (a). -/
noncomputable def onePath (I : Interaction) (T : ℝ≥0) (E : ℝ → Pos → Pos) (z0 : Phase)
    (w : C(ℝ≥0, Pos)) : C(Set.Icc (0 : ℝ) (T : ℝ), Phase) :=
  if h : ∃ γ : ℝ → Phase, IsOneParticleSol I E T z0 w γ then
    ⟨fun t => Classical.choose h t, (Classical.choose_spec h).continuousOn.domRestrict⟩
  else ContinuousMap.const _ z0

/-- The one-particle law `P` on `C([0,T], Ω)` with initial density `fIn`, field `E` and noise
law `W` (decision C3: the same Wiener measure as for the particles, paper L99-101). -/
noncomputable def onePathLaw (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) (E : ℝ → Pos → Pos)
    (W : Measure C(ℝ≥0, Pos)) : Measure C(Set.Icc (0 : ℝ) (T : ℝ), Phase) :=
  ((initialMeasure fIn).prod W).map (fun p => onePath I T E p.1 p.2)

end VPFPChaos
