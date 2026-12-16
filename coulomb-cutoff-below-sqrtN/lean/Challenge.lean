module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

/-!
# Mean-field derivation of the three-dimensional Vlasov--Poisson system with cutoff below `N^{-1/2}`

Theorem 1 of the short paper (`Coulomb-cutoff-rev4.tex`, `theo:main`; the long version is
`Coulomb-cutoff-rev3.tex`).  `N` particles `Z_i = (X_i, V_i) ∈ ℝ³ × ℝ³` with independent initial
points of density `f_in` evolve by
`Ẋ_i = V_i`, `V̇_i = (1/N) ∑_{j≠i} K_ε(X_i - X_j)`, `K_ε(x) = ω x / max(|x|, ε)³`,
`ε = N^{-51/100}`, `ω ∈ {1, -1}` (repulsive/attractive Coulomb).  `f` solves Vlasov--Poisson
`∂ₜ f + v·∇ₓ f + E·∇ᵥ f = 0`, `E = K * ρ`, `ρ = ∫ f dv`, with `f(0) = f_in`.  For `f_in` a positive
`C²` probability density with `∫ e^{c|v|} f_in ≤ M` and `|∇ log f_in|, |∇² log f_in| ≤ B`,
any `T > 0`, there is `C` (depending on `ω, T, c, M, B`) and for every `D > 0` a `C_D` such that
for all `N ≥ 2`:

* (a) the law of `Z(t)` has density `F_N(t, Z) = ∏ f_in((Φ_{-t} Z)_i)` (constant along the flow);
* (b) `P(sup_{0≤t≤T} |λ(t)| > C N^{7/50}) ≤ C_D N^{-D}`, where
  `λ(t) = log (F_N(t, Z(t)) / f_t^{⊗N}(Z(t)))`;
* (c) for `1 ≤ k ≤ N`, `sup_{0≤t≤T} ‖F_N^{(k)}(t) - f_t^{⊗k}‖_TV ≤ C √k N^{-43/100}`.

## Conventions

* `Pos = ℝ³` (Euclidean), `Phase = Pos × Pos` (`z = (x, v)`), `Config N = Fin N → Phase`;
  `volume` is Lebesgue measure.  `coulombKernel ω 0 = 0` (junk value; the field integrates `K`
  against densities).
* The particle flow is *any* map `Φ : ℝ → Config N → Config N` with `Φ 0 = id` and
  `d/dt Φ_t(Z) = particleField (Φ_t Z)` (no `choose`); likewise `f` is *any* classical solution.
* Time is `ℝ` (the paper solves for `t ≥ 0` and extends by time reversal).  Classical solution:
  `C¹` in `(t, z)`, nonnegative, integrable in `z`, with the self field `E` jointly continuous,
  `C¹` in `x` with `∇ₓE` jointly continuous, and `E` bounded on `[-T, T] × ℝ³` for every `T`
  (the usual classical notion; bounded spatial density is then derived, not assumed), and the
  equation holds pointwise for all `t ∈ ℝ`.
* The probability in (b) is the outer measure of the bad set of initial configurations (no
  measurability claimed).  (c) is deterministic and uses Mathlib's `tvDist` (the full `L¹` mass
  `|μ - ν|(univ)`, the paper's "total variation").
* "`N` large" is `N ≥ 2`; `C, C_D` are enlarged.  `C` is independent of `D`.
-/

@[expose] public section

noncomputable section

namespace CoulombCutoffChallenge

open MeasureTheory

/-- Physical space `ℝ³`. -/
abbrev Pos := EuclideanSpace ℝ (Fin 3)

/-- Phase space `ℝ³ × ℝ³`, points `z = (x, v)`. -/
abbrev Phase := Pos × Pos

/-- Configurations of `N` particles. -/
abbrev Config (N : ℕ) := Fin N → Phase

/-- The Coulomb kernel `K(x) = ω x / |x|³` (`coulombKernel ω 0 = 0`). -/
def coulombKernel (ω : ℝ) (x : Pos) : Pos := (ω * (‖x‖ ^ 3)⁻¹) • x

/-- The cutoff kernel `K_ε(x) = ω x / max(|x|, ε)³`. -/
def maxCutoffKernel (ω ε : ℝ) (x : Pos) : Pos := (ω * (max ‖x‖ ε ^ 3)⁻¹) • x

/-- The vector field of the particle system:
`(Z_i) ↦ (V_i, (1/N) ∑_{j≠i} K_ε(X_i - X_j))`. -/
def particleField {N : ℕ} (Kε : Pos → Pos) (Z : Config N) : Config N := fun i =>
  ((Z i).2, (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, Kε ((Z i).1 - (Z j).1))

/-- `Φ t Z` is the solution at time `t ∈ ℝ` of the particle system started at `Z`. -/
def IsParticleFlow {N : ℕ} (Kε : Pos → Pos) (Φ : ℝ → Config N → Config N) : Prop :=
  (∀ Z, Φ 0 Z = Z) ∧ ∀ Z t, HasDerivAt (fun s => Φ s Z) (particleField Kε (Φ t Z)) t

/-- Spatial density `ρ(t, x) = ∫ f(t, x, v) dv`. -/
def spatialDensity (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : ℝ := ∫ v, f t (x, v)

/-- Self-consistent field `E(t, x) = ∫ K(x - y) ρ(t, y) dy`. -/
def selfField (ω : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : Pos :=
  ∫ y, spatialDensity f t y • coulombKernel ω (x - y)

/-- `f` is a classical solution of `∂ₜ f + v·∇ₓ f + E·∇ᵥ f = 0` on `ℝ`: `C¹` in `(t, z)`,
nonnegative, integrable in `z`, with the self field `E` jointly continuous, `C¹` in `x` with `∇ₓE`
jointly continuous and bounded on `[-T, T] × ℝ³` for every `T` (the usual notion of classical
solution; bounded density is derived), and the equation holds pointwise. -/
def IsClassicalVPSolution (ω : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  ContDiff ℝ 1 (fun p : ℝ × Phase => f p.1 p.2) ∧ (∀ t z, 0 ≤ f t z) ∧
  (∀ t, Integrable (f t)) ∧
  Continuous (fun p : ℝ × Pos => selfField ω f p.1 p.2) ∧
  (∀ t, Differentiable ℝ (selfField ω f t)) ∧
  Continuous (fun p : ℝ × Pos => fderiv ℝ (selfField ω f p.1) p.2) ∧
  (∀ T : ℝ, ∃ C : ℝ, ∀ t ∈ Set.Icc (-T) T, ∀ x, ‖selfField ω f t x‖ ≤ C) ∧
  ∀ t x v, fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, (x, v)) (1, (v, selfField ω f t x)) = 0

/-- The data class: `fin` is a positive `C²` probability density with
`∫ e^{c|v|} fin ≤ M` and `‖∇ log fin‖, ‖∇² log fin‖ ≤ B`. -/
def IsShortDatum (c M B : ℝ) (fin : Phase → ℝ) : Prop :=
  0 < c ∧ (∀ z, 0 < fin z) ∧ ContDiff ℝ 2 fin ∧ Integrable fin ∧ ∫ z, fin z = 1 ∧
  Integrable (fun z => Real.exp (c * ‖z.2‖) * fin z) ∧
  ∫ z, Real.exp (c * ‖z.2‖) * fin z ≤ M ∧
  (∀ z, ‖fderiv ℝ (fun z => Real.log (fin z)) z‖ ≤ B) ∧
  ∀ z, ‖iteratedFDeriv ℝ 2 (fun z => Real.log (fin z)) z‖ ≤ B

/-- The initial law `(fin dz)^{⊗N}` of the configuration. -/
def initialLaw (fin : Phase → ℝ) (N : ℕ) : Measure (Config N) :=
  Measure.pi (fun _ : Fin N => volume.withDensity (fun z => ENNReal.ofReal (fin z)))

/-- The joint density `F_N(t, Z) = ∏ fin((Φ_{-t} Z)_i)`. -/
def jointDensity {N : ℕ} (Φ : ℝ → Config N → Config N) (fin : Phase → ℝ) (t : ℝ)
    (Z : Config N) : ℝ :=
  ∏ i, fin ((Φ (-t) Z) i)

/-- The logarithmic ratio `λ(t) = log (F_N(t, Z(t)) / f_t^{⊗N}(Z(t)))` along the trajectory
started at `Z₀`, `Z(t) = Φ t Z₀`. -/
def logRatio {N : ℕ} (Φ : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ) (fin : Phase → ℝ)
    (t : ℝ) (Z₀ : Config N) : ℝ :=
  Real.log (jointDensity Φ fin t (Φ t Z₀)) - Real.log (∏ i, f t ((Φ t Z₀) i))

/-- The `k`-particle marginal (first `k` particles) of the law of `Z(t)`. -/
def marginalLaw {N : ℕ} (Φ : ℝ → Config N → Config N) (fin : Phase → ℝ) (t : ℝ) (k : ℕ)
    (h : k ≤ N) : Measure (Config k) :=
  ((initialLaw fin N).map (Φ t)).map (fun Z i => Z (Fin.castLE h i))

/-- The product law `(f_t dz)^{⊗k}`. -/
def productLaw (f : ℝ → Phase → ℝ) (t : ℝ) (k : ℕ) : Measure (Config k) :=
  Measure.pi (fun _ : Fin k => volume.withDensity (fun z => ENNReal.ofReal (f t z)))

/-- **Theorem 1** of rev4 (`theo:main`): for `ω = ±1`, `T > 0`, `c > 0`, `M, B`, there is `C`
such that for every `D > 0` there is `C_D` such that, for every short datum `fin`, every classical
solution `f` with `f 0 = fin`, every `N ≥ 2` and every flow `Φ` of the particle system with
cutoff `ε = N^{-51/100}`: (a) the law of `Z(t)` has density `jointDensity`; (b)
`P(∃ t ∈ [0,T], |λ(t)| > C N^{7/50}) ≤ C_D N^{-D}`; (c) for all `1 ≤ k ≤ N`, `t ∈ [0,T]`,
`tvDist F_N^{(k)}(t) f_t^{⊗k} ≤ C √k N^{-43/100}`. -/
theorem coulomb_cutoff_below_sqrtN :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ, ∃ C : ℝ, ∀ D : ℝ, 0 < D →
      ∃ C_D : ℝ, ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ N : ℕ, 2 ≤ N → ∀ Φ : ℝ → Config N → Config N,
          IsParticleFlow (maxCutoffKernel ω ((N : ℝ) ^ (-(51 / 100 : ℝ)))) Φ →
          (∀ t : ℝ, (initialLaw fin N).map (Φ t) =
            volume.withDensity (fun Z => ENNReal.ofReal (jointDensity Φ fin t Z))) ∧
          initialLaw fin N {Z₀ | ∃ t ∈ Set.Icc (0 : ℝ) T,
              C * (N : ℝ) ^ (7 / 50 : ℝ) < |logRatio Φ f fin t Z₀|} ≤
            ENNReal.ofReal (C_D * (N : ℝ) ^ (-D)) ∧
          ∀ k : ℕ, ∀ hk : k ≤ N, 1 ≤ k → ∀ t ∈ Set.Icc (0 : ℝ) T,
            tvDist (marginalLaw Φ fin t k hk) (productLaw f t k) ≤
              C * Real.sqrt k * (N : ℝ) ^ (-(43 / 100 : ℝ)) := by
  sorry

end CoulombCutoffChallenge
