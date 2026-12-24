module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The Vlasov--Poisson limit in the repulsive case with cutoff `N^{-2/3+δ}`: the statement

This file imports only Mathlib. It contains the definitions which the claims of `Coulomb-repulsive.tex` need, and the claims,
and it ends with a deliberate `sorry`: the proofs are in the library. The definitions have the names which they have in the
library (`CoulombCutoff/Setting`, `RepulsiveChaos/Setting`).

The four claims are:

* the main theorem (`I:result`): for data with `eq:data`, all `0 < δ ≤ 1/100`, `0 < σ ≤ δ/1000` and all `N ≥ 1`, the bound with
  probability `1 - C e^{-cp}` for the logarithm of the density ratio along the flow, `p = N^{1/6-δ/8}`, the relative entropy per
  particle, and total variation for all marginals. The constants depend only on `δ, σ, T` and the bounds in the data;
* the same for all `0 < σ < δ/2` (the remark after the theorem);
* the example of the paper: the solution with datum proportional to `exp(-√(1+|x|²+|v|²))` satisfies the assumptions on a short
  interval and is not stationary;
* for a linear core two particles can stay near zero arbitrarily long (the same remark).
-/

@[expose] public section

/-! ## From Part A: phase space, the Coulomb kernel, the particle system, the limit field, product laws -/

namespace CoulombCutoff

open MeasureTheory

/-- Physical space `ℝ³`. -/
abbrev Pos := EuclideanSpace ℝ (Fin 3)

/-- Phase space `ℝ³ × ℝ³`, points `z = (x, v)`. -/
abbrev Phase := Pos × Pos

/-- Configurations of `N` particles in phase space. -/
abbrev Config (N : ℕ) := Fin N → Phase

/-- The Coulomb kernel `K(x) = ω x / |x|³`, with `coulombKernel ω 0 = 0`. -/
noncomputable def coulombKernel (ω : ℝ) (x : Pos) : Pos := (ω * (‖x‖ ^ 3)⁻¹) • x

/-- Force on particle `i`: `(1/N) ∑_{j≠i} K_ε(x_i - x_j)`. -/
noncomputable def particleForce {N : ℕ} (Kε : Pos → Pos) (Z : Config N) (i : Fin N) : Pos :=
  (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, Kε ((Z i).1 - (Z j).1)

/-- The vector field of the particle system on `Config N`. -/
noncomputable def particleField {N : ℕ} (Kε : Pos → Pos) (Z : Config N) : Config N :=
  fun i => ((Z i).2, particleForce Kε Z i)

/-- Spatial density `ρ(t, x) = ∫ f(t, x, v) dv`. -/
noncomputable def spatialDensity (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : ℝ := ∫ v, f t (x, v)

/-- Self-consistent field `E(t, x) = ∫ K(x - y) ρ(t, y) dy`. -/
noncomputable def selfField (ω : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : Pos :=
  ∫ y, spatialDensity f t y • coulombKernel ω (x - y)

/-- The product law `(f_t dz)^{⊗k}`. -/
noncomputable def productLaw (f : ℝ → Phase → ℝ) (t : ℝ) (k : ℕ) : Measure (Config k) :=
  Measure.pi (fun _ : Fin k => volume.withDensity (fun z => ENNReal.ofReal (f t z)))

end CoulombCutoff

namespace RepulsiveChaos

open MeasureTheory InformationTheory Set
open scoped ENNReal

/-! ## The core `eq:core`, the scales, the assumptions `eq:data` -/

abbrev Pos := CoulombCutoff.Pos
abbrev Phase := CoulombCutoff.Phase
abbrev Config := CoulombCutoff.Config

/-- The cutoff `ε = N^{-2/3+δ}`. -/
noncomputable def coreRadius (δ : ℝ) (N : ℕ) : ℝ := (N : ℝ) ^ (-2 / 3 + δ)

/-- The scale `p = N^{1/6-δ/8}`. -/
noncomputable def likelihoodScale (δ : ℝ) (N : ℕ) : ℝ := (N : ℝ) ^ (1 / 6 - δ / 8)

/-- The force `K_ε`: `x/|x|³` for `|x| ≥ ε` and `ε^{-3} (|x|/ε)^{-σ} x` for `|x| < ε`. -/
noncomputable def coreForce (ε σ : ℝ) (x : Pos) : Pos :=
  if x = 0 then 0
  else if ε ≤ ‖x‖ then CoulombCutoff.coulombKernel 1 x
  else (ε ^ (-3 : ℝ) * (‖x‖ / ε) ^ (-σ)) • x

/-- The vector field of the particle system. -/
noncomputable def field (δ σ : ℝ) {N : ℕ} (Z : Config N) : Config N :=
  CoulombCutoff.particleField (coreForce (coreRadius δ N) σ) Z

def DistinctPositions {N : ℕ} (Z : Config N) : Prop :=
  ∀ i j : Fin N, i ≠ j → (Z i).1 ≠ (Z j).1

/-- The actual uncut reference self-field (repulsive sign). -/
noncomputable def E (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : Pos :=
  CoulombCutoff.selfField 1 f t x

/-- The function `A_t = -∇_v log f_t`. -/
noncomputable def score (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : Pos :=
  -gradient (fun v : Pos => Real.log (f t (z.1,v))) z.2

def paddedWindow (T pad : ℝ) : Set ℝ := Ioo (-pad) (T + pad)

/-- The assumptions `eq:data`, on a neighbourhood of `[0,T]`: a positive `C⁴` probability density which solves the
Vlasov--Poisson equation, exponential decay of its derivatives up to order three, bounds of the same order for the field and
for `∇_v log f`. -/
structure RepulsiveData (T pad C c : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  T_pos : 0 < T
  pad_pos : 0 < pad
  C_pos : 0 < C
  c_pos : 0 < c
  smooth : ContDiffOn ℝ 4 (fun p : ℝ × Phase => f p.1 p.2)
    (paddedWindow T pad ×ˢ (univ : Set Phase))
  positive : ∀ t ∈ paddedWindow T pad, ∀ z, 0 < f t z
  probability : ∀ t ∈ paddedWindow T pad,
    Integrable (f t) volume ∧ ∫ z, f t z = 1
  equation : ∀ t ∈ paddedWindow T pad, ∀ z,
    fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t,z)
      (1,(z.2,E f t z.1)) = 0
  density_derivatives : ∀ t ∈ paddedWindow T pad, ∀ z (j : ℕ), j ≤ 3 →
    ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖))
  field_score_derivatives : ∀ t ∈ paddedWindow T pad, ∀ z (j : ℕ), j ≤ 3 →
    ‖iteratedFDeriv ℝ j (E f t) z.1‖ + ‖iteratedFDeriv ℝ j (score f t) z‖ ≤ C

/-! ## The flow, the densities, the conclusion -/

/-- An everywhere collision-free entire trajectory. Its existence for almost every datum is part of the claim. -/
def IsEntireTrajectory {N : ℕ} (δ σ : ℝ) (Z : Config N) (γ : ℝ → Config N) : Prop :=
  γ 0 = Z ∧ (∀ t, DistinctPositions (γ t)) ∧
    ∀ t, HasDerivAt γ (field δ σ (γ t)) t

def goodInitial {N : ℕ} (δ σ : ℝ) : Set (Config N) :=
  {Z | ∃ γ : ℝ → Config N, IsEntireTrajectory δ σ Z γ}

/-- The trajectory on the good set, the identity off it (a null set, by `DensityVersion`). -/
noncomputable def particleFlow {N : ℕ} (δ σ : ℝ) (t : ℝ) (Z : Config N) : Config N :=
  by
    classical
    exact if h : Z ∈ goodInitial δ σ then (Classical.choose h) t else Z

noncomputable def productLaw (f : ℝ → Phase → ℝ) (t : ℝ) (N : ℕ) :
    Measure (Config N) := CoulombCutoff.productLaw f t N

noncomputable def particleLaw {N : ℕ} (δ σ : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) :
    Measure (Config N) :=
  (productLaw f 0 N).map (particleFlow δ σ t)

noncomputable def particleDensity {N : ℕ} (δ σ : ℝ) (f : ℝ → Phase → ℝ)
    (t : ℝ) (Z : Config N) : ℝ :=
  by
    classical
    exact if Z ∈ goodInitial δ σ then ∏ i, f 0 (particleFlow δ σ (-t) Z i) else 0

noncomputable def referenceDensity {N : ℕ} (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) :
    ℝ := ∏ i, f t (Z i)

noncomputable def likelihood {N : ℕ} (δ σ : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ)
    (Z : Config N) : ℝ :=
  by
    classical
    exact if Z ∈ goodInitial δ σ then
      Real.log (particleDensity δ σ f t (particleFlow δ σ t Z)) -
        Real.log (referenceDensity f t (particleFlow δ σ t Z)) else 0

noncomputable def marginal {N : ℕ} (μ : Measure (Config N)) (m : ℕ) (hm : m ≤ N) :
    Measure (Config m) := μ.map (fun Z i => Z (Fin.castLE hm i))

def likelihoodBad {N : ℕ} (δ σ T C : ℝ) (f : ℝ → Phase → ℝ) :
    Set (Config N) :=
  {Z | ∃ t ∈ Icc 0 T, C * likelihoodScale δ N < |likelihood δ σ f t Z|}

/-- The density of the law of `Z(t)`, the image of the initial law by the flow; it is positive and exactly transported on the common good set. -/
def DensityVersion (δ σ : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) : Prop :=
    Measurable (fun p : ℝ × Config N => particleDensity δ σ f p.1 p.2) ∧
    (∀ t, IsProbabilityMeasure (particleLaw (N := N) δ σ f t)) ∧
    (∀ t, particleLaw (N := N) δ σ f t =
      volume.withDensity (fun Z => ENNReal.ofReal (particleDensity δ σ f t Z))) ∧
    (∀ t (Z : Config N), Z ∈ goodInitial δ σ →
      particleDensity δ σ f t (particleFlow δ σ t Z) = ∏ i, f 0 (Z i))

/-- The conclusion of the main theorem: the density of the law of `Z(t)`; the bound for `sup_t |log(F_N(t)/G_t)(Z(t))|` outside
an event of probability `C e^{-cp}`; relative entropy per particle; total variation (half of the `L¹` distance) for the first
`m` particles. -/
def MainConclusion (δ σ T C c : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) : Prop :=
  DensityVersion δ σ f N ∧
  (productLaw f 0 N) (likelihoodBad δ σ T C f) ≤
      ENNReal.ofReal (C * Real.exp (-c * likelihoodScale δ N)) ∧
  (∀ t ∈ Icc 0 T,
    klDiv (particleLaw (N := N) δ σ f t) (productLaw f t N) /
      ENNReal.ofReal (N : ℝ) ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-5 / 6 - δ / 8))) ∧
  ∀ (m : ℕ) (hm₁ : 1 ≤ m) (hm : m ≤ N) (t : ℝ), t ∈ Icc 0 T →
    tvDist (marginal (particleLaw (N := N) δ σ f t) m hm) (productLaw f t m) / 2 ≤
      C * Real.sqrt ((m : ℝ) * likelihoodScale δ N / N)

/-! ## The claims -/

/-- The datum of the example, before normalisation. -/
noncomputable def exampleShape (z : Phase) : ℝ :=
  Real.exp (-Real.sqrt (1 + ‖z.1‖^2 + ‖z.2‖^2))

noncomputable def exampleDensity (z : Phase) : ℝ :=
  exampleShape z / (∫ y, exampleShape y)

/-- The main theorem, its extension to all exponents `σ < δ/2` of the core, the example, and the linear core. -/
theorem repulsive_claims :
    (∀ δ σ T pad Cdata cdata : ℝ, 0 < δ → δ ≤ 1/100 → 0 < σ → σ ≤ δ/1000 → 0 < T → 0 < pad → 0 < Cdata → 0 < cdata →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
        ∀ N : ℕ, 1 ≤ N → MainConclusion δ σ T C c f N) ∧
    (∀ δ σ T pad Cdata cdata : ℝ, 0 < δ → δ ≤ 1/100 → 0 < σ → σ < δ/2 → 0 < T → 0 < pad → 0 < Cdata → 0 < cdata →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
        ∀ N : ℕ, 1 ≤ N → MainConclusion δ σ T C c f N) ∧
    (∃ T pad C c : ℝ, ∃ f : ℝ → Phase → ℝ,
      RepulsiveData T pad C c f ∧ f 0 = exampleDensity ∧
      (∃ t ∈ Ioc 0 T, ∃ z, f t z ≠ f 0 z)) ∧
    (∀ T : ℝ, 0 ≤ T → ∃ x v : ℝ → ℝ, 0 < x 0 ∧ v 0 = 0 ∧
      (∀ t, HasDerivAt x (v t) t ∧ HasDerivAt v (2*x t) t) ∧
      ∀ t ∈ Icc 0 T, 0 < x t ∧ x t < 1) := by
  sorry

end RepulsiveChaos
