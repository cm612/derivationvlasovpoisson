module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Part F: the statements of `Coulomb-739.tex`

This file imports only Mathlib. It contains the definitions which the main statements of Part F need, and those main
statements, and it ends with a deliberate `sorry` in each of them: the proofs are in the library `ChaosF`
(`coulomb-below-two-thirds/lean`). The definitions have the names which they have in the library: `CoulombCutoff` (Part A),
`RepulsiveChaos` (Part D) and `ChaosF`; the bodies are the same terms.

The statements are the 31 theorems of the table of `README.md`, all except the auxiliary `ChaosF.small_input`:

* the main results of `ChaosF/Final/Statement.lean`: `main_result` (Theorem `I:result`), `main_chaos` (propagation of chaos),
  `main_trajectories` (trajectories and close encounters), `main_thermal` and `thermal_all` (Corollary `I:thermal`), with the
  exponent identity `exponent_899685`;
* `ChaosF/Final/Extras.lean`: the flux correction, the core work and the weak observables;
* `ChaosF/Final/Further.lean`: the example, the tagged particle, smooth cores, the signed flux, the central limit theorem and
  their thermal forms, with the additions of `TaggedRadius.lean` and `SmoothCoreExists.lean`;
* `ChaosF/Final/Barrier.lean` and `BarrierMore.lean`: the limitation on the probability bound (Section 13).

Left out: the other parts of the setting of Part F which these statements do not use, and all proofs.
-/

@[expose] public section

/-! ## From Part A: positions, phase space, the Coulomb kernel, the particle system, the product law -/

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

/-! ## From Part D: the common definitions of the repulsive case -/

namespace RepulsiveChaos

open MeasureTheory InformationTheory Set
open scoped ENNReal

abbrev Pos := CoulombCutoff.Pos
abbrev Phase := CoulombCutoff.Phase
abbrev Config := CoulombCutoff.Config

def DistinctPositions {N : ℕ} (Z : Config N) : Prop :=
  ∀ i j : Fin N, i ≠ j → (Z i).1 ≠ (Z j).1

/-- The actual uncut reference self-field (repulsive sign). -/
noncomputable def E (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : Pos :=
  CoulombCutoff.selfField 1 f t x

noncomputable def score (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : Pos :=
  -gradient (fun v : Pos => Real.log (f t (z.1,v))) z.2

def paddedWindow (T pad : ℝ) : Set ℝ := Ioo (-pad) (T + pad)

/-- Reference characteristic predicate, to be constructed by the padded-field ODE.
Only times inside the given neighbourhood are constrained. -/
structure ReferenceFlow (T pad : ℝ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) : Prop where
  self : ∀ t ∈ paddedWindow T pad, ∀ z, φ t t z = z
  deriv : ∀ t ∈ paddedWindow T pad, ∀ s ∈ paddedWindow T pad, ∀ z,
    HasDerivAt (fun u => φ u t z) ((φ s t z).2,E f s (φ s t z).1) s
  comp : ∀ r ∈ paddedWindow T pad, ∀ s ∈ paddedWindow T pad,
    ∀ t ∈ paddedWindow T pad, ∀ z, φ r s (φ s t z) = φ r t z
  joint_continuous : ContinuousOn (fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2)
    (paddedWindow T pad ×ˢ (paddedWindow T pad ×ˢ (univ : Set Phase)))

noncomputable def productLaw (f : ℝ → Phase → ℝ) (t : ℝ) (N : ℕ) :
    Measure (Config N) := CoulombCutoff.productLaw f t N

noncomputable def referenceDensity {N : ℕ} (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) :
    ℝ := ∏ i, f t (Z i)

noncomputable def marginal {N : ℕ} (μ : Measure (Config N)) (m : ℕ) (hm : m ≤ N) :
    Measure (Config m) := μ.map (fun Z i => Z (Fin.castLE hm i))

end RepulsiveChaos

/-! ## Part F: the setting `eq:core`, `eq:newton`, `eq:vp`, `eq:data` -/

namespace ChaosF

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal ContDiff Topology

abbrev Pos := CoulombCutoff.Pos
abbrev Phase := CoulombCutoff.Phase
abbrev Config := CoulombCutoff.Config

export RepulsiveChaos (DistinctPositions E score paddedWindow productLaw marginal referenceDensity
  ReferenceFlow)

/-- `eta = 10^-6`, and `sigma_* := eta`. -/
noncomputable def eta : ℝ := 1 / 1000000

/-- `sigma_* := eta`. -/
noncomputable def sigmaStar : ℝ := eta

/-- `7/10 <= beta <= 739/1000`. -/
def BetaRange (β : ℝ) : Prop := 7 / 10 ≤ β ∧ β ≤ 739 / 1000

/-- `eps = N^(-beta)`. -/
noncomputable def coreRadius (β : ℝ) (N : ℕ) : ℝ := (N : ℝ) ^ (-β)

/-- `p = N^(100315 eta) = N^0.100315`. -/
noncomputable def likelihoodScale (N : ℕ) : ℝ := (N : ℝ) ^ (100315 * eta)

/-- The smooth non-increasing transition `zeta` on `[0,infty)`, values in `[0,1]`, equal to `1` on `[0,3/4]` and to `0` on
`[1,infty)`. -/
structure Cutoff (ζ : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ ζ (Ici 0)
  antitone : AntitoneOn ζ (Ici 0)
  mem_Icc : ∀ r, 0 ≤ r → ζ r ∈ Icc (0 : ℝ) 1
  one_of_le : ∀ r, 0 ≤ r → r ≤ 3 / 4 → ζ r = 1
  zero_of_ge : ∀ r, 1 ≤ r → ζ r = 0

/-- `g(r) = zeta(r) r^(1-sigma_*) + (1-zeta(r)) r^(-2)` for `r > 0`. -/
noncomputable def coreProfile (ζ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ζ r * r ^ (1 - sigmaStar) + (1 - ζ r) * r ^ (-2 : ℝ)

/-- `K_eps(x) = eps^-2 g(|x|/eps) x/|x|` for `x != 0`, `K_eps(0) = 0`. -/
noncomputable def coreForce (ζ : ℝ → ℝ) (ε : ℝ) (x : Pos) : Pos :=
  if x = 0 then 0 else (ε ^ (-2 : ℝ) * coreProfile ζ (‖x‖ / ε)) • (‖x‖⁻¹ • x)

/-- The vector field `(V_i, F_i)_i` of `eq:newton`. -/
noncomputable def newtonField (ζ : ℝ → ℝ) (β : ℝ) {N : ℕ} (Z : Config N) : Config N :=
  CoulombCutoff.particleField (coreForce ζ (coreRadius β N)) Z

/-- An everywhere collision-free entire solution of `eq:newton` from `Z`.  No existence assumption. -/
def IsEntireTrajectory {N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (Z : Config N) (γ : ℝ → Config N) : Prop :=
  γ 0 = Z ∧ (∀ t, DistinctPositions (γ t)) ∧ ∀ t, HasDerivAt γ (newtonField ζ β (γ t)) t

/-- The set of initial data with an entire collision-free solution. -/
def goodInitial {N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) : Set (Config N) :=
  {Z | ∃ γ : ℝ → Config N, IsEntireTrajectory ζ β Z γ}

/-- The Newton flow `Z(0) ↦ Z(t)`, on the good set (unique there), the identity off it. -/
noncomputable def particleFlow {N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (t : ℝ) (Z : Config N) : Config N :=
  by
    classical
    exact if h : Z ∈ goodInitial ζ β then (Classical.choose h) t else Z

/-- `eq:vp` and `eq:data`, on a padded neighbourhood `(-pad, T+pad)` of `[0,T]`: `f` positive, smooth (`C^infty`), a probability
density, a solution of `eq:vp` with `E = K * rho` (`RepulsiveChaos.E`), `|D_z^j f| <= C exp(-c(|x|+|v|))` and
`|D_x^j E| + |D_z^j grad_v log f| <= C` for `0 <= j <= 3`. -/
structure ChaosData (T pad C c : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  T_pos : 0 < T
  pad_pos : 0 < pad
  C_pos : 0 < C
  c_pos : 0 < c
  smooth : ContDiffOn ℝ ∞ (fun p : ℝ × Phase => f p.1 p.2)
    (paddedWindow T pad ×ˢ (univ : Set Phase))
  positive : ∀ t ∈ paddedWindow T pad, ∀ z : Phase, 0 < f t z
  probability : ∀ t ∈ paddedWindow T pad, Integrable (f t) volume ∧ ∫ z, f t z = 1
  equation : ∀ t ∈ paddedWindow T pad, ∀ z : Phase,
    fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) (1, (z.2, E f t z.1)) = 0
  density_derivatives : ∀ t ∈ paddedWindow T pad, ∀ (z : Phase) (j : ℕ), j ≤ 3 →
    ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖))
  field_score_derivatives : ∀ t ∈ paddedWindow T pad, ∀ (z : Phase) (j : ℕ), j ≤ 3 →
    ‖iteratedFDeriv ℝ j (E f t) z.1‖ + ‖iteratedFDeriv ℝ j (score f t) z‖ ≤ C

/-- Corollary `I:thermal` (L11717): the bounded score `-grad_v log f` is replaced by the bounded `A^b = -grad_v log f - gamma v`
(all the other conditions of `eq:data`, including the bound on `E`, are kept). -/
structure ThermalData (γ T pad C c : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  T_pos : 0 < T
  pad_pos : 0 < pad
  C_pos : 0 < C
  c_pos : 0 < c
  smooth : ContDiffOn ℝ ∞ (fun p : ℝ × Phase => f p.1 p.2)
    (paddedWindow T pad ×ˢ (univ : Set Phase))
  positive : ∀ t ∈ paddedWindow T pad, ∀ z : Phase, 0 < f t z
  probability : ∀ t ∈ paddedWindow T pad, Integrable (f t) volume ∧ ∫ z, f t z = 1
  equation : ∀ t ∈ paddedWindow T pad, ∀ z : Phase,
    fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) (1, (z.2, E f t z.1)) = 0
  density_derivatives : ∀ t ∈ paddedWindow T pad, ∀ (z : Phase) (j : ℕ), j ≤ 3 →
    ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖))
  field_derivatives : ∀ t ∈ paddedWindow T pad, ∀ (z : Phase) (j : ℕ), j ≤ 3 →
    ‖iteratedFDeriv ℝ j (E f t) z.1‖ ≤ C
  thermal_score_derivatives : ∀ t ∈ paddedWindow T pad, ∀ (z : Phase) (j : ℕ), j ≤ 3 →
    ‖iteratedFDeriv ℝ j (fun w : Phase => score f t w - γ • w.2) z‖ ≤ C

/-- `F_N(t)`: the law of `Z(t)` when `Z(0) ~ f_0^{⊗N}` (`F_N(0) = G_0`). -/
noncomputable def particleLaw {N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) : Measure (Config N) :=
  (productLaw f 0 N).map (particleFlow ζ β t)

/-- The density version `F_N(t, Z) = prod_i f_0((Phi_{-t} Z)_i)` (on the good set; `0` off it). -/
noncomputable def particleDensity {N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) : ℝ :=
  by
    classical
    exact if Z ∈ goodInitial ζ β then ∏ i, f 0 (particleFlow ζ β (-t) Z i) else 0

/-- `Lambda_t(Z_0) = log (F_N(t)/G_t)(Z(t))`, `G_t = f_t^{⊗N}` (`referenceDensity`); `0` off the good set. -/
noncomputable def likelihood {N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) : ℝ :=
  by
    classical
    exact if Z ∈ goodInitial ζ β then
      Real.log (particleDensity ζ β f t (particleFlow ζ β t Z)) -
        Real.log (referenceDensity f t (particleFlow ζ β t Z)) else 0

/-- `{ sup_{[0,T]} |Lambda_t| > C p }` as `{Z_0 | ∃ t ∈ [0,T], C p < |Lambda_t(Z_0)|}`. -/
def likelihoodBad {N : ℕ} (ζ : ℝ → ℝ) (β T C : ℝ) (f : ℝ → Phase → ℝ) : Set (Config N) :=
  {Z | ∃ t ∈ Icc 0 T, C * likelihoodScale N < |likelihood ζ β f t Z|}

/-- The law `F_N(t)` is a probability measure with the (measurable in `(t,Z)`) density version `particleDensity`, equal to
`f_0^{⊗N}` along the flow. -/
def DensityVersion (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) : Prop :=
  Measurable (fun p : ℝ × Config N => particleDensity ζ β f p.1 p.2) ∧
  (∀ t, IsProbabilityMeasure (particleLaw (N := N) ζ β f t)) ∧
  (∀ t, particleLaw (N := N) ζ β f t =
    volume.withDensity (fun Z => ENNReal.ofReal (particleDensity ζ β f t Z))) ∧
  (∀ t (Z : Config N), Z ∈ goodInitial ζ β →
    particleDensity ζ β f t (particleFlow ζ β t Z) = ∏ i, f 0 (Z i))

/-- Theorem `I:result`, for fixed `f`, `N`: `p = likelihoodScale N`; `H(F_N(t)|G_t) = klDiv` (in `ℝ≥0∞`, so finiteness is
part of the claim); `TV = tvDist / 2` (half the `L^1` distance). -/
def MainConclusion (ζ : ℝ → ℝ) (β T C c : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) : Prop :=
  DensityVersion ζ β f N ∧
  (productLaw f 0 N) (likelihoodBad ζ β T C f) ≤ ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) ∧
  (∀ t ∈ Icc 0 T,
    klDiv (particleLaw (N := N) ζ β f t) (productLaw f t N) ≤ ENNReal.ofReal (C * likelihoodScale N)) ∧
  ∀ (m : ℕ) (hm₁ : 1 ≤ m) (hm : m ≤ N), ∀ t ∈ Icc 0 T,
    tvDist (marginal (particleLaw (N := N) ζ β f t) m hm) (productLaw f t m) / 2 ≤
      C * Real.sqrt ((m : ℝ) * likelihoodScale N / N)

/-- `#C(r)`: the unordered pairs `i < j` which come within distance `r` (`|X_i(t) - X_j(t)| <= r`) for some `t ∈ [0,T]`. -/
noncomputable def encounterPairs {N : ℕ} (ζ : ℝ → ℝ) (β T r : ℝ) (Z : Config N) : Finset (Fin N × Fin N) := by
  classical
  exact Finset.univ.filter fun ij : Fin N × Fin N =>
    ij.1 < ij.2 ∧ ∃ t ∈ Icc 0 T, ‖(particleFlow ζ β t Z ij.1).1 - (particleFlow ζ β t Z ij.2).1‖ ≤ r

/-- The good event of `paths:results`: `(1/N) ∑_i sup_t |Z_i(t) - Zbar_i(t)| <= C N^(-1/3)` (stated with a family of bounds
`s i`, so no `sSup` is needed) and `#C(r) <= C N^2 max(r, eps)^2` for all `r >= 0`. -/
def TrajectoryGood {N : ℕ} (ζ : ℝ → ℝ) (β T C : ℝ) (φ : ℝ → ℝ → Phase → Phase) (Z : Config N) : Prop :=
  (∃ s : Fin N → ℝ, (∀ i, ∀ t ∈ Icc 0 T, ‖particleFlow ζ β t Z i - φ t 0 (Z i)‖ ≤ s i) ∧
      (N : ℝ)⁻¹ * ∑ i, s i ≤ C * (N : ℝ) ^ (-(1 / 3 : ℝ))) ∧
  ∀ r : ℝ, 0 ≤ r →
    ((encounterPairs ζ β T r Z).card : ℝ) ≤ C * (N : ℝ) ^ 2 * (max r (coreRadius β N)) ^ 2

/-- The probability (outer measure) that `TrajectoryGood` fails is at most `C e^{-cp}`. -/
def TrajectoryConclusion (ζ : ℝ → ℝ) (β T pad C c : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) : Prop :=
  ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
    (productLaw f 0 N) {Z : Config N | ¬ TrajectoryGood ζ β T C φ Z} ≤
      ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N))

/-- `p = N^0.100315` and `1 - 0.100315 = 0.899685` (consistency of the two displayed numerals of the paper). -/
theorem exponent_899685 : (1 : ℝ) - 100315 * eta = 899685 / 1000000 := by
  sorry

/-- **Theorem `I:result`.**  For all `β ∈ [7/10, 739/1000]`, every admissible `ζ`, `T, pad, C₀, c₀ > 0` there are
`C, c > 0` such that for every solution `f` with `eq:data` on `(-pad, T+pad)` and every `N ≥ 2` the three claims hold. -/
theorem main_result (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ N : ℕ, 2 ≤ N → MainConclusion ζ β T C c f N := by
  sorry

/-- The chaos corollary: for a fixed `f` and any `m(N) = o(N^{0.899685})`, `1 ≤ m(N) ≤ N`, the total variation of the
`m(N)`-marginal to `f_t^{⊗m}` tends to `0` uniformly on `[0,T]`. -/
theorem main_chaos (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀)
    (f : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f) (m : ℕ → ℕ)
    (hm₁ : ∀ N, 2 ≤ N → 1 ≤ m N) (hm : ∀ N, 2 ≤ N → m N ≤ N)
    (hlim : Tendsto (fun N : ℕ => (m N : ℝ) / (N : ℝ) ^ ((899685 : ℝ) / 1000000)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, ∀ hN : 2 ≤ N, N₀ ≤ N → ∀ t ∈ Icc 0 T,
      tvDist (marginal (particleLaw (N := N) ζ β f t) (m N) (hm N hN)) (productLaw f t (m N)) / 2 ≤ ε := by
  sorry

/-- Trajectories and close encounters (`paths:results`, L174-191): same quantifiers as `main_result`. -/
theorem main_trajectories (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ N : ℕ, 2 ≤ N → TrajectoryConclusion ζ β T pad C c f N := by
  sorry

/-- Corollary `I:thermal` (with Remark `rem:tail`): the same conclusions with the thermal score condition; the constants depend
also on `γ`. -/
theorem main_thermal (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (γ T pad C₀ c₀ : ℝ)
    (hγ : 0 < γ) (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C₀ c₀ f →
      ∀ N : ℕ, 2 ≤ N → MainConclusion ζ β T C c f N ∧ TrajectoryConclusion ζ β T pad C c f N := by
  sorry

end ChaosF

/-! ## ChaosF/Setting/General.lean -/

namespace ChaosF
namespace General
open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

/-- Entire collision-free solution of `Ẋ_i = V_i`, `V̇_i = q ∑_{j≠i} K(X_i - X_j)`. -/
def IsEntire {N : ℕ} (K : Pos → Pos) (Z : Config N) (γ : ℝ → Config N) : Prop :=
  γ 0 = Z ∧ (∀ t, DistinctPositions (γ t)) ∧ ∀ t, HasDerivAt γ (CoulombCutoff.particleField K (γ t)) t

/-- The initial data with an entire collision-free solution (conull and the solution unique there: `flow_general`). -/
def goodInitial {N : ℕ} (K : Pos → Pos) : Set (Config N) := {Z | ∃ γ : ℝ → Config N, IsEntire K Z γ}

/-- The flow on the good set, the identity off it. -/
noncomputable def flow {N : ℕ} (K : Pos → Pos) (t : ℝ) (Z : Config N) : Config N :=
  by
    classical
    exact if h : Z ∈ goodInitial K then (Classical.choose h) t else Z

/-- The density version `F_N(t, Z) = ∏_i f_0((Φ_{-t} Z)_i)` on the good set, `0` off it. -/
noncomputable def particleDensity {N : ℕ} (K : Pos → Pos) (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) : ℝ :=
  by
    classical
    exact if Z ∈ goodInitial K then ∏ i, f 0 (flow K (-t) Z i) else 0

/-- `Λ_t(Z_0) = log (F_N(t)/f_t^{⊗N})(Z(t))` on the good set, `0` off it. -/
noncomputable def likelihood {N : ℕ} (K : Pos → Pos) (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) : ℝ :=
  by
    classical
    exact if Z ∈ goodInitial K then
      Real.log (particleDensity K f t (flow K t Z)) - Real.log (referenceDensity f t (flow K t Z)) else 0

end General
end ChaosF

/-! ## ChaosF/Section2/LikelihoodDefs.lean -/

namespace ChaosF
namespace General
open MeasureTheory Set
open scoped ENNReal

/-- The first time in `[0,T]` at which `Λ_t` reaches the level `H`, and `T` if there is none (`σ_B` for `H = Bp`). -/
noncomputable def stopTime {N : ℕ} (K : Pos → Pos) (f : ℝ → Phase → ℝ) (T H : ℝ) (Z : Config N) : ℝ :=
  sInf ({T} ∪ {t ∈ Icc 0 T | H ≤ likelihood K f t Z})

end General
end ChaosF

/-! ## RepulsiveChaos/Setting/Basic.lean -/

namespace RepulsiveChaos
open MeasureTheory InformationTheory Set
open scoped ENNReal

noncomputable def charge (N : ℕ) : ℝ := (N : ℝ)⁻¹

end RepulsiveChaos

/-! ## RepulsiveChaos/Likelihood/Identity.lean -/

namespace RepulsiveChaos
open MeasureTheory Set
open Classical
open scoped ENNReal

noncomputable def pairSum {N : ℕ} (S : Finset (Fin N))
    (U : Phase → Phase → ℝ) (Z : Config N) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), U (Z i) (Z j)

noncomputable def centreKernel (μ : Measure Phase) (U : Phase → Phase → ℝ)
    (z z' : Phase) : ℝ :=
  U z z' - (∫ a, U z a ∂μ) - (∫ a, U a z' ∂μ) +
    (∫ a, ∫ b, U a b ∂μ ∂μ)

end RepulsiveChaos

/-! ## CoulombCutoff/Setting/Densities.lean -/

namespace CoulombCutoff
open MeasureTheory

/-- The initial one-particle measure `f_in dz` (A.Set.14). -/
noncomputable def initialMeasure (fin : Phase → ℝ) : Measure Phase :=
  volume.withDensity (fun z => ENNReal.ofReal (fin z))

end CoulombCutoff

/-! ## RepulsiveChaos/Likelihood/Identity.lean -/

namespace RepulsiveChaos
open MeasureTheory Set
open Classical
open scoped ENNReal

/-- F4: reference one-mark law. Its probability and transport properties
follow from RepulsiveData and referenceFlow_exists. -/
noncomputable def markLaw (f : ℝ → Phase → ℝ) (t : ℝ) : Measure Phase :=
  CoulombCutoff.initialMeasure (f t)

end RepulsiveChaos

/-! ## ChaosF/Gen/Defs.lean -/

namespace ChaosF
open MeasureTheory Set RepulsiveChaos
open scoped ContDiff

/-- The uncentred pair kernel of a velocity field `s` (`pairScore` for `s = score f`). -/
noncomputable def pairS (s : ℝ → Phase → Pos) (K : Pos → Pos) (t : ℝ) (z z' : Phase) : ℝ :=
  inner ℝ (s t z - s t z') (K (z.1 - z'.1))

/-- The doubly centred kernel under the law of `f t` (`centredScore` for `s = score f`). -/
noncomputable def centredS (s : ℝ → Phase → Pos) (f : ℝ → Phase → ℝ) (K : Pos → Pos) (t : ℝ) : Phase → Phase → ℝ :=
  centreKernel (markLaw f t) (pairS s K t)

/-- `q sum_{i<j}` of the centred kernel (`scoreSum` for `s = score f`). -/
noncomputable def scoreSumS {N : ℕ} (s : ℝ → Phase → Pos) (f : ℝ → Phase → ℝ) (K : Pos → Pos) (t : ℝ) (Z : Config N) : ℝ :=
  charge N * pairSum Finset.univ (centredS s f K t) Z

end ChaosF

/-! ## ChaosF/Final/Proofs/ThcA.lean -/

namespace ChaosF
open MeasureTheory Set RepulsiveChaos

/-- The thermal velocity field `A^b_t(x,v) = score f_t(x,v) - gamma v`. -/
noncomputable def thc_A (γ : ℝ) (f : ℝ → Phase → ℝ) : ℝ → Phase → Pos :=
  fun t z => score f t z - γ • z.2

end ChaosF

/-! ## ChaosF/Final/Proofs/ThcStopD.lean -/

namespace ChaosF
open MeasureTheory Set
open scoped ENNReal

/-- The score-sum work bound: for every `B > 0` the stopped score sum exceeds the level `p + C₂ ∫(p + Λ⁺)` with
probability at most `exp(-c₁ p)`. -/
def ThcWork (ζ : ℝ → ℝ) (γ T pad C c : ℝ) : Prop :=
  ∃ C₂ > 0, ∀ B > 0, ∃ c₁ > 0, ∃ N₀ : ℕ, ∀ β, BetaRange β → ∀ f, ThermalData γ T pad C c f → ∀ N, N₀ ≤ N → 2 ≤ N →
    productLaw f 0 N {Z₀ | ∃ t ∈ Icc 0 (General.stopTime (coreForce ζ (coreRadius β N)) f T (B * likelihoodScale N) Z₀),
        likelihoodScale N + C₂ * (∫ u in (0:ℝ)..t,
          (likelihoodScale N + max 0 (General.likelihood (coreForce ζ (coreRadius β N)) f u Z₀))) <
          |∫ u in (0:ℝ)..t, scoreSumS (thc_A γ f) f (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z₀)|} ≤
      ENNReal.ofReal (Real.exp (-c₁ * likelihoodScale N))

end ChaosF

/-! ## ChaosF/Gen/Defs.lean -/

namespace ChaosF
open MeasureTheory Set RepulsiveChaos
open scoped ContDiff

/-- The bounds of a velocity field which the programme uses in place of those of the score (no gradient structure). -/
structure VelData (T pad C : ℝ) (s : ℝ → Phase → Pos) : Prop where
  cont : ContinuousOn (fun p : ℝ × Phase => s p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase))
  slice : ∀ t ∈ paddedWindow T pad, ContDiff ℝ 3 (s t)
  jets : ∀ t ∈ paddedWindow T pad, ∀ (z : Phase) (j : ℕ), j ≤ 3 → ‖iteratedFDeriv ℝ j (s t) z‖ ≤ C

/-- `s = grad_v h`.  No bound on `h` itself and none on `log f`; used only for the signed work on a fixed set. -/
structure PotData (T pad C : ℝ) (h : ℝ → Phase → ℝ) (s : ℝ → Phase → Pos) : Prop extends VelData T pad C s where
  grad : ∀ t ∈ paddedWindow T pad, ∀ z : Phase, s t z = gradient (fun v : Pos => h t (z.1, v)) z.2
  smooth : ∀ t ∈ paddedWindow T pad, ContDiff ℝ (⊤ : ℕ∞) (h t)
  time : ∀ i ≤ 2, ContDiffOn ℝ 1 (fun p : ℝ × Phase => iteratedFDeriv ℝ i (h p.1) p.2)
    (paddedWindow T pad ×ˢ (univ : Set Phase))
  free : ∀ t ∈ paddedWindow T pad, ∀ (x v : Pos),
    ‖deriv (fun τ : ℝ => fderiv ℝ (fun w : Pos => s (t + τ) (x + τ • v, w)) v) 0‖ ≤ C

end ChaosF

/-! ## ChaosF/Final/Proofs/WpoDefs.lean -/

namespace ChaosF
open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

/-- The main work bound of a potential, for the data of a class `Cls` (the input of `wpo_weak_of_potG`). -/
def WorkPotG (ζ : ℝ → ℝ) (β T pad : ℝ) (Cls : (ℝ → Phase → ℝ) → Prop) (Cs : ℝ) : Prop :=
  ∃ Cw C c : ℝ, 0 < Cw ∧ 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, Cls f →
    ∀ (h : ℝ → Phase → ℝ) (s : ℝ → Phase → Pos), PotData T pad Cs h s → ∀ N : ℕ, 2 ≤ N →
      (productLaw f 0 N) {Z₀ : Config N | ¬ ∀ t ∈ Icc 0 T,
          |∫ u in (0 : ℝ)..t, scoreSumS s f (coreForce ζ (coreRadius β N)) u (particleFlow ζ β u Z₀)| ≤
            Cw * likelihoodScale N} ≤ ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N))

end ChaosF

/-! ## ChaosF/Final/ExtrasDefs.lean -/

namespace ChaosF
open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

/-- The law of `Z_1(t)` (first marginal `g_N(t)`), as a measure on `Phase`. -/
noncomputable def firstMarginal {N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (hN : 0 < N) :
    Measure Phase :=
  (particleLaw (N := N) ζ β f t).map (fun Z : Config N => Z ⟨0, hN⟩)

/-- The law of `(Z_1(t), Z_2(t))` (two-particle marginal `F_N^{(2)}(t)`). -/
noncomputable def pairMarginal {N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (hN : 1 < N) :
    Measure (Phase × Phase) :=
  (particleLaw (N := N) ζ β f t).map (fun Z : Config N => (Z ⟨0, by omega⟩, Z ⟨1, hN⟩))

/-- `E_N(t,x) = ∫ K(x - y) rho_N(t,y) dy = ∫ K(x - x') dg_N(z')` with the UNCUT kernel `K` (`coulombKernel 1`). -/
noncomputable def fluxField {N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (hN : 0 < N) (x : Pos) : Pos :=
  ∫ z', CoulombCutoff.coulombKernel 1 (x - z'.1) ∂(firstMarginal (N := N) ζ β f t hN)

/-- The conclusion of `flux:eq` for `N ≥ 2`: there is `J : ℝ → Phase → Pos` (the flux `J_N(t)`), such that

1. for `t ∈ [0,T]`: `J t ∈ L^1`, the uncut kernel is integrable against `g_N(t)` at every `x` (so `E_N` is not junk), and
   `J_N` is the paper's field: for every bounded measurable `ψ`,
   `∫ ψ·J_N(t) = (1-q) ∫ ψ(z_1)·K_ε(x_1 - x_2) dF^{(2)}_N(t) - ∫ ψ(z)·E_N(t,x) dg_N(t)`;
2. the equation `(∂_t + v·∇_x + E_N·∇_v) g_N = -∇_v·J_N` in `𝒟'((0,T)×ℝ⁶)`: for every `C^∞` test `φ` with compact support in
   `(0,T)×ℝ⁶`, `∫_0^T ∫ Dφ dg_N dt + ∫_0^T ∫ ∇_vφ·J_N dz dt = 0`, with `Dφ = ∂_tφ + v·∇_xφ + E_N·∇_vφ`
   (`fderiv φ (t,z) (1,(v,E_N))`) and both time integrands integrable;
3. `∫_0^T ‖J_N(t)‖_1 dt ≤ C D`, `D = N^{-1/3}`;
4. `sup_{t ∈ [0,T]} ‖J_N(t)‖_1 ≤ C (D + p² M/N)`, `M = q/ε²`.
`‖·‖_1` is the `L^1(dz)` norm of the Euclidean norm of the vector (a constant changes only). -/
def FluxConclusion (ζ : ℝ → ℝ) (β T C : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) (hN : 2 ≤ N) : Prop :=
  ∃ J : ℝ → Phase → Pos,
    (∀ t ∈ Icc 0 T, Integrable (J t) volume ∧
      (∀ x : Pos, Integrable (fun z' : Phase => CoulombCutoff.coulombKernel 1 (x - z'.1))
        (firstMarginal (N := N) ζ β f t (by omega))) ∧
      ∀ ψ : Phase → Pos, Measurable ψ → (∃ B : ℝ, ∀ z, ‖ψ z‖ ≤ B) →
        ∫ z, inner ℝ (ψ z) (J t z) =
          (1 - (N : ℝ)⁻¹) * (∫ w, inner ℝ (ψ w.1) (coreForce ζ (coreRadius β N) (w.1.1 - w.2.1))
              ∂(pairMarginal (N := N) ζ β f t (by omega))) -
            ∫ z, inner ℝ (ψ z) (fluxField (N := N) ζ β f t (by omega) z.1) ∂(firstMarginal (N := N) ζ β f t (by omega))) ∧
    (∀ φ : ℝ × Phase → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T ×ˢ (univ : Set Phase) →
      IntegrableOn (fun t => ∫ z, fderiv ℝ φ (t, z) (1, (z.2, fluxField (N := N) ζ β f t (by omega) z.1))
          ∂(firstMarginal (N := N) ζ β f t (by omega))) (Ioo 0 T) ∧
      IntegrableOn (fun t => ∫ z, fderiv ℝ φ (t, z) (0, (0, J t z))) (Ioo 0 T) ∧
      (∫ t in Ioo 0 T, ∫ z, fderiv ℝ φ (t, z) (1, (z.2, fluxField (N := N) ζ β f t (by omega) z.1))
          ∂(firstMarginal (N := N) ζ β f t (by omega))) +
        (∫ t in Ioo 0 T, ∫ z, fderiv ℝ φ (t, z) (0, (0, J t z))) = 0) ∧
    (∫⁻ t in Icc 0 T, ∫⁻ z, ‖J t z‖₊ ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-(1 / 3 : ℝ)))) ∧
    (∀ t ∈ Icc 0 T, ∫⁻ z, ‖J t z‖₊ ≤
      ENNReal.ofReal (C * ((N : ℝ) ^ (-(1 / 3 : ℝ)) +
        likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2) / N)))

/-- `D_v² φ_t (x,v)` as a bilinear map. -/
noncomputable def velocityHessian (φ : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) :
    Pos [×2]→L[ℝ] ℝ :=
  iteratedFDeriv ℝ 2 (fun v : Pos => φ t (z.1, v)) z.2

/-- `D_0 φ = ∂_t φ + v·∇_x φ` at `(t,z)`. -/
noncomputable def timeTransport (φ : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (t, z) (1, (z.2, 0))

/-- The class of tests of `weak:result` with the bound `K`: on `(-pad, T+pad)`, `φ_t` has bounded continuous phase derivatives
through order four (including order zero), `φ`, `D_v²φ` have continuous time derivatives, `|D_0φ| ≤ K(1+|v|)` and
`|D_0 D_v²φ| ≤ K`. -/
structure WeakTest (T pad K : ℝ) (φ : ℝ → Phase → ℝ) : Prop where
  K_pos : 0 < K
  smooth_phase : ∀ t ∈ paddedWindow T pad, ContDiff ℝ 4 (φ t)
  bounded : ∀ t ∈ paddedWindow T pad, ∀ (z : Phase) (j : ℕ), j ≤ 4 → ‖iteratedFDeriv ℝ j (φ t) z‖ ≤ K
  time_C1 : ContDiffOn ℝ 1 (fun p : ℝ × Phase => φ p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase))
  hessian_time_C1 : ContDiffOn ℝ 1 (fun p : ℝ × Phase => velocityHessian φ p.1 p.2)
    (paddedWindow T pad ×ˢ (univ : Set Phase))
  D0_bound : ∀ t ∈ paddedWindow T pad, ∀ z : Phase, |timeTransport φ t z| ≤ K * (1 + ‖z.2‖)
  D0_hessian_bound : ∀ t ∈ paddedWindow T pad, ∀ z : Phase,
    ‖fderiv ℝ (fun p : ℝ × Phase => velocityHessian φ p.1 p.2) (t, z) (1, (z.2, 0))‖ ≤ K

/-- `⟨ν_N(t), h⟩ = q ∑_i h(Z_i) - ∫ h f_t`, `ν_N = μ_N - f_t`. -/
noncomputable def fluctuationPairing {N : ℕ} (f : ℝ → Phase → ℝ) (t : ℝ) (h : Phase → ℝ) (Z : Config N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, h (Z i) - ∫ z, h z * f t z

/-- `∇_v φ_t (x,v)`. -/
noncomputable def velocityGrad (φ : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : Pos :=
  gradient (fun v : Pos => φ t (z.1, v)) z.2

/-- `(K * J)(x) = ∫ K(x-y)·J(y) dy`. -/
noncomputable def kernelConvolution (J : Pos → Pos) (x : Pos) : ℝ :=
  ∫ y : Pos, inner ℝ (CoulombCutoff.coulombKernel 1 (x - y)) (J y)

/-- `J_{φ,t}(x) = ∫ f_t(x,v) ∇_vφ_t(x,v) dv`. -/
noncomputable def testCurrent (f φ : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : Pos :=
  ∫ v : Pos, f t (x, v) • velocityGrad φ t (x, v)

/-- `L_f φ = D_0φ + E_t·∇_vφ - K * J_{φ,t}` (L11575-11582). -/
noncomputable def linearisedGenerator (f φ : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  timeTransport φ t z + inner ℝ (E f t z.1) (velocityGrad φ t z) - kernelConvolution (testCurrent f φ t) z.1

/-- The good event of `weak:result` for the trajectory of `Z_0`. -/
def WeakGood {N : ℕ} (ζ : ℝ → ℝ) (β T C : ℝ) (f φ : ℝ → Phase → ℝ) (Z₀ : Config N) : Prop :=
  ∀ t ∈ Icc 0 T,
    |fluctuationPairing f t (φ t) (particleFlow ζ β t Z₀) - fluctuationPairing f 0 (φ 0) Z₀ -
      ∫ u in (0 : ℝ)..t, fluctuationPairing f u (linearisedGenerator f φ u) (particleFlow ζ β u Z₀)| ≤
    C * likelihoodScale N / N

end ChaosF

/-! ## ChaosF/Setting/General.lean -/

namespace ChaosF
namespace General
open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

/-- `F_N(t)`. -/
noncomputable def particleLaw {N : ℕ} (K : Pos → Pos) (f : ℝ → Phase → ℝ) (t : ℝ) : Measure (Config N) :=
  (productLaw f 0 N).map (flow K t)

/-- The law of `Z_1(t)`. -/
noncomputable def firstMarginal {N : ℕ} (K : Pos → Pos) (f : ℝ → Phase → ℝ) (t : ℝ) (hN : 0 < N) : Measure Phase :=
  (particleLaw (N := N) K f t).map (fun Z : Config N => Z ⟨0, hN⟩)

/-- The law of `(Z_1(t), Z_2(t))`. -/
noncomputable def pairMarginal {N : ℕ} (K : Pos → Pos) (f : ℝ → Phase → ℝ) (t : ℝ) (hN : 1 < N) :
    Measure (Phase × Phase) :=
  (particleLaw (N := N) K f t).map (fun Z : Config N => (Z ⟨0, by omega⟩, Z ⟨1, hN⟩))

/-- `E_N` with the UNCUT kernel. -/
noncomputable def fluxField {N : ℕ} (K : Pos → Pos) (f : ℝ → Phase → ℝ) (t : ℝ) (hN : 0 < N) (x : Pos) : Pos :=
  ∫ z', CoulombCutoff.coulombKernel 1 (x - z'.1) ∂(firstMarginal (N := N) K f t hN)

/-- `J` is the flux `J_N` on `[0,T]` (clause 1 of `FluxConclusion`): it determines `J t` almost everywhere, for each `t`. -/
def IsFlux (K : Pos → Pos) (T : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) (hN : 2 ≤ N) (J : ℝ → Phase → Pos) : Prop :=
  ∀ t ∈ Icc 0 T, Integrable (J t) volume ∧
      (∀ x : Pos, Integrable (fun z' : Phase => CoulombCutoff.coulombKernel 1 (x - z'.1))
        (firstMarginal (N := N) K f t (by omega))) ∧
      ∀ ψ : Phase → Pos, Measurable ψ → (∃ B : ℝ, ∀ z, ‖ψ z‖ ≤ B) →
        ∫ z, inner ℝ (ψ z) (J t z) =
          (1 - (N : ℝ)⁻¹) * (∫ w, inner ℝ (ψ w.1) (K (w.1.1 - w.2.1)) ∂(pairMarginal (N := N) K f t (by omega))) -
            ∫ z, inner ℝ (ψ z) (fluxField (N := N) K f t (by omega) z.1) ∂(firstMarginal (N := N) K f t (by omega))

end General
end ChaosF

/-! ## ChaosF/Final/Proofs/ThgB.lean -/

namespace ChaosF.Proofs
open MeasureTheory InformationTheory Set
open scoped ENNReal

/-- Verbatim copy of `SignedFluxConclusion` (Further.lean, L95). -/
def thg_SignedFluxConclusion (ζ : ℝ → ℝ) (β T C : ℝ) (f φ : ℝ → Phase → ℝ) (N : ℕ) (hN : 2 ≤ N) : Prop :=
  ∀ J : ℝ → Phase → Pos, General.IsFlux (coreForce ζ (coreRadius β N)) T f N hN J → ∀ t ∈ Icc 0 T,
    IntegrableOn (fun u => ∫ z, inner ℝ (J u z) (velocityGrad φ u z)) (Icc 0 t) ∧
    |∫ u in Icc 0 t, ∫ z, inner ℝ (J u z) (velocityGrad φ u z)| ≤ C * likelihoodScale N ^ 2 / N

end ChaosF.Proofs

/-! ## ChaosF/Final/Proofs/AdjDefs.lean -/

namespace ChaosF.Proofs
open MeasureTheory Set Filter Topology RepulsiveChaos
open scoped ContDiff

/-- Copy of `ChaosF.ExtraRegularity`. -/
def adj_ExtraRegularity (T pad : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t ∈ paddedWindow T pad, ∀ (z : Phase) (j : ℕ), j ≤ 5 →
    ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖))) ∧
  ∃ C : ℝ, ∀ t ∈ paddedWindow T pad, ∀ (x : Pos) (j : ℕ), j ≤ 4 →
    ‖iteratedFDeriv ℝ j (RepulsiveChaos.E f t) x‖ ≤ C

/-- Copy of `ChaosF.CbFour`: `C_b^4(ℝ⁶)`. -/
def adj_CbFour (ψ : Phase → ℝ) : Prop :=
  ContDiff ℝ 4 ψ ∧ ∃ K : ℝ, ∀ (z : Phase) (j : ℕ), j ≤ 4 → ‖iteratedFDeriv ℝ j ψ z‖ ≤ K

/-- Copy of `ChaosF.velocityHessian`: `D_v² φ_t (x,v)` as a bilinear map. -/
noncomputable def adj_velocityHessian (φ : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) :
    Pos [×2]→L[ℝ] ℝ :=
  iteratedFDeriv ℝ 2 (fun v : Pos => φ t (z.1, v)) z.2

/-- Copy of `ChaosF.timeTransport`: `D_0 φ = ∂_t φ + v·∇_x φ` at `(t,z)`. -/
noncomputable def adj_timeTransport (φ : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (t, z) (1, (z.2, 0))

/-- Copy of `ChaosF.WeakTest`: the class of tests with bound `K`. -/
structure adj_WeakTest (T pad K : ℝ) (φ : ℝ → Phase → ℝ) : Prop where
  K_pos : 0 < K
  smooth_phase : ∀ t ∈ paddedWindow T pad, ContDiff ℝ 4 (φ t)
  bounded : ∀ t ∈ paddedWindow T pad, ∀ (z : Phase) (j : ℕ), j ≤ 4 → ‖iteratedFDeriv ℝ j (φ t) z‖ ≤ K
  time_C1 : ContDiffOn ℝ 1 (fun p : ℝ × Phase => φ p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase))
  hessian_time_C1 : ContDiffOn ℝ 1 (fun p : ℝ × Phase => adj_velocityHessian φ p.1 p.2)
    (paddedWindow T pad ×ˢ (univ : Set Phase))
  D0_bound : ∀ t ∈ paddedWindow T pad, ∀ z : Phase, |adj_timeTransport φ t z| ≤ K * (1 + ‖z.2‖)
  D0_hessian_bound : ∀ t ∈ paddedWindow T pad, ∀ z : Phase,
    ‖fderiv ℝ (fun p : ℝ × Phase => adj_velocityHessian φ p.1 p.2) (t, z) (1, (z.2, 0))‖ ≤ K

/-- Copy of `ChaosF.velocityGrad`: `∇_v φ_t (x,v)`. -/
noncomputable def adj_velocityGrad (φ : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : Pos :=
  gradient (fun v : Pos => φ t (z.1, v)) z.2

/-- Copy of `ChaosF.kernelConvolution`: `(K * J)(x) = ∫ K(x-y)·J(y) dy`. -/
noncomputable def adj_kernelConvolution (J : Pos → Pos) (x : Pos) : ℝ :=
  ∫ y : Pos, inner ℝ (CoulombCutoff.coulombKernel 1 (x - y)) (J y)

/-- Copy of `ChaosF.testCurrent`: `J_{φ,t}(x) = ∫ f_t(x,v) ∇_vφ_t(x,v) dv`. -/
noncomputable def adj_testCurrent (f φ : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : Pos :=
  ∫ v : Pos, f t (x, v) • adj_velocityGrad φ t (x, v)

/-- Copy of `ChaosF.linearisedGenerator`: `L_f φ = D_0φ + E_t·∇_vφ - K * J_{φ,t}`. -/
noncomputable def adj_linearisedGenerator (f φ : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  adj_timeTransport φ t z + inner ℝ (RepulsiveChaos.E f t z.1) (adj_velocityGrad φ t z) -
    adj_kernelConvolution (adj_testCurrent f φ t) z.1

/-- Copy of `ChaosF.AdjointSolution`: `φ_τ = ψ`, `φ` in the class `WeakTest` on a padded window of width `pad' ≤ pad`, and
`L_f φ = 0` there. -/
def adj_AdjointSolution (T pad : ℝ) (f : ℝ → Phase → ℝ) (τ : ℝ) (ψ : Phase → ℝ) (φ : ℝ → Phase → ℝ) : Prop :=
  φ τ = ψ ∧ ∃ pad' K : ℝ, 0 < pad' ∧ pad' ≤ pad ∧ adj_WeakTest T pad' K φ ∧
    ∀ t ∈ paddedWindow T pad', ∀ z, adj_linearisedGenerator f φ t z = 0

end ChaosF.Proofs

/-! ## ChaosF/Final/Proofs/CltTop.lean -/

namespace ChaosF.Proofs
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

/-- Copy of `ChaosF.limitCovariance`: `Σ_ij = Cov_{f_0}(φ^i_0, φ^j_0)`. -/
noncomputable def clt_limitCovariance {n : ℕ} (f : ℝ → Phase → ℝ) (φ : Fin n → ℝ → Phase → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (∫ z, φ i 0 z * φ j 0 z * f 0 z) - (∫ z, φ i 0 z * f 0 z) * ∫ z, φ j 0 z * f 0 z

/-- Copy of `ChaosF.fluctuationPairing`: `⟨ν_N(t), h⟩ = (1/N) ∑ h(Z_i) - ∫ h f_t`. -/
noncomputable def clt_fluctuationPairing {N : ℕ} (f : ℝ → Phase → ℝ) (t : ℝ) (h : Phase → ℝ) (Z : Config N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, h (Z i) - ∫ z, h z * f t z

/-- Copy of `ChaosF.fluctuationVector`: `(√N ⟨ν_N(τ_j), ψ^j⟩)_j`. -/
noncomputable def clt_fluctuationVector {n N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (τ : Fin n → ℝ)
    (ψ : Fin n → Phase → ℝ) (Z₀ : Config N) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j => Real.sqrt N * clt_fluctuationPairing f (τ j) (ψ j) (particleFlow ζ β (τ j) Z₀)

/-- Copy of `ChaosF.CltConclusion` (the conclusion of `weak:clt`). -/
def clt_Conclusion (ζ : ℝ → ℝ) (β T pad : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  ∀ (n : ℕ) (τ : Fin n → ℝ) (ψ : Fin n → Phase → ℝ), (∀ j, τ j ∈ Icc 0 T) → (∀ j, adj_CbFour (ψ j)) →
    ∃ φ : Fin n → ℝ → Phase → ℝ, (∀ j, adj_AdjointSolution T pad f (τ j) (ψ j) (φ j)) ∧
      (∀ j, ∀ φ' : ℝ → Phase → ℝ, adj_AdjointSolution T pad f (τ j) (ψ j) φ' → ∀ t ∈ Icc 0 T, φ' t = φ j t) ∧
      (clt_limitCovariance f φ).PosSemidef ∧
      (∀ N : ℕ, 2 ≤ N → AEMeasurable (clt_fluctuationVector (N := N) ζ β f τ ψ) (productLaw f 0 N)) ∧
      ∀ h : BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ,
        Tendsto (fun N : ℕ => ∫ Z₀, h (clt_fluctuationVector (N := N) ζ β f τ ψ Z₀) ∂(productLaw f 0 N)) atTop
          (𝓝 (∫ y, h y ∂(multivariateGaussian 0 (clt_limitCovariance f φ))))

end ChaosF.Proofs

/-! ## ChaosF/Final/Statement.lean -/

namespace ChaosF
open MeasureTheory InformationTheory Set Filter
open scoped ENNReal Topology

open ChaosF.Proofs in
/-- Coulomb-739.tex L11717-11733 (Corollary `I:thermal`, with Remark `rem:tail` at L163-173). The thermal forms of the statements, as one conjunction: under the thermal condition the work bounds, the main conclusions, the trajectory bound, the flux, the weak observables, the signed flux and the central limit theorem all hold. -/
theorem thermal_all (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (γ T pad C₀ c₀ K₀ : ℝ)
    (hγ : 0 < γ) (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hK₀ : 0 < K₀) :
    ThcWork ζ γ T pad C₀ c₀ ∧
    (∀ p : ℝ, 0 < p → p ≤ pad → ∀ Cs : ℝ, 0 < Cs →
      WorkPotG ζ β T p (fun f => ThermalData γ T p C₀ c₀ f) Cs) ∧
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C₀ c₀ f →
      ∀ N : ℕ, 2 ≤ N → MainConclusion ζ β T C c f N ∧ TrajectoryConclusion ζ β T pad C c f N) ∧
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C₀ c₀ f → ∀ (N : ℕ) (hN2 : 2 ≤ N),
      FluxConclusion ζ β T C f N hN2 ∧ ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K₀ φ →
        (productLaw f 0 N) {Z₀ : Config N | ¬ WeakGood ζ β T C f φ Z₀} ≤
          ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) ∧
        thg_SignedFluxConclusion ζ β T C f φ N hN2) ∧
    (∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C₀ c₀ f → adj_ExtraRegularity T pad f →
      clt_Conclusion ζ β T pad f) := by
  sorry

end ChaosF

/-! ## ChaosF/Final/Extras.lean -/

namespace ChaosF
open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

/-- Coulomb-739.tex L11504-11517 (`flux:eq`, proof L11518-11575). For every datum and every `N ≥ 2` the flux correction `J_N` of the first marginal exists as an `L¹` field, satisfies the flux equation in distributions, and obeys the `L¹` bounds of the paper. -/
theorem main_flux (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ (N : ℕ) (hN : 2 ≤ N), FluxConclusion ζ β T C f N hN := by
  sorry

end ChaosF

/-! ## ChaosF/Final/ExtrasDefs.lean -/

namespace ChaosF
open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

/-- Pairs `i < j` in the core `r_ij ≤ ε`, with a summand `s i j`. -/
noncomputable def coreSum {N : ℕ} (β : ℝ) (Z : Config N) (s : Fin N → Fin N → ℝ) : ℝ := by
  classical
  exact ∑ ij ∈ Finset.univ.filter (fun ij : Fin N × Fin N =>
      ij.1 < ij.2 ∧ ‖(Z ij.1).1 - (Z ij.2).1‖ ≤ coreRadius β N), s ij.1 ij.2

/-- `F_ij = q |K_eps(x_ij)|`, the magnitude of the pair acceleration (L699). -/
noncomputable def pairForce (ζ : ℝ → ℝ) (β : ℝ) {N : ℕ} (Z : Config N) (i j : Fin N) : ℝ :=
  (N : ℝ)⁻¹ * ‖coreForce ζ (coreRadius β N) ((Z i).1 - (Z j).1)‖

/-- `omega_ij = min(1, r_ij + |w_ij|)`. -/
noncomputable def pairWeight {N : ℕ} (Z : Config N) (i j : Fin N) : ℝ :=
  min 1 (‖(Z i).1 - (Z j).1‖ + ‖(Z i).2 - (Z j).2‖)

/-- `n_ij = x_ij / r_ij` (`0` if `x_ij = 0`, never used: the integrand is bounded there). -/
noncomputable def pairNormal {N : ℕ} (Z : Config N) (i j : Fin N) : Pos :=
  ‖(Z i).1 - (Z j).1‖⁻¹ • ((Z i).1 - (Z j).1)

/-- The good event of `corework:bound` for the trajectory of `Z_0`: the displayed bound and its consequence for the tests
`A` (measurable in `(t,z)`, `‖A_t‖_∞ + Lip(A_t) ≤ 1`: `∃ a L`, `a + L ≤ 1`, `‖A t z‖ ≤ a`, `A t` is `L`-Lipschitz). -/
def CoreWorkGood {N : ℕ} (ζ : ℝ → ℝ) (β T C : ℝ) (Z₀ : Config N) : Prop :=
  (ENNReal.ofReal (N : ℝ)⁻¹ * ∫⁻ t in Icc 0 T, ENNReal.ofReal
      (coreSum β (particleFlow ζ β t Z₀) (fun i j =>
        pairForce ζ β (particleFlow ζ β t Z₀) i j * pairWeight (particleFlow ζ β t Z₀) i j)) ≤
      ENNReal.ofReal (C * coreRadius β N)) ∧
  ∀ A : ℝ → Phase → Pos, Measurable (fun p : ℝ × Phase => A p.1 p.2) →
    (∀ t, ∃ a L : ℝ, 0 ≤ a ∧ 0 ≤ L ∧ a + L ≤ 1 ∧ (∀ z, ‖A t z‖ ≤ a) ∧ ∀ z z', ‖A t z - A t z'‖ ≤ L * dist z z') →
    ∀ t ∈ Icc 0 T,
      |(N : ℝ)⁻¹ * ∫ u in (0 : ℝ)..t, coreSum β (particleFlow ζ β u Z₀) (fun i j =>
          pairForce ζ β (particleFlow ζ β u Z₀) i j *
            inner ℝ (pairNormal (particleFlow ζ β u Z₀) i j)
              (A u (particleFlow ζ β u Z₀ i) - A u (particleFlow ζ β u Z₀ j)))| ≤ C * coreRadius β N

end ChaosF

/-! ## ChaosF/Final/Extras.lean -/

namespace ChaosF
open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

/-- Coulomb-739.tex L11466-11485 (`corework:bound`, label L11471). Outside an event of probability at most `C e^{-cp}` the work done by the pairs within the core radius is at most `C ε`, uniformly in time and for every admissible vector test. -/
theorem main_core_work (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ N : ℕ, 2 ≤ N →
        (productLaw f 0 N) {Z₀ : Config N | ¬ CoreWorkGood ζ β T C Z₀} ≤
          ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) := by
  sorry

/-- Coulomb-739.tex L11583-11600 (Corollary `weak:result`). For every weak test `φ` in the class `WeakTest` with bound `K`, outside an event of probability at most `C e^{-cp}` the weak observables of the empirical measure satisfy the bound `C p / N` for all `t ≤ T`. -/
theorem main_weak (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ K : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hK : 0 < K) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K φ → ∀ N : ℕ, 2 ≤ N →
        (productLaw f 0 N) {Z₀ : Config N | ¬ WeakGood ζ β T C f φ Z₀} ≤
          ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) := by
  sorry

end ChaosF

/-! ## ChaosF/Final/Further.lean -/

namespace ChaosF
open MeasureTheory InformationTheory Set Filter ProbabilityTheory
open scoped ENNReal ContDiff Topology

/-- `exp(-√(1+|x|²+|v|²))` (not normalised). -/
noncomputable def exampleWeight (z : Phase) : ℝ := Real.exp (-Real.sqrt (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))

/-- Coulomb-739.tex L154-161 (the example of the introduction). The solution issued from the normalised initial density proportional to `exp(-√(1+|x|²+|v|²))` is a datum of the theorem, and it is not stationary. -/
theorem main_example : ∃ (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ), ChaosData T pad C₀ c₀ f ∧
    (∀ z, f 0 z = (∫ w, exampleWeight w)⁻¹ * exampleWeight z) ∧ ∃ t ∈ Icc 0 T, ∃ z, f t z ≠ f 0 z := by
  sorry

/-- Coulomb-739.tex L186-189. The probability that a prescribed particle comes within the core radius `ε` of another particle during `[0,T]` is at most `C N ε²`. -/
theorem main_tagged_core (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f → ∀ N : ℕ, 2 ≤ N → ∀ i : Fin N,
      (productLaw f 0 N) {Z : Config N | ∃ j, j ≠ i ∧ ∃ t ∈ Icc 0 T,
        ‖(particleFlow ζ β t Z i).1 - (particleFlow ζ β t Z j).1‖ ≤ coreRadius β N} ≤
      ENNReal.ofReal (C * N * coreRadius β N ^ 2) := by
  sorry

/-- `K` is a smooth radial repulsive force, linear near the origin, equal to `K_ε` for `|x| ≥ r_N = exp(-p²)`, `|K| ≤ C₁ ε^{-2}`. -/
structure SmoothCore (ζ : ℝ → ℝ) (β C₁ : ℝ) (N : ℕ) (K : Pos → Pos) : Prop where
  smooth : ContDiff ℝ ∞ K
  radial : ∃ k : ℝ → ℝ, (∀ r, 0 ≤ k r) ∧ ∀ x, K x = k ‖x‖ • x
  linear : ∃ δ l : ℝ, 0 < δ ∧ ∀ x : Pos, ‖x‖ ≤ δ → K x = l • x
  eq_core : ∀ x : Pos, Real.exp (-likelihoodScale N ^ 2) ≤ ‖x‖ → K x = coreForce ζ (coreRadius β N) x
  bounded : ∀ x : Pos, ‖K x‖ ≤ C₁ * coreRadius β N ^ (-2 : ℝ)

end ChaosF

/-! ## ChaosF/Setting/General.lean -/

namespace ChaosF
namespace General
open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

/-- `F_N(t)` is a probability measure with the density version `particleDensity`, constant along the flow. -/
def DensityVersion (K : Pos → Pos) (f : ℝ → Phase → ℝ) (N : ℕ) : Prop :=
  Measurable (fun p : ℝ × Config N => particleDensity K f p.1 p.2) ∧
  (∀ t, IsProbabilityMeasure (particleLaw (N := N) K f t)) ∧
  (∀ t, particleLaw (N := N) K f t =
    volume.withDensity (fun Z => ENNReal.ofReal (particleDensity K f t Z))) ∧
  (∀ t (Z : Config N), Z ∈ goodInitial K → particleDensity K f t (flow K t Z) = ∏ i, f 0 (Z i))

/-- The three claims of Theorem `I:result` for the force `K` (same constants `C, c`, same `p`). -/
def MainConclusion (K : Pos → Pos) (T C c : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) : Prop :=
  DensityVersion K f N ∧
  (productLaw f 0 N) {Z : Config N | ∃ t ∈ Icc 0 T, C * likelihoodScale N < |likelihood K f t Z|} ≤
    ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) ∧
  (∀ t ∈ Icc 0 T,
    klDiv (particleLaw (N := N) K f t) (productLaw f t N) ≤ ENNReal.ofReal (C * likelihoodScale N)) ∧
  ∀ (m : ℕ) (hm₁ : 1 ≤ m) (hm : m ≤ N), ∀ t ∈ Icc 0 T,
    tvDist (marginal (particleLaw (N := N) K f t) m hm) (productLaw f t m) / 2 ≤
      C * Real.sqrt ((m : ℝ) * likelihoodScale N / N)

/-- The unordered pairs which come within `r` on `[0,T]`. -/
noncomputable def encounterPairs {N : ℕ} (K : Pos → Pos) (T r : ℝ) (Z : Config N) : Finset (Fin N × Fin N) := by
  classical
  exact Finset.univ.filter fun ij : Fin N × Fin N =>
    ij.1 < ij.2 ∧ ∃ t ∈ Icc 0 T, ‖(flow K t Z ij.1).1 - (flow K t Z ij.2).1‖ ≤ r

/-- The good event of `paths:results` for the force `K` (`ε = N^{-β}` in the count). -/
def TrajectoryGood {N : ℕ} (K : Pos → Pos) (β T C : ℝ) (φ : ℝ → ℝ → Phase → Phase) (Z : Config N) : Prop :=
  (∃ s : Fin N → ℝ, (∀ i, ∀ t ∈ Icc 0 T, ‖flow K t Z i - φ t 0 (Z i)‖ ≤ s i) ∧
      (N : ℝ)⁻¹ * ∑ i, s i ≤ C * (N : ℝ) ^ (-(1 / 3 : ℝ))) ∧
  ∀ r : ℝ, 0 ≤ r → ((encounterPairs K T r Z).card : ℝ) ≤ C * (N : ℝ) ^ 2 * (max r (coreRadius β N)) ^ 2

def TrajectoryConclusion (K : Pos → Pos) (β T pad C c : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) : Prop :=
  ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
    (productLaw f 0 N) {Z : Config N | ¬ TrajectoryGood K β T C φ Z} ≤
      ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N))

/-- `flux:eq` for the force `K`. -/
def FluxConclusion (K : Pos → Pos) (β T C : ℝ) (f : ℝ → Phase → ℝ) (N : ℕ) (hN : 2 ≤ N) : Prop :=
  ∃ J : ℝ → Phase → Pos,
    IsFlux K T f N hN J ∧
    (∀ φ : ℝ × Phase → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T ×ˢ (univ : Set Phase) →
      IntegrableOn (fun t => ∫ z, fderiv ℝ φ (t, z) (1, (z.2, fluxField (N := N) K f t (by omega) z.1))
          ∂(firstMarginal (N := N) K f t (by omega))) (Ioo 0 T) ∧
      IntegrableOn (fun t => ∫ z, fderiv ℝ φ (t, z) (0, (0, J t z))) (Ioo 0 T) ∧
      (∫ t in Ioo 0 T, ∫ z, fderiv ℝ φ (t, z) (1, (z.2, fluxField (N := N) K f t (by omega) z.1))
          ∂(firstMarginal (N := N) K f t (by omega))) +
        (∫ t in Ioo 0 T, ∫ z, fderiv ℝ φ (t, z) (0, (0, J t z))) = 0) ∧
    (∫⁻ t in Icc 0 T, ∫⁻ z, ‖J t z‖₊ ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-(1 / 3 : ℝ)))) ∧
    (∀ t ∈ Icc 0 T, ∫⁻ z, ‖J t z‖₊ ≤
      ENNReal.ofReal (C * ((N : ℝ) ^ (-(1 / 3 : ℝ)) +
        likelihoodScale N ^ 2 * ((N : ℝ)⁻¹ / coreRadius β N ^ 2) / N)))

/-- The good event of `weak:result` for the force `K`. -/
def WeakGood {N : ℕ} (K : Pos → Pos) (T C : ℝ) (f φ : ℝ → Phase → ℝ) (Z₀ : Config N) : Prop :=
  ∀ t ∈ Icc 0 T,
    |fluctuationPairing f t (φ t) (flow K t Z₀) - fluctuationPairing f 0 (φ 0) Z₀ -
      ∫ u in (0 : ℝ)..t, fluctuationPairing f u (linearisedGenerator f φ u) (flow K u Z₀)| ≤
    C * likelihoodScale N / N

end General
end ChaosF

/-! ## ChaosF/Final/Further.lean -/

namespace ChaosF
open MeasureTheory InformationTheory Set Filter ProbabilityTheory
open scoped ENNReal ContDiff Topology

/-- Coulomb-739.tex L208-231 (smooth cores). For every smooth radial repulsive force `K`, linear near the origin, equal to the core force for `|x| ≥ exp(-p²)` and bounded by `C₁ ε^{-2}`, the likelihood, entropy, total variation, trajectory, flux and weak conclusions hold with constants depending also on `C₁` and `K₀`. -/
theorem main_smooth_core (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ C₁ K₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hC₁ : 1 ≤ C₁) (hK₀ : 0 < K₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ (N : ℕ) (hN : 2 ≤ N) (K : Pos → Pos), SmoothCore ζ β C₁ N K →
        General.MainConclusion K T C c f N ∧ General.TrajectoryConclusion K β T pad C c f N ∧
        General.FluxConclusion K β T C f N hN ∧
        ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K₀ φ →
          (productLaw f 0 N) {Z₀ : Config N | ¬ General.WeakGood K T C f φ Z₀} ≤
            ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) := by
  sorry

/-- `sup_{t ≤ T} |∫_0^t ∫ J_N(u)·∇_vφ_u dz du| ≤ C p²/N` for the flux `J_N` (any version `J`: `General.IsFlux` determines it a.e.). -/
def SignedFluxConclusion (ζ : ℝ → ℝ) (β T C : ℝ) (f φ : ℝ → Phase → ℝ) (N : ℕ) (hN : 2 ≤ N) : Prop :=
  ∀ J : ℝ → Phase → Pos, General.IsFlux (coreForce ζ (coreRadius β N)) T f N hN J → ∀ t ∈ Icc 0 T,
    IntegrableOn (fun u => ∫ z, inner ℝ (J u z) (velocityGrad φ u z)) (Icc 0 t) ∧
    |∫ u in Icc 0 t, ∫ z, inner ℝ (J u z) (velocityGrad φ u z)| ≤ C * likelihoodScale N ^ 2 / N

/-- Coulomb-739.tex L11641-11667 (signed effect of the flux). For every weak test `φ` and every flux `J` of the first marginal, the time integral of `∫ J · ∇_v φ` is bounded by `C p² / N`, uniformly in `t ≤ T`. -/
theorem main_signed_flux (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ K₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hK₀ : 0 < K₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K₀ φ → ∀ (N : ℕ) (hN : 2 ≤ N), SignedFluxConclusion ζ β T C f φ N hN := by
  sorry

/-- The additional regularity of `weak:clt`: exponential bounds on the phase derivatives of `f` through order five, bounded spatial derivatives of
`E` through order four, on the padded window. -/
def ExtraRegularity (T pad : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t ∈ paddedWindow T pad, ∀ (z : Phase) (j : ℕ), j ≤ 5 →
    ‖iteratedFDeriv ℝ j (f t) z‖ ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖))) ∧
  ∃ C : ℝ, ∀ t ∈ paddedWindow T pad, ∀ (x : Pos) (j : ℕ), j ≤ 4 → ‖iteratedFDeriv ℝ j (E f t) x‖ ≤ C

/-- `C_b^4(ℝ⁶)`. -/
def CbFour (ψ : Phase → ℝ) : Prop :=
  ContDiff ℝ 4 ψ ∧ ∃ K : ℝ, ∀ (z : Phase) (j : ℕ), j ≤ 4 → ‖iteratedFDeriv ℝ j ψ z‖ ≤ K

/-- `φ` is a solution of the adjoint equation `L_f φ = 0`, `φ_τ = ψ`, in the class of tests, on a (possibly smaller) padded window. -/
def AdjointSolution (T pad : ℝ) (f : ℝ → Phase → ℝ) (τ : ℝ) (ψ : Phase → ℝ) (φ : ℝ → Phase → ℝ) : Prop :=
  φ τ = ψ ∧ ∃ pad' K : ℝ, 0 < pad' ∧ pad' ≤ pad ∧ WeakTest T pad' K φ ∧
    ∀ t ∈ paddedWindow T pad', ∀ z, linearisedGenerator f φ t z = 0

/-- `Σ_ij = Cov_{f_0}(φ^i_0, φ^j_0)`. -/
noncomputable def limitCovariance {n : ℕ} (f : ℝ → Phase → ℝ) (φ : Fin n → ℝ → Phase → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (∫ z, φ i 0 z * φ j 0 z * f 0 z) - (∫ z, φ i 0 z * f 0 z) * ∫ z, φ j 0 z * f 0 z

/-- `(√N ⟨ν_N(t_j), ψ^j⟩)_j`. -/
noncomputable def fluctuationVector {n N : ℕ} (ζ : ℝ → ℝ) (β : ℝ) (f : ℝ → Phase → ℝ) (τ : Fin n → ℝ)
    (ψ : Fin n → Phase → ℝ) (Z₀ : Config N) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j => Real.sqrt N * fluctuationPairing f (τ j) (ψ j) (particleFlow ζ β (τ j) Z₀)

/-- The conclusion of `weak:clt`: the adjoint solutions exist and are unique on `[0,T]`, `Σ` is a covariance matrix, and the fluctuations
converge in law to `𝒩(0, Σ)` (the maps are a.e. measurable and `∫ h(…) → ∫ h d𝒩(0,Σ)` for every bounded continuous `h`). -/
def CltConclusion (ζ : ℝ → ℝ) (β T pad : ℝ) (f : ℝ → Phase → ℝ) : Prop :=
  ∀ (n : ℕ) (τ : Fin n → ℝ) (ψ : Fin n → Phase → ℝ), (∀ j, τ j ∈ Icc 0 T) → (∀ j, CbFour (ψ j)) →
    ∃ φ : Fin n → ℝ → Phase → ℝ, (∀ j, AdjointSolution T pad f (τ j) (ψ j) (φ j)) ∧
      (∀ j, ∀ φ' : ℝ → Phase → ℝ, AdjointSolution T pad f (τ j) (ψ j) φ' → ∀ t ∈ Icc 0 T, φ' t = φ j t) ∧
      (limitCovariance f φ).PosSemidef ∧
      (∀ N : ℕ, 2 ≤ N → AEMeasurable (fluctuationVector (N := N) ζ β f τ ψ) (productLaw f 0 N)) ∧
      ∀ h : BoundedContinuousFunction (EuclideanSpace ℝ (Fin n)) ℝ,
        Tendsto (fun N : ℕ => ∫ Z₀, h (fluctuationVector (N := N) ζ β f τ ψ Z₀) ∂(productLaw f 0 N)) atTop
          (𝓝 (∫ y, h y ∂(multivariateGaussian 0 (limitCovariance f φ))))

/-- Coulomb-739.tex L11669-11684 (Corollary `weak:clt`). Under the additional regularity the adjoint solutions exist and are unique, the limit covariance is positive semidefinite, and the fluctuations `√N ⟨ν_N(t_j), ψ^j⟩` converge in law to the centred Gaussian with that covariance. -/
theorem main_clt (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (f : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f) (hf' : ExtraRegularity T pad f) : CltConclusion ζ β T pad f := by
  sorry

/-- Coulomb-739.tex L11717-11733 (Corollary `I:thermal`). Under the thermal condition the flux, the weak observables and the signed flux hold, with constants depending also on `γ`. -/
theorem main_thermal_further (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (γ T pad C₀ c₀ K₀ : ℝ)
    (hγ : 0 < γ) (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hK₀ : 0 < K₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C₀ c₀ f → ∀ (N : ℕ) (hN : 2 ≤ N),
      FluxConclusion ζ β T C f N hN ∧ ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K₀ φ →
        (productLaw f 0 N) {Z₀ : Config N | ¬ WeakGood ζ β T C f φ Z₀} ≤
          ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) ∧
        SignedFluxConclusion ζ β T C f φ N hN := by
  sorry

/-- Coulomb-739.tex L11717-11733 (Corollary `I:thermal`). Under the thermal condition and the additional regularity, the central limit theorem for the fluctuations holds. -/
theorem main_thermal_clt (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (γ T pad C₀ c₀ : ℝ) (hγ : 0 < γ)
    (f : ℝ → Phase → ℝ) (hf : ThermalData γ T pad C₀ c₀ f) (hf' : ExtraRegularity T pad f) : CltConclusion ζ β T pad f := by
  sorry

/-- `exp(-√(1+|x|²) - γ|v|²/2 + ψ(x,v))` (not normalised). -/
noncomputable def thermalWeight (γ : ℝ) (ψ : Phase → ℝ) (z : Phase) : ℝ :=
  Real.exp (-Real.sqrt (1 + ‖z.1‖ ^ 2) - γ * ‖z.2‖ ^ 2 / 2 + ψ z)

/-- Coulomb-739.tex L11717-11733 (Corollary `I:thermal`, the example). For every `γ > 0` and every smooth `ψ` with bounded derivatives, the density proportional to `exp(-√(1+|x|²) - γ|v|²/2 + ψ)` is the initial datum of a solution which satisfies the thermal condition. -/
theorem main_thermal_example (γ : ℝ) (hγ : 0 < γ) (ψ : Phase → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψ' : ∀ j : ℕ, ∃ B : ℝ, ∀ z, ‖iteratedFDeriv ℝ j ψ z‖ ≤ B) :
    ∃ (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ), ThermalData γ T pad C₀ c₀ f ∧
      ∀ z, f 0 z = (∫ w, thermalWeight γ ψ w)⁻¹ * thermalWeight γ ψ z := by
  sorry

end ChaosF

/-! ## ChaosF/Setting/General.lean -/

namespace ChaosF
namespace General
open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

/-- The forces for which the flow is defined almost everywhere (L391-408 for the core; L13207 for Coulomb): radial, repulsive, bounded
away from the origin, Lipschitz away from the origin.  No condition at the origin. -/
structure FlowKernel (K : Pos → Pos) : Prop where
  radial : ∃ k : ℝ → ℝ, (∀ r, 0 ≤ k r) ∧ ∀ x, K x = k ‖x‖ • x
  bounded_away : ∀ η : ℝ, 0 < η → ∃ B : ℝ, ∀ x : Pos, η ≤ ‖x‖ → ‖K x‖ ≤ B
  lipschitz_away : ∀ η : ℝ, 0 < η → ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : Pos, η ≤ ‖x‖ → η ≤ ‖y‖ → ‖K x - K y‖ ≤ L * ‖x - y‖

end General
end ChaosF

/-! ## ChaosF/Final/Barrier.lean -/

namespace ChaosF
open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Coulomb-739.tex L394-408 (bounded core) and L13206-13208 (no regularisation). For a repulsive force regular away from the origin, the Newton flow exists for all times outside a null set of initial data, is unique there, and preserves volume. -/
theorem flow_general (K : Pos → Pos) (hK : General.FlowKernel K) (N : ℕ) (hN : 1 ≤ N) :
    MeasurableSet (General.goodInitial (N := N) K) ∧ volume (General.goodInitial (N := N) K)ᶜ = 0 ∧
    (∀ Z : Config N, Z ∈ General.goodInitial K → ∃! γ, General.IsEntire K Z γ) ∧
    Measurable (fun p : ℝ × Config N => General.flow K p.1 p.2) ∧
    (∀ s t (Z : Config N), General.flow K s (General.flow K t Z) = General.flow K (s + t) Z) ∧
    (∀ t, MeasurePreserving (General.flow (N := N) K t) volume volume) := by
  sorry

/-- Coulomb-739.tex L13164 (Section on the limitation of the probability bound). For every continuous non-negative probability density `f_0` and such a force, the law of the flowed particles has the density version `∏ f_0` along the flow. -/
theorem density_general (K : Pos → Pos) (hK : General.FlowKernel K) (N : ℕ) (hN : 1 ≤ N) (f : ℝ → Phase → ℝ)
    (hf : Continuous (f 0)) (hf0 : ∀ z, 0 ≤ f 0 z) (hfi : Integrable (f 0) volume) (hf1 : ∫ z, f 0 z = 1) :
    General.DensityVersion K f N := by
  sorry

end ChaosF

/-! ## ChaosF/Barrier/Force.lean -/

namespace ChaosF
open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Deterministic times `t_N ↓ 0`. -/
def TimesToZero (t : ℕ → ℝ) : Prop :=
  (∀ N, 1 ≤ N → 0 < t N) ∧ StrictAntiOn t (Ici 1) ∧ Tendsto t atTop (𝓝 0)

/-- `P{Λ(t) > a} ≥ b`, with a measurable event inside `{Λ(t) > a}`. -/
def LikelihoodTail (N : ℕ) (K : Pos → Pos) (f : ℝ → Phase → ℝ) (t a : ℝ) (b : ℝ) : Prop :=
  ∃ S : Set (Config N), MeasurableSet S ∧ S ⊆ {Z | a < General.likelihood K f t Z} ∧
    ENNReal.ofReal b ≤ (productLaw f 0 N) S

/-- `g(r) = ζ(r) r^{1-σ} + (1-ζ(r)) r^{-2}` with an arbitrary `σ = σ_*`. -/
noncomputable def barrierProfile (σ : ℝ) (ζ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ζ r * r ^ (1 - σ) + (1 - ζ r) * r ^ (-2 : ℝ)

/-- `K_ε` of `eq:core` with an arbitrary `σ_*`; the uncut kernel `x/|x|³` for `ε = 0`. -/
noncomputable def barrierForce (σ : ℝ) (ζ : ℝ → ℝ) (ε : ℝ) (x : Pos) : Pos :=
  if ε = 0 then CoulombCutoff.coulombKernel 1 x
  else if x = 0 then 0 else (ε ^ (-2 : ℝ) * barrierProfile σ ζ (‖x‖ / ε)) • (‖x‖⁻¹ • x)

end ChaosF

/-! ## ChaosF/Final/Barrier.lean -/

namespace ChaosF
open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Coulomb-739.tex L13171 (Theorem `thm:tailbarrier`). For the barrier force at radius `ε = N^{-β}` and `p = N^a`, the likelihood exceeds `A p` with probability at least `exp(-C N^{(2a+1-β)/3} log N)` or `c N^{-1} p^{-6}`, and for each `κ > 0` at least `exp(-κ p)` eventually. -/
theorem tail_barrier (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (a β : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hβ : 1 / 2 ≤ β) (hab : 1 < a + β) (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f)
    (A : ℝ) (hA : 0 < A) :
    ∃ (t : ℕ → ℝ) (C c : ℝ) (N₀ : ℕ), TimesToZero t ∧ 0 < C ∧ 0 < c ∧
      (∀ N : ℕ, N₀ ≤ N →
        (β ≤ 1 + 2 * a → LikelihoodTail N (barrierForce σ ζ (coreRadius β N)) f (t N) (A * (N : ℝ) ^ a)
          (Real.exp (-(C * (N : ℝ) ^ ((2 * a + 1 - β) / 3) * Real.log N)))) ∧
        (1 + 2 * a < β → LikelihoodTail N (barrierForce σ ζ (coreRadius β N)) f (t N) (A * (N : ℝ) ^ a)
          (c * (N : ℝ)⁻¹ * ((N : ℝ) ^ a) ^ (-6 : ℤ)))) ∧
      ∀ κ : ℝ, 0 < κ → ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
        LikelihoodTail N (barrierForce σ ζ (coreRadius β N)) f (t N) (A * (N : ℝ) ^ a) (Real.exp (-(κ * (N : ℝ) ^ a))) := by
  sorry

/-- Coulomb-739.tex L13375-13380 (single-pair bound, second case of `thm:tailbarrier`). For radii `ε_N = o(q/p²)`, zero included, and `p_N → ∞`, there are times `t_N → 0` and `c > 0` such that the likelihood exceeds `A p_N` with probability at least `c N^{-1} p_N^{-6}`. -/
theorem tail_barrier_pair (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (p ε : ℕ → ℝ)
    (hp : ∀ N, 0 < p N) (hplim : Tendsto p atTop atTop) (hε : ∀ N, 0 ≤ ε N)
    (hεlim : Tendsto (fun N : ℕ => ε N * N * p N ^ 2) atTop (𝓝 0))
    (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f) (A : ℝ) (hA : 0 < A) :
    ∃ (t : ℕ → ℝ) (c : ℝ) (N₀ : ℕ), (∀ N, 1 ≤ N → 0 < t N) ∧ Tendsto t atTop (𝓝 0) ∧ 0 < c ∧
      ∀ N : ℕ, N₀ ≤ N →
        LikelihoodTail N (barrierForce σ ζ (ε N)) f (t N) (A * p N) (c * (N : ℝ)⁻¹ * p N ^ (-6 : ℤ)) := by
  sorry

/-- Coulomb-739.tex L13371-13375 (remark at `ε = q`). If `(log N)³ = o(p)` and `p = o(N)`, then for every `κ > 0` the likelihood exceeds `A p` with probability at least `exp(-κ p)` eventually, so the confidence `exp(-cp)` is impossible for every `c > 0`. -/
theorem tail_barrier_at_q (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (p : ℕ → ℝ)
    (hp : ∀ N, 0 < p N) (hlog : Tendsto (fun N : ℕ => Real.log N ^ 3 / p N) atTop (𝓝 0))
    (hpN : Tendsto (fun N : ℕ => p N / N) atTop (𝓝 0))
    (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f) (A : ℝ) (hA : 0 < A) :
    ∃ t : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < t N) ∧ Tendsto t atTop (𝓝 0) ∧
      ∀ κ : ℝ, 0 < κ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        LikelihoodTail N (barrierForce σ ζ (N : ℝ)⁻¹) f (t N) (A * p N) (Real.exp (-(κ * p N))) := by
  sorry

/-- Coulomb-739.tex L13314 (Corollary `thm:gaussianbarrier`). With a Maxwellian score the exponents improve: the likelihood exceeds `A p` with probability at least `exp(-C N^{(a+1-β)/2} log N)` if `β ≤ 1 + a`, and at least `c N^{-1} p^{-3}` if `β > 1 + a`. -/
theorem gaussian_barrier (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (a β : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hβ : 1 / 2 ≤ β) (hab : 1 < a + β) (γ : ℝ) (hγ : 0 < γ) (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ)
    (hf : ThermalData γ T pad C₀ c₀ f) (A : ℝ) (hA : 0 < A) :
    ∃ (t : ℕ → ℝ) (C c : ℝ) (N₀ : ℕ), TimesToZero t ∧ 0 < C ∧ 0 < c ∧
      ∀ N : ℕ, N₀ ≤ N →
        (β ≤ 1 + a → LikelihoodTail N (barrierForce σ ζ (coreRadius β N)) f (t N) (A * (N : ℝ) ^ a)
          (Real.exp (-(C * (N : ℝ) ^ ((a + 1 - β) / 2) * Real.log N)))) ∧
        (1 + a < β → LikelihoodTail N (barrierForce σ ζ (coreRadius β N)) f (t N) (A * (N : ℝ) ^ a)
          (c * (N : ℝ)⁻¹ * ((N : ℝ) ^ a) ^ (-3 : ℤ))) := by
  sorry

/-- Coulomb-739.tex L13314 (second bound of `thm:gaussianbarrier`, without cutoff). With the Maxwellian score and the unregularised Coulomb kernel, the likelihood exceeds `A p` with probability at least `c N^{-1} p^{-3}`. -/
theorem gaussian_barrier_uncut (a : ℝ) (ha : 0 < a) (ha' : a < 1) (γ : ℝ) (hγ : 0 < γ) (T pad C₀ c₀ : ℝ)
    (f : ℝ → Phase → ℝ) (hf : ThermalData γ T pad C₀ c₀ f) (A : ℝ) (hA : 0 < A) :
    ∃ (t : ℕ → ℝ) (c : ℝ) (N₀ : ℕ), TimesToZero t ∧ 0 < c ∧ ∀ N : ℕ, N₀ ≤ N →
      LikelihoodTail N (CoulombCutoff.coulombKernel 1) f (t N) (A * (N : ℝ) ^ a)
        (c * (N : ℝ)⁻¹ * ((N : ℝ) ^ a) ^ (-3 : ℤ)) := by
  sorry

/-- Coulomb-739.tex L13314-13405 (final remark of Section 13, Maxwellian case at `ε = q`). If `(log N)² = o(p)` and `p = o(N)`, then for every `κ > 0` the likelihood exceeds `A p` with probability at least `exp(-κ p)` eventually. -/
theorem gaussian_barrier_at_q (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (p : ℕ → ℝ)
    (hp : ∀ N, 0 < p N) (hlog : Tendsto (fun N : ℕ => Real.log N ^ 2 / p N) atTop (𝓝 0))
    (hpN : Tendsto (fun N : ℕ => p N / N) atTop (𝓝 0)) (γ : ℝ) (hγ : 0 < γ)
    (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ) (hf : ThermalData γ T pad C₀ c₀ f) (A : ℝ) (hA : 0 < A) :
    ∃ t : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < t N) ∧ Tendsto t atTop (𝓝 0) ∧
      ∀ κ : ℝ, 0 < κ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        LikelihoodTail N (barrierForce σ ζ (N : ℝ)⁻¹) f (t N) (A * p N) (Real.exp (-(κ * p N))) := by
  sorry

/-- Coulomb-739.tex Section 13 (auxiliary). For every radius `ε ≥ 0`, the forces of Section 13 belong to the class of `flow_general`. -/
theorem barrierForce_flowKernel (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (ε : ℝ) (hε : 0 ≤ ε) :
    General.FlowKernel (barrierForce σ ζ ε) := by
  sorry

end ChaosF

/-! ## ChaosF/Final/TaggedRadius.lean -/

namespace ChaosF
open MeasureTheory InformationTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

/-- Coulomb-739.tex L186-189 and L11349-11352 (tagged particle at radius `r`). For every `r ≥ 0`, every label `i` and `N ≥ 2`, the probability that particle `i` meets another particle within distance `r` during `[0,T]` is at most `C N max(r,ε)² + C e^{-cp}`, with `ε = coreRadius β N`. -/
theorem main_tagged_radius (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ N : ℕ, 2 ≤ N → ∀ i : Fin N, ∀ r : ℝ, 0 ≤ r →
      (productLaw f 0 N) {Z : Config N | ∃ j, j ≠ i ∧ ∃ t ∈ Icc 0 T,
        ‖(particleFlow ζ β t Z i).1 - (particleFlow ζ β t Z j).1‖ ≤ r} ≤
      ENNReal.ofReal (C * N * (max r (coreRadius β N)) ^ 2 + C * Real.exp (-c * likelihoodScale N)) := by
  sorry

/-- Coulomb-739.tex L11349-11352 (tagged particle at radius `r`). If `r_N = o(N^{-1/2})`, the supremum over the labels of the probability that particle `i` meets another within `r_N` during `[0,T]` tends to `0`. -/
theorem main_tagged_radius_tendsto (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀)
    (f : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f) (r : ℕ → ℝ) (hr : ∀ N, 0 ≤ r N)
    (hlim : Tendsto (fun N : ℕ => r N / (N : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ⨆ i : Fin N, (productLaw f 0 N) {Z : Config N | ∃ j, j ≠ i ∧ ∃ t ∈ Icc 0 T,
        ‖(particleFlow ζ β t Z i).1 - (particleFlow ζ β t Z j).1‖ ≤ r N}) atTop (𝓝 0) := by
  sorry

end ChaosF

/-! ## ChaosF/Final/SmoothCoreExists.lean -/

namespace ChaosF
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

/-- Coulomb-739.tex L209-216 (smooth cores). For the parameters of `main_smooth_core` there is `C₁ ≥ 1` (here `C₁ = 4`) such that every `N ≥ 2` admits a smooth core `K`, that is, a `SmoothCore` for these parameters. -/
theorem smooth_core_exists (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ N : ℕ, 2 ≤ N → ∃ K : Pos → Pos, SmoothCore ζ β C₁ N K := by
  sorry

end ChaosF

/-! ## ChaosF/Final/BarrierMore.lean -/

namespace ChaosF
open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Coulomb-739.tex L13187 and L13314-13323 (exponential clause, Maxwellian case). For every `κ > 0`, eventually the likelihood exceeds `A p` with probability at least `exp(-κ p)`, with `p = N^a`, under the thermal condition. -/
theorem gaussian_barrier_exp (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (a β : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hβ : 1 / 2 ≤ β) (hab : 1 < a + β) (γ : ℝ) (hγ : 0 < γ) (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ)
    (hf : ThermalData γ T pad C₀ c₀ f) (A : ℝ) (hA : 0 < A) :
    ∃ (t : ℕ → ℝ) (C c : ℝ) (N₀ : ℕ), TimesToZero t ∧ 0 < C ∧ 0 < c ∧
      (∀ N : ℕ, N₀ ≤ N →
        (β ≤ 1 + a → LikelihoodTail N (barrierForce σ ζ (coreRadius β N)) f (t N) (A * (N : ℝ) ^ a)
          (Real.exp (-(C * (N : ℝ) ^ ((a + 1 - β) / 2) * Real.log N)))) ∧
        (1 + a < β → LikelihoodTail N (barrierForce σ ζ (coreRadius β N)) f (t N) (A * (N : ℝ) ^ a)
          (c * (N : ℝ)⁻¹ * ((N : ℝ) ^ a) ^ (-3 : ℤ)))) ∧
      ∀ κ : ℝ, 0 < κ → ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
        LikelihoodTail N (barrierForce σ ζ (coreRadius β N)) f (t N) (A * (N : ℝ) ^ a)
          (Real.exp (-(κ * (N : ℝ) ^ a))) := by
  sorry

/-- Coulomb-739.tex L13307-13312 (remark for `thm:tailbarrier`). For radii `ε = o(q/p²)`, zero allowed, with `p → ∞` and `p / log N → ∞`, the confidence `exp(-c' p)` is violated: for every `c' > 0` and all large `N`, the likelihood exceeds `A p` on a set of probability greater than `exp(-c' p)`. -/
theorem tail_barrier_confidence (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (p ε : ℕ → ℝ)
    (hp : ∀ N, 0 < p N) (hplim : Tendsto p atTop atTop) (hpl : Tendsto (fun N : ℕ => p N / Real.log N) atTop atTop)
    (hε : ∀ N, 0 ≤ ε N) (hεlim : Tendsto (fun N : ℕ => ε N * N * p N ^ 2) atTop (𝓝 0))
    (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f) (A : ℝ) (hA : 0 < A) :
    ∃ (t : ℕ → ℝ) (c : ℝ) (N₀ : ℕ), (∀ N, 1 ≤ N → 0 < t N) ∧ Tendsto t atTop (𝓝 0) ∧ 0 < c ∧
      (∀ κ : ℝ, 0 < κ → ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
        LikelihoodTail N (barrierForce σ ζ (ε N)) f (t N) (A * p N) (Real.exp (-(κ * p N)))) ∧
      (∀ c' : ℝ, 0 < c' → ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∃ S : Set (Config N), MeasurableSet S ∧
        S ⊆ {Z | A * p N < General.likelihood (barrierForce σ ζ (ε N)) f (t N) Z} ∧
        ENNReal.ofReal (Real.exp (-(c' * p N))) < (productLaw f 0 N) S) := by
  sorry

end ChaosF
