module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.DerivNotation
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Fin.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.Basic

/-!
# Mean-field limit for Vlasov--Poisson--Fokker--Planck without cutoff: the statement

This file imports only Mathlib. It contains the 69 definitions which the claims of `VPFP-rev1.tex` and
`VPFP-occupation.tex` need, and the claims, and it ends with a deliberate `sorry`: the proofs are in
the library (`all_claims` in `VPFPChaos/Remark3/Claims.lean`).
The definitions have the names which they have in the library (`CoulombCutoff/Setting`, `VPFPChaos/{Setting,Limit,Remark3}`);
`scripts/CompareStatements.lean` checks that each constant which occurs in the statement, directly or through definitions,
is the same term here and in the library.

The seven claims are:

* `VPFPMainStatement`: the main theorem, for both signs, on `ℝ³` and on the torus `𝕋³`: existence and uniqueness for the
  limit equation, the bound for independent data with its rate, propagation of chaos for data of bounded entropy per
  particle, the empirical measures, the forward equation;
* `RepulsionNoExplosionPart`: for repulsion almost surely no collision and no explosion;
* `RepulsiveIIDBoundClaim`: the bound for independent data and repulsion, without the event of an explosion;
* `OccupationClaim`: the companion note: bound on path space, occupation of close pairs, the range of entropies;
* `Remark3Claim`: a prescribed smooth solution with a local `L¹` initial trace is, for a short time, the solution of the main theorem;
* `Remark3ForwardClaim`: hence the forward equation converges to it (the comparison with Feng and Wang);
* `ForwardRangeClaim`: the forward equation in the range `k = o(N^{1/3})`.

Read the definitions in the order of the file: geometry, noise, interaction, particle system, limit equation, forward
equation, claims. References `L…` are lines of the TeX files, `C…` are entries of `harness/DECISIONS.md`.
-/

@[expose] public section

/-! ## `CoulombCutoff/Setting/PhaseSpace.lean` -/

namespace CoulombCutoff

/-- Physical space `ℝ³` (A.Set.1). -/
abbrev Pos := EuclideanSpace ℝ (Fin 3)

/-- Phase space `ℝ³ × ℝ³`, points `z = (x, v)` (A.Set.1). -/
abbrev Phase := Pos × Pos

/-- Configurations of `N` particles in phase space (A.Set.1). -/
abbrev Config (N : ℕ) := Fin N → Phase

end CoulombCutoff

/-! ## `VPFPChaos/Setting/Basic.lean` -/

namespace VPFPChaos

open CoulombCutoff MeasureTheory

/-- The geometry of the position space: the whole space `𝒳 = ℝ³` or the unit torus
`𝒳 = 𝕋³`, the latter represented by its lift to `ℝ³` (decision C1). -/
inductive Geometry where
  /-- The whole space `ℝ³`. -/
  | whole : Geometry
  /-- The unit torus `𝕋³ = ℝ³ / ℤ³`, through lifted positions. -/
  | torus : Geometry
  deriving DecidableEq

namespace Geometry

/-- The lattice `ℤ³ ⊆ ℝ³`, the periods of the torus. -/
def lattice : Set Pos := {y | ∀ i, ∃ n : ℤ, y i = n}

/-- The periods of the position space. For `ℝ³` this is `{0}`; for the torus it is the
lattice `ℤ³`. Functions on the position space are invariant under translations by periods,
and two particles collide exactly when `x_i - x_j` lies in this set (`𝒪`, L81-88 of the
paper: `X_i ≠ X_j` on `ℝ³`, `X_i - X_j ∉ ℤ³` on the torus). -/
def periods : Geometry → Set Pos
  | whole => {0}
  | torus => lattice

/-- The fundamental cell: `ℝ³` for the whole space, `[0,1)³` for the torus (C1). -/
def cell : Geometry → Set Pos
  | whole => Set.univ
  | torus => {x | ∀ i, 0 ≤ x i ∧ x i < 1}

/-- The phase-space domain `Ω = cell × ℝ³`. Probability measures on the torus are measures
on `Phase` carried by `domain` (decision C1). -/
def domain (G : Geometry) : Set Phase := G.cell ×ˢ Set.univ

end Geometry

/-- Configurations whose positions all lie in the domain: the support of the initial laws
`f_in^{⊗N}`, and the carrier of the forward-equation measures on the torus. -/
def domainConfig (G : Geometry) (N : ℕ) : Set (Config N) :=
  Set.pi Set.univ fun _ => G.domain

/-- The collision-free set `𝒪 ⊆ Config N`: no two distinct particles at a singular
difference, that is `X_i ≠ X_j` (`x_i - x_j ∉ periods`). -/
def collisionFree (G : Geometry) (N : ℕ) : Set (Config N) :=
  {z | ∀ i j, i ≠ j → (z i).1 - (z j).1 ∉ G.periods}

/-- A function `φ : Phase → ℝ` is invariant under the periods in the position variable.
For the whole space this is trivial (the only period is `0`). -/
def IsPeriodicPhase (G : Geometry) (φ : Phase → ℝ) : Prop :=
  ∀ z : Phase, ∀ y ∈ G.periods, φ (z.1 + y, z.2) = φ z

/-- A function on configurations is invariant under the periods in the position of each
particle separately. For the whole space this is trivial. -/
def IsPeriodicConfig (G : Geometry) (N : ℕ) (ψ : Config N → ℝ) : Prop :=
  ∀ z : Config N, ∀ i : Fin N, ∀ y ∈ G.periods,
    ψ (Function.update z i ((z i).1 + y, (z i).2)) = ψ z

end VPFPChaos

/-! ## `VPFPChaos/Setting/Noise.lean` -/

namespace VPFPChaos

open CoulombCutoff MeasureTheory ProbabilityTheory

open scoped NNReal ENNReal

/-- The `i`-th coordinate process of a path in `ℝ³`: `t ↦ w t i`. -/
def coordProc (i : Fin 3) (t : ℝ≥0) (w : C(ℝ≥0, Pos)) : ℝ := w t i

/-- `W` is the law of a standard Brownian motion in `ℝ³` on the canonical path space:
a probability measure under which the three coordinate processes are independent and each is
a real Brownian motion (`IsBrownianReal`: finite-dimensional laws of Brownian motion, `B_0 = 0`,
almost surely continuous paths). -/
structure IsWienerMeasure (W : Measure C(ℝ≥0, Pos)) : Prop where
  /-- `W` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure W
  /-- The three coordinate processes are independent. -/
  iIndepFun_coord : iIndepFun (fun (i : Fin 3) (w : C(ℝ≥0, Pos)) (t : ℝ≥0) => w t i) W
  /-- Each coordinate process is a real Brownian motion. -/
  isBrownianReal_coord : ∀ i : Fin 3, IsBrownianReal (coordProc i) W

/-- The noise path `w` evaluated at a real time `t ≥ 0` (paths are indexed by `ℝ≥0`;
the particle equations integrate over real times). For `t < 0` the value is `w 0`, which is
never used: all equations hold on `[0,T]`. -/
noncomputable def noiseAt (w : C(ℝ≥0, Pos)) (t : ℝ) : Pos := w t.toNNReal

end VPFPChaos

/-! ## `VPFPChaos/Setting/Kernel.lean` -/

namespace VPFPChaos

open CoulombCutoff MeasureTheory

/-- The data of the interaction (decision C2). -/
structure Interaction where
  /-- Whole space or torus. -/
  geom : Geometry
  /-- Strength `c > 0` of the interaction. -/
  c : ℝ
  /-- Noise intensity `σ > 0` (the diffusion `√(2σ) dB` in eq:sde). -/
  σ : ℝ
  /-- Sign `ε`: `ε = 1` for repulsion, `ε = -1` for attraction. -/
  ε : ℝ
  /-- The potential `g`, with `K = -∇g`. -/
  g : Pos → ℝ
  /-- The kernel `K` of eq:sde, `F_i(X) = (1/N) ∑_{j ≠ i} K(X_i - X_j)`. -/
  K : Pos → Pos
  c_pos : 0 < c
  σ_pos : 0 < σ
  ε_eq : ε = 1 ∨ ε = -1
  /-- `g` is smooth away from the singular set `periods` (`ℝ³`: `{0}`; torus: `ℤ³`). -/
  g_smooth : ContDiffOn ℝ (⊤ : ℕ∞) g geom.periodsᶜ
  /-- On `ℝ³`, `g(x) = ε c / |x|`. -/
  g_whole : geom = .whole → ∀ x : Pos, x ≠ 0 → g x = ε * c / ‖x‖
  /-- On the torus, `g` is `ℤ³`-periodic. -/
  g_periodic : geom = .torus → ∀ x : Pos, ∀ y ∈ Geometry.lattice, g (x + y) = g x
  /-- On the torus, near `0`, `g - ε c / |x|` extends to a smooth function. -/
  g_singular : geom = .torus → ∃ r > 0, ∃ h : Pos → ℝ,
    ContDiffOn ℝ (⊤ : ℕ∞) h (Metric.ball 0 r) ∧
      ∀ x ∈ Metric.ball 0 r, x ≠ 0 → g x = ε * c / ‖x‖ + h x
  /-- On the torus, `-Δg = 4π ε c (δ₀ - 1)`, that is `Δg = 4π ε c` off `ℤ³`. -/
  g_laplacian : geom = .torus → ∀ x ∉ Geometry.lattice,
    Laplacian.laplacian g x = 4 * Real.pi * ε * c
  /-- On the torus, `g` is integrable on the cell and has zero mean there. -/
  g_mean : geom = .torus →
    IntegrableOn g (Geometry.cell .torus) volume ∧ ∫ x in Geometry.cell .torus, g x = 0
  /-- The kernel is the gradient `K = -∇g` off the singular set. -/
  K_eq : ∀ x ∉ geom.periods, K x = -gradient g x

end VPFPChaos

/-! ## `VPFPChaos/Setting/Particles.lean` -/

namespace VPFPChaos

open CoulombCutoff MeasureTheory

open scoped NNReal ENNReal

/-- The mean-field force of eq:sde: `F_i(z) = (1/N) ∑_{j ≠ i} K(x_i - x_j)`. -/
noncomputable def force (I : Interaction) (N : ℕ) (z : Config N) (i : Fin N) : Pos :=
  ((N : ℝ)⁻¹) • ∑ j ∈ Finset.univ.erase i, I.K ((z i).1 - (z j).1)

/-- A pathwise solution of eq:sde on `[0,T]` (decision C4, plan D2), with initial
configuration `z0` and noise paths `w`. The solution is continuous, starts at `z0`, stays in
the collision-free set `𝒪` on `[0,T]`, has integrable force, and satisfies the integral form of
eq:sde with `V_i(t) = V_i(0) + ∫_0^t F_i ds + √(2σ) B_i(t)`. -/
structure IsParticleSol (I : Interaction) {N : ℕ} (w : Fin N → C(ℝ≥0, Pos)) (z0 : Config N)
    (T : ℝ≥0) (Z : ℝ → Config N) : Prop where
  /-- The configuration path is continuous on `[0,T]`. -/
  continuousOn : ContinuousOn Z (Set.Icc (0 : ℝ) T)
  /-- The initial condition. -/
  start : Z 0 = z0
  /-- The configuration stays in `𝒪` (`X_i ≠ X_j` for `i ≠ j`, paper L81-88). -/
  mem_collisionFree : ∀ t ∈ Set.Icc (0 : ℝ) T, Z t ∈ collisionFree I.geom N
  /-- The forces are integrable along the path, so the time integrals are genuine. -/
  intervalIntegrable_force : ∀ i : Fin N, IntervalIntegrable (fun s => force I N (Z s) i) volume 0 T
  /-- `X_i(t) = X_i(0) + ∫_0^t V_i(s) ds`. -/
  position : ∀ i : Fin N, ∀ t ∈ Set.Icc (0 : ℝ) T,
    (Z t i).1 = (z0 i).1 + ∫ s in (0 : ℝ)..t, (Z s i).2
  /-- `V_i(t) = V_i(0) + ∫_0^t F_i(Z(s)) ds + √(2σ) w_i(t)`. -/
  velocity : ∀ i : Fin N, ∀ t ∈ Set.Icc (0 : ℝ) T,
    (Z t i).2 = (z0 i).2 + (∫ s in (0 : ℝ)..t, force I N (Z s) i)
      + Real.sqrt (2 * I.σ) • noiseAt (w i) t

/-- The lifetime `ξ`: the supremum of the times `T` for which a solution on `[0,T]` exists.
Values are in `ℝ≥0∞`; the supremum of the empty family is `0` (see the module docstring). -/
noncomputable def lifetime (I : Interaction) {N : ℕ} (w : Fin N → C(ℝ≥0, Pos)) (z0 : Config N) :
    ℝ≥0∞ :=
  ⨆ (T : ℝ≥0) (_ : ∃ Z : ℝ → Config N, IsParticleSol I w z0 T Z), (T : ℝ≥0∞)

/-- Restriction of a solution to a shorter time interval. -/
theorem isParticleSol_restrict {I : Interaction} {N : ℕ} {w : Fin N → C(ℝ≥0, Pos)}
    {z0 : Config N} {T T' : ℝ≥0} {Z : ℝ → Config N} (hTT : T ≤ T')
    (h : IsParticleSol I w z0 T' Z) : IsParticleSol I w z0 T Z := by
  have hT' : (T : ℝ) ≤ (T' : ℝ) := NNReal.coe_le_coe.mpr hTT
  have hT0 : (0 : ℝ) ≤ (T : ℝ) := T.2
  refine ⟨h.continuousOn.mono (Set.Icc_subset_Icc le_rfl hT'), h.start,
    fun t ht => h.mem_collisionFree t ⟨ht.1, ht.2.trans hT'⟩, fun i => ?_,
    fun i t ht => h.position i t ⟨ht.1, ht.2.trans hT'⟩,
    fun i t ht => h.velocity i t ⟨ht.1, ht.2.trans hT'⟩⟩
  exact (h.intervalIntegrable_force i).mono_set
    (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hT0 hT'))

/-- Below the lifetime there is a solution. This is order theory only: `T < ⨆ …` gives a
solution on some `[0,T']` with `T < T'`, which restricts to `[0,T]`. -/
theorem exists_solution_of_lt_lifetime {I : Interaction} {N : ℕ} {w : Fin N → C(ℝ≥0, Pos)}
    {z0 : Config N} {T : ℝ≥0} (h : (T : ℝ≥0∞) < lifetime I w z0) :
    ∃ Z : ℝ → Config N, IsParticleSol I w z0 T Z := by
  obtain ⟨T', hT'⟩ := lt_iSup_iff.mp h
  obtain ⟨hex, hlt⟩ := lt_iSup_iff.mp hT'
  obtain ⟨Z, hZ⟩ := hex
  exact ⟨Z, isParticleSol_restrict (ENNReal.coe_lt_coe.mp hlt).le hZ⟩

/-- A chosen solution on `[0,T]`, for `T < lifetime`. Its choice is irrelevant: solutions are
unique on `[0,T]` (`isParticleSol_unique` in `Sanity.lean`). -/
noncomputable def solOf (I : Interaction) {N : ℕ} {w : Fin N → C(ℝ≥0, Pos)} {z0 : Config N}
    {T : ℝ≥0} (h : (T : ℝ≥0∞) < lifetime I w z0) : ℝ → Config N :=
  Classical.choose (exists_solution_of_lt_lifetime h)

theorem solOf_spec (I : Interaction) {N : ℕ} {w : Fin N → C(ℝ≥0, Pos)} {z0 : Config N}
    {T : ℝ≥0} (h : (T : ℝ≥0∞) < lifetime I w z0) :
    IsParticleSol I w z0 T (solOf I h) :=
  Classical.choose_spec (exists_solution_of_lt_lifetime h)

/-- The path space of one particle on `[0,T]`: a continuous path in phase space, or the
cemetery `†`, written `Sum.inr ()`. Paper: `C([0,T], Ω) ⊔ {†}` (L113). -/
abbrev CemPath (T : ℝ≥0) : Type := C(Set.Icc (0 : ℝ) (T : ℝ), Phase) ⊕ Unit

/-- The path map (decision C4, plan D3). For `T < lifetime`, the `N` particles have the
continuous paths of a solution on `[0,T]`; otherwise all of them are the cemetery `†`
(paper L103). -/
noncomputable def pathMap (I : Interaction) {N : ℕ} (T : ℝ≥0) (z0 : Config N)
    (w : Fin N → C(ℝ≥0, Pos)) : Fin N → CemPath T :=
  if h : (T : ℝ≥0∞) < lifetime I w z0 then
    fun i => Sum.inl ⟨fun t => solOf I h (t : ℝ) i,
      continuousOn_pi.mp (solOf_spec I h).continuousOn i |>.domRestrict⟩
  else fun _ => Sum.inr ()

/-- The law of the `N` particle paths on `[0,T]`, for initial law `μ` and Wiener noise `W`
(decision C3: the noise of `N` particles is `Measure.pi (fun _ => W)`). -/
noncomputable def particleLaw (I : Interaction) {N : ℕ} (T : ℝ≥0) (μ : Measure (Config N))
    (W : Measure C(ℝ≥0, Pos)) : Measure (Fin N → CemPath T) :=
  (μ.prod (Measure.pi fun _ : Fin N => W)).map (fun p => pathMap I T p.1 p.2)

/-- The marginal law of the first `k` particles (paper `P_N^{(k)}`, `k ≤ N`). -/
noncomputable def firstMarginal {α : Type*} [MeasurableSpace α] {N k : ℕ} (hk : k ≤ N)
    (ν : Measure (Fin N → α)) : Measure (Fin k → α) :=
  ν.map (fun ω i => ω (Fin.castLE hk i))

/-- Exchangeability: the law is invariant under permutations of the particle labels. -/
def IsSymmetric {N : ℕ} (μ : Measure (Config N)) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), μ.map (fun z : Config N => fun i => z (σ i)) = μ

end VPFPChaos

/-! ## `VPFPChaos/Setting/Limit.lean` -/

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

/-! ## `VPFPChaos/Setting/Forward.lean` -/

namespace VPFPChaos

open CoulombCutoff MeasureTheory

open scoped NNReal ENNReal

/-- The bounded continuous test functions on configurations, for narrow convergence: periodic in
the position of each particle on the torus. -/
def IsConfigBCF (G : Geometry) (N : ℕ) (φ : Config N → ℝ) : Prop :=
  Continuous φ ∧ (∃ C : ℝ, ∀ z : Config N, |φ z| ≤ C) ∧ IsPeriodicConfig G N φ

/-- The test functions of the forward equation (C9): smooth `ψ` whose support is at positive
distance from the complement of `𝒪` (the collision set, where two particles coincide), uniformly
on the support, i.e. `ψ ∈ C_c^∞(𝒪)` with `𝒪` the collision-FREE set. On the
torus, `ψ` is periodic in each position and has compact support in the velocities. -/
def IsForwardTest (G : Geometry) (N : ℕ) (ψ : Config N → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ψ ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ z : Config N, ψ z ≠ 0 → ∀ i j : Fin N, i ≠ j →
      ∀ y ∈ G.periods, δ ≤ ‖(z i).1 - (z j).1 - y‖) ∧
    IsPeriodicConfig G N ψ ∧
    (∃ R : ℝ, ∀ z : Config N, (∃ i : Fin N, R < ‖(z i).2‖) → ψ z = 0) ∧
    (G = .whole → ∃ R : ℝ, ∀ z : Config N, (∃ i : Fin N, R < ‖(z i).1‖) → ψ z = 0)

/-- The generator `𝓛ψ` of eq:sde applied to `ψ`, at `z`:
`∑_i [v_i·∇_{x_i} ψ + F_i(z)·∇_{v_i} ψ + σ Δ_{v_i} ψ]` (generator of eq:sde, paper L980). -/
noncomputable def configGen (I : Interaction) (N : ℕ) (ψ : Config N → ℝ) (z : Config N) : ℝ :=
  ∑ i : Fin N,
    (inner ℝ (z i).2 (gradient (fun x => ψ (Function.update z i (x, (z i).2))) (z i).1)
      + inner ℝ (force I N z i)
          (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2)
      + I.σ * Laplacian.laplacian (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2)

/-- A probability solution of the forward equation of eq:sde on `[0,T]` with initial law `μ`
(decision C9, plan D8). The curve `ν` consists of probability measures carried by `Ω^N`,
narrowly continuous, with `ν_0 = μ`, and satisfies the weak equation for every `ψ ∈ C_c^∞(𝒪)`. -/
structure IsForwardSol (I : Interaction) (T : ℝ≥0) {N : ℕ} (μ : Measure (Config N))
    (ν : ℝ → Measure (Config N)) : Prop where
  /-- Each `ν_t` is a probability measure. -/
  isProbabilityMeasure : ∀ t ∈ Set.Icc (0 : ℝ) T, IsProbabilityMeasure (ν t)
  /-- Each `ν_t` is carried by `Ω^N` (positions in the cell on the torus). -/
  carried : ∀ t ∈ Set.Icc (0 : ℝ) T, ν t (domainConfig I.geom N)ᶜ = 0
  /-- The initial law. -/
  initial : ν 0 = μ
  /-- Narrow continuity on `[0,T]`. -/
  narrowContinuous : ∀ φ : Config N → ℝ, IsConfigBCF I.geom N φ →
    ContinuousOn (fun t => ∫ z, φ z ∂(ν t)) (Set.Icc (0 : ℝ) T)
  /-- The weak equation `ν_t(ψ) = μ(ψ) + ∫_0^t ν_s(𝓛ψ) ds`, for `ψ ∈ C_c^∞(𝒪)`. -/
  weakForm : ∀ ψ : Config N → ℝ, IsForwardTest I.geom N ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
    IntervalIntegrable (fun s => ∫ z, configGen I N ψ z ∂(ν s)) volume 0 t ∧
      ∫ z, ψ z ∂(ν t) = ∫ z, ψ z ∂μ + ∫ s in (0 : ℝ)..t, ∫ z, configGen I N ψ z ∂(ν s)

end VPFPChaos

/-! ## `VPFPChaos/Setting/MainStatement.lean` -/

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Topology Asymptotics

open scoped NNReal ENNReal

/-- The one-particle law `P` viewed on the path space `CemPath T`, so that it can be compared
with `P_N^{(k)}`, which lives on `(C ⊔ {†})^k`. -/
noncomputable def onePathLawCem (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ)
    (E : ℝ → Pos → Pos) (W : Measure C(ℝ≥0, Pos)) : Measure (CemPath T) :=
  (onePathLaw I T fIn E W).map Sum.inl

/-- The entropy hypothesis of the paper (L127-128, `sup_N H(μ_N | f_in^{⊗N}) < ∞`), in the form
`(⨆ N, klDiv …) ≠ ⊤` (decision C5). The default `klDiv = ∞` for `μ_N ≪̸ f_in^{⊗N}` makes the
hypothesis false, so it is never satisfied by default. -/
def HasBoundedEntropy (fIn : Phase → ℝ) (μ : ∀ N : ℕ, Measure (Config N)) : Prop :=
  (⨆ N : ℕ, InformationTheory.klDiv (μ N) (Measure.pi fun _ : Fin N => initialMeasure fIn)) ≠ ⊤

/-- The empirical functional of the paths: `(1/N) ∑_i φ(ω_i)`, with `φ` extended by `0` on the
cemetery `†` (the paper's empirical measure is a measure on `C ⊔ {†}`, and `†` is never tested). -/
noncomputable def empiricalPairing (T : ℝ≥0) (N : ℕ) (φ : C(Set.Icc (0 : ℝ) (T : ℝ), Phase) → ℝ)
    (ω : Fin N → CemPath T) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, Sum.elim φ (fun _ => 0) (ω i)

/-- **Part (a): the limiting equation.** TeX L111-113 and L117-121 (the statement of
`theo:main`): "there exist $T>0$ and $C>0$ depending only on $\mathcal X,c,\sigma,\alpha,M_\alpha,\|f_{in}\|_\infty$
and computable from the proof, such that \eqref{eq:pde} has a unique probability solution with
bounded field on $[0,T]$". The one-particle law of L99-100 ("denote by $P$ the law on
$C([0,T],\Omega)$ of one particle with initial density $f_{in}$ and force $E_t(X)$") is made
well-defined by the last two clauses (C7).

Formalised as: existence of a probability solution with bounded field; uniqueness on `[0,T]`
(`f t = f' t`, C6); for every solution, the canonical field `E_t(x) = ∫ K(x-y) ρ_t(dy)` is jointly
continuous on `[0,T] × ℝ³`, the integral converges absolutely for every `x` and `t ∈ [0,T]`, and
it is bounded; for every start point and every noise path with `w 0 = 0` (almost every path for `W`;
for `w 0 ≠ 0` the equation at time `0` contradicts the start), the one-particle equation has a unique
solution on `[0,T]`. -/
def LimitEquationPart (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) : Prop :=
  (∃ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos), IsProbSolution I T fIn f E) ∧
  (∀ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos) (f' : ℝ → Measure Phase) (E' : ℝ → Pos → Pos),
    IsProbSolution I T fIn f E → IsProbSolution I T fIn f' E' →
      ∀ t ∈ Set.Icc (0 : ℝ) T, f t = f' t) ∧
  (∀ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos), IsProbSolution I T fIn f E →
    ContinuousOn (fun p : ℝ × Pos => canonicalField I f p.1 p.2)
        (Set.Icc (0 : ℝ) T ×ˢ Set.univ) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : Pos,
        Integrable (fun y => I.K (x - y)) (marginalX (f t))) ∧
    (∃ M : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : Pos, ‖canonicalField I f t x‖ ≤ M) ∧
    (∀ (z0 : Phase) (w : C(ℝ≥0, Pos)), w 0 = 0 → ∃ γ : ℝ → Phase,
      IsOneParticleSol I (canonicalField I f) T z0 w γ ∧
        ∀ γ' : ℝ → Phase, IsOneParticleSol I (canonicalField I f) T z0 w γ' →
          ∀ t ∈ Set.Icc (0 : ℝ) T, γ' t = γ t))

/-- **Part (b): i.i.d. data.** TeX L121-126 (the claim `eq:claim`): "For $\mu_N=f_{in}^{\otimes N}$ we
have
$\forall\,N\ge3,\ 1\le k\le N$, $\PP(\xi_N\le T)\le\frac C{\log N}$,
$\|P_N^{(k)}-P^{\otimes k}\|_{\TV}\le C\left(\frac1{\log N}+\sqrt k\,N^{-4/25}\right)$."

`P(ξ_N ≤ T)` is the mass of the event that all `N` paths are `†`, which is `ξ_N ≤ T` for `N ≥ 1`
(`pathMap_allCem_iff`). The statement holds for every solution `f` of eq:pde with bounded field and
every Wiener measure `W` (C3). -/
def IIDBoundPart (I : Interaction) (T : ℝ≥0) (C : ℝ) (fIn : Phase → ℝ) : Prop :=
  ∀ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos), IsProbSolution I T fIn f E →
  ∀ W : Measure C(ℝ≥0, Pos), IsWienerMeasure W →
  ∀ (N : ℕ), 3 ≤ N → ∀ (k : ℕ) (hk : k ≤ N), 1 ≤ k →
    particleLaw I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W
        {ω | ∀ i : Fin N, ω i = Sum.inr ()} ≤ ENNReal.ofReal (C / Real.log N) ∧
    tvDist (firstMarginal hk (particleLaw I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W))
        (Measure.pi fun _ : Fin k => onePathLawCem I T fIn (canonicalField I f) W)
      ≤ C * (1 / Real.log N + Real.sqrt k * (N : ℝ) ^ (-(4 / 25 : ℝ)))

/-- **Part (c), first half: the entropy case.** TeX L127-134: "For any symmetric initial laws
$\mu_N$ satisfying \eqref{eq:entr}, $\PP(\xi_N\le T)$ tends to zero and $P_N^{(k)}$ converges to
$P^{\otimes k}$ in total variation for $k=o(N^{8/25})$", where \eqref{eq:entr} is
$\sup_N H(\mu_N\mid f_{in}^{\otimes N})<\infty$.

The initial laws are probability measures (`μ_N` are initial laws; without this, a mass-`2`
multiple of `f_in^{⊗N}` has finite entropy and the total variation statement would be false). For
all symmetric probability `μ_N` with `HasBoundedEntropy fIn μ`:
`P(ξ_N ≤ T) → 0`, and for every `k = k(N)` with `k N ≤ N` and `k = o(N^{8/25})`,
`‖P_N^{(k)} - P^{⊗k}‖_TV → 0`. The lower bound `1 ≤ k N` is not imposed: it would contradict
`k N ≤ N` at `N = 0`, and `k = 0` is harmless (both marginals live on the one-point space
`Fin 0 → …`, so the total variation is `0`). -/
def EntropyCasePart (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) : Prop :=
  ∀ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos), IsProbSolution I T fIn f E →
  ∀ W : Measure C(ℝ≥0, Pos), IsWienerMeasure W →
  ∀ μ : ∀ N : ℕ, Measure (Config N), (∀ N : ℕ, IsProbabilityMeasure (μ N)) →
    (∀ N : ℕ, IsSymmetric (μ N)) → HasBoundedEntropy fIn μ →
    Tendsto (fun N : ℕ => particleLaw I T (μ N) W {ω | ∀ i : Fin N, ω i = Sum.inr ()})
        atTop (𝓝 0) ∧
    ∀ (k : ℕ → ℕ) (hk : ∀ N, k N ≤ N),
      (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) ^ (8 / 25 : ℝ)) →
      Tendsto (fun N : ℕ => tvDist (firstMarginal (hk N) (particleLaw I T (μ N) W))
          (Measure.pi fun _ : Fin (k N) => onePathLawCem I T fIn (canonicalField I f) W))
        atTop (𝓝 0)

/-- **Part (c), second half: empirical measures.** TeX L133-134: "The empirical measure of the paths
converges weakly in probability to $P$."

For every bounded continuous `φ` on `C([0,T], Phase)` and every `ε > 0`,
`P_N(|⟨L_N, φ⟩ - P(φ)| > ε) → 0`, where `L_N` is the empirical measure of the `N` paths. The
cemetery `†` is never tested (`empiricalPairing`). -/
def EmpiricalPart (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) : Prop :=
  ∀ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos), IsProbSolution I T fIn f E →
  ∀ W : Measure C(ℝ≥0, Pos), IsWienerMeasure W →
  ∀ μ : ∀ N : ℕ, Measure (Config N), (∀ N : ℕ, IsProbabilityMeasure (μ N)) →
    (∀ N : ℕ, IsSymmetric (μ N)) → HasBoundedEntropy fIn μ →
  ∀ φ : C(Set.Icc (0 : ℝ) (T : ℝ), Phase) → ℝ, Continuous φ → (∃ M : ℝ, ∀ ω, |φ ω| ≤ M) →
  ∀ ε > 0,
    Tendsto (fun N : ℕ => particleLaw I T (μ N) W
        {ω | ε < |empiricalPairing T N φ ω
          - ∫ ω', φ ω' ∂(onePathLaw I T fIn (canonicalField I f) W)|})
      atTop (𝓝 0)

/-- **Part (d): the forward equation.** TeX L135-137: "For any probability solution of the forward
equation associated with \eqref{eq:sde} with these initial laws, even if the equation is only
imposed on $\mathcal O$, the $k$-particle marginal converges to $f_t^{\otimes k}$ in total
variation uniformly on $[0,T]$ in the same range of $k$."

For every family of probability solutions `ν_N` of the forward equation (`IsForwardSol`, C9) with
initial laws `μ_N` as in part (c), for every `k = k(N)` with `k N ≤ N` and `k = o(N^{8/25})` (no lower bound `1 ≤ k N`, see
part (c): it would contradict `k N ≤ N` at `N = 0`; `k = 0` is trivial), and
every `ε > 0`: for all large `N`, `sup_{t ∈ [0,T]} ‖ν_{N,t}^{(k)} - f_t^{⊗k}‖_TV ≤ ε`. -/
def ForwardPart (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) : Prop :=
  ∀ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos), IsProbSolution I T fIn f E →
  ∀ μ : ∀ N : ℕ, Measure (Config N), (∀ N : ℕ, IsProbabilityMeasure (μ N)) →
    (∀ N : ℕ, IsSymmetric (μ N)) → HasBoundedEntropy fIn μ →
  ∀ ν : ∀ N : ℕ, ℝ → Measure (Config N), (∀ N : ℕ, IsForwardSol I T (μ N) (ν N)) →
  ∀ (k : ℕ → ℕ) (hk : ∀ N, k N ≤ N),
    (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) ^ (8 / 25 : ℝ)) →
    ∀ ε > 0, ∀ᶠ N in atTop, ∀ t ∈ Set.Icc (0 : ℝ) T,
      tvDist (firstMarginal (hk N) (ν N t)) (Measure.pi fun _ : Fin (k N) => f t) ≤ ε

/-- **The main theorem** (`theo:main`, TeX L111-140). For every interaction `I` (geometry, `c`, `σ`,
sign `ε`) and data parameters `α > 0`, `M_α`, `Λ` (the bound `‖f_in‖_∞`), there are `T > 0` and
`C > 0`, chosen before the initial density, such that for every `f_in` in the class
`IsInitialDensity` all five parts hold: (a) the limiting equation, (b) the i.i.d. bound, (c) the
entropy case, (c') the empirical measures, (d) the forward equation. -/
def VPFPMainStatement : Prop :=
  ∀ (I : Interaction) (α Mα Λ : ℝ), 0 < α →
    ∃ (T : ℝ≥0) (C : ℝ), 0 < T ∧ 0 < C ∧
      ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
        LimitEquationPart I T fIn ∧ IIDBoundPart I T C fIn ∧ EntropyCasePart I T fIn ∧
          EmpiricalPart I T fIn ∧ ForwardPart I T fIn

end VPFPChaos

/-! ## `VPFPChaos/Setting/SecondaryStatements.lean` -/

namespace VPFPChaos

open CoulombCutoff MeasureTheory Filter Topology Asymptotics

open scoped NNReal ENNReal

/-- **Part (a): no explosion for repulsion** (paper L142-150: "For repulsion `ξ_N = ∞` almost
surely"; L1026-1035: "Starting at any point of `𝒪` ... Hence `ξ_N = ∞` almost surely").

For `ε = 1`, every `N`, every start `z0` in the collision-free set `𝒪`, and every Wiener measure
`W` (C3), the pathwise solution of the particle system exists for all times for almost every noise
`w ∼ W^{⊗N}`, that is `lifetime I w z0 = ⊤`. The default value of `lifetime` (the supremum over an
empty family is `0`) is never used for this conclusion: `⊤` is only reached by solutions on every
`[0,T]`. -/
def RepulsionNoExplosionPart : Prop :=
  ∀ I : Interaction, I.ε = 1 → ∀ (N : ℕ) (z0 : Config N), z0 ∈ collisionFree I.geom N →
    ∀ W : Measure C(ℝ≥0, Pos), IsWienerMeasure W →
      ∀ᵐ w ∂(Measure.pi fun _ : Fin N => W), lifetime I w z0 = ⊤

/-- **Part (b) for repulsion** (paper L739-748, `rem:rep`: "For repulsion one can replace `1/log N`
in `eq:claim` by `N^{-1/5}`").

The statement of `eq:claim` (part (b) of `MainStatement.lean`), with `1/log N` replaced by
`N^{-1/5}` in both the probability bound and the total variation bound. Hypotheses and
quantifiers are those of `IIDBoundPart`: every probability solution `f` with bounded field, every
Wiener measure `W`, every `N ≥ 3` and `1 ≤ k ≤ N`. The hypothesis `ε = 1` is put in
`RepulsiveIIDBoundClaim`. -/
def RepulsiveIIDBoundPart (I : Interaction) (T : ℝ≥0) (C : ℝ) (fIn : Phase → ℝ) : Prop :=
  ∀ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos), IsProbSolution I T fIn f E →
  ∀ W : Measure C(ℝ≥0, Pos), IsWienerMeasure W →
  ∀ (N : ℕ), 3 ≤ N → ∀ (k : ℕ) (hk : k ≤ N), 1 ≤ k →
    particleLaw I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W
        {ω | ∀ i : Fin N, ω i = Sum.inr ()} ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-(1 / 5 : ℝ))) ∧
    tvDist (firstMarginal hk (particleLaw I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W))
        (Measure.pi fun _ : Fin k => onePathLawCem I T fIn (canonicalField I f) W)
      ≤ C * ((N : ℝ) ^ (-(1 / 5 : ℝ)) + Real.sqrt k * (N : ℝ) ^ (-(4 / 25 : ℝ)))

/-- The repulsive sharpening of the i.i.d. bound, with the same structure as
`MainStatement`'s `VPFPMainStatement`: for every interaction with `ε = 1`, `α > 0`, `Mα`, `Λ`,
there are `T > 0` and `C > 0`, chosen before the initial density, such that
`RepulsiveIIDBoundPart` holds for every `f_in` in the class `IsInitialDensity`. -/
def RepulsiveIIDBoundClaim : Prop :=
  ∀ (I : Interaction) (α Mα Λ : ℝ), 0 < α → I.ε = 1 →
    ∃ (T : ℝ≥0) (C : ℝ), 0 < T ∧ 0 < C ∧
      ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn → RepulsiveIIDBoundPart I T C fIn

/-- The bound of `P(ζ ≤ T)` without its constant (companion note L53-55): `N^{-1/5}` for repulsion,
`1/log N` for attraction. -/
noncomputable def failureRate (I : Interaction) (N : ℕ) : ℝ :=
  if I.ε = 1 then (N : ℝ) ^ (-(1 / 5 : ℝ)) else 1 / Real.log N

/-- **The path bound** (companion note, L48-55: "For independent, identically distributed initial
data the resulting path bound is `‖P_N^{(k)} - P^{⊗k}‖_TV ≲ P(ζ ≤ T) + √(k/N^{1/3})`", with
`P(ζ ≤ T) ≲ 1/log N` for attraction and `≲ N^{-1/5}` for repulsion). -/
def PathBoundPart (I : Interaction) (T : ℝ≥0) (C : ℝ) (fIn : Phase → ℝ) : Prop :=
  ∀ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos), IsProbSolution I T fIn f E →
  ∀ W : Measure C(ℝ≥0, Pos), IsWienerMeasure W →
  ∀ (N : ℕ), 3 ≤ N → ∀ (k : ℕ) (hk : k ≤ N), 1 ≤ k →
    tvDist (firstMarginal hk (particleLaw I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W))
        (Measure.pi fun _ : Fin k => onePathLawCem I T fIn (canonicalField I f) W)
      ≤ C * (failureRate I N + Real.sqrt ((k : ℝ) / (N : ℝ) ^ (1 / 3 : ℝ)))

open Classical in
/-- The pair occupation `∫_0^{T ∧ ζ} r^{-4} 1_{b ≤ r < D} dt ∈ [0,∞]` of the particles `i, j`, for
the initial configuration `z0`, the noise `w` and a time `ζ`. Here `r` is the distance of the two
positions (modulo the periods). The integrand is `0` for `t ≥ lifetime`; since `ζ ≤ lifetime` in
`OccupationPart`, this default is not used. -/
noncomputable def pairOccupation (I : Interaction) (T : ℝ≥0) {N : ℕ} (b D : ℝ) (i j : Fin N)
    (z0 : Config N) (w : Fin N → C(ℝ≥0, Pos)) (ζ : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t in {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ ENNReal.ofReal t < ζ},
    if h : (t.toNNReal : ℝ≥0∞) < lifetime I w z0 then
      let r : ℝ := Metric.infDist ((solOf I h t i).1 - (solOf I h t j).1) I.geom.periods
      if b ≤ r ∧ r < D then ENNReal.ofReal (r ^ (-4 : ℤ)) else 0
    else 0

/-- **The pair occupation bound** (companion note, L172-176: "`E ∫_0^{T∧ζ} r^{-4}
1_{b ≤ r < D} dt ≲ b^{-1}`", with `b = N^{-2/3}` and `D = N^{-3/8}`, L45-46).

For i.i.d. initial data, every Wiener measure `W` and every `N ≥ 3` there is a measurable time `ζ` of
the initial data, the noise and an independent exponential variable of mean one, with `ζ ≤ ξ_N`,
`P(ζ ≤ T) ≤ C q_N` (`failureRate`), and for every pair `i ≠ j` the expected occupation up to
`T ∧ ζ` is at most `C / b`. -/
def OccupationPart (I : Interaction) (T : ℝ≥0) (C : ℝ) (fIn : Phase → ℝ) : Prop :=
  ∀ W : Measure C(ℝ≥0, Pos), IsWienerMeasure W → ∀ N : ℕ, 3 ≤ N →
    ∃ ζ : (Config N × (Fin N → C(ℝ≥0, Pos))) × ℝ → ℝ≥0∞, Measurable ζ ∧
      (∀ ω, ζ ω ≤ lifetime I ω.1.2 ω.1.1) ∧
      (((Measure.pi fun _ : Fin N => initialMeasure fIn).prod (Measure.pi fun _ : Fin N => W)).prod
          (ProbabilityTheory.expMeasure 1)) {ω | ζ ω ≤ (T : ℝ≥0∞)}
        ≤ ENNReal.ofReal (C * failureRate I N) ∧
      ∀ i j : Fin N, i ≠ j →
        ∫⁻ ω, pairOccupation I T ((N : ℝ) ^ (-(2 / 3 : ℝ))) ((N : ℝ) ^ (-(3 / 8 : ℝ))) i j
            ω.1.1 ω.1.2 (ζ ω)
          ∂(((Measure.pi fun _ : Fin N => initialMeasure fIn).prod (Measure.pi fun _ : Fin N => W)).prod
            (ProbabilityTheory.expMeasure 1))
        ≤ ENNReal.ofReal (C * (N : ℝ) ^ (2 / 3 : ℝ))

/-- **The range `k = o(N^{1/3})`** (companion note, L187-190: "The same block transfer
for symmetric initial laws of bounded total relative entropy applies whenever `k = o(N^{1/3})`").

For every solution `f` with bounded field, every Wiener measure `W`, every family of symmetric
probability initial laws `μ_N` with bounded entropy (`HasBoundedEntropy`, C5), and every
`k = k(N)` with `k N ≤ N` and `k = o(N^{1/3})`, the total variation between the `k`-marginal of the
particle law and `P^{⊗k}` tends to `0`. This is `EntropyCasePart` with `8/25` replaced by `1/3`. -/
def EntropyRangePart (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) : Prop :=
  ∀ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos), IsProbSolution I T fIn f E →
  ∀ W : Measure C(ℝ≥0, Pos), IsWienerMeasure W →
  ∀ μ : ∀ N : ℕ, Measure (Config N), (∀ N : ℕ, IsProbabilityMeasure (μ N)) →
    (∀ N : ℕ, IsSymmetric (μ N)) → HasBoundedEntropy fIn μ →
  ∀ (k : ℕ → ℕ) (hk : ∀ N, k N ≤ N),
    (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) ^ (1 / 3 : ℝ)) →
    Tendsto (fun N : ℕ => tvDist (firstMarginal (hk N) (particleLaw I T (μ N) W))
        (Measure.pi fun _ : Fin (k N) => onePathLawCem I T fIn (canonicalField I f) W))
      atTop (𝓝 0)

/-- The companion note's claims with the same `T, C` structure as `VPFPMainStatement`: for every
interaction, `α > 0`, `Mα`, `Λ`, there are `T > 0` and `C > 0`, chosen before the initial density,
such that for every `f_in` in the class `IsInitialDensity` the path bound, the pair occupation
bound and the range `k = o(N^{1/3})` hold. -/
def OccupationClaim : Prop :=
  ∀ (I : Interaction) (α Mα Λ : ℝ), 0 < α →
    ∃ (T : ℝ≥0) (C : ℝ), 0 < T ∧ 0 < C ∧
      ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
        PathBoundPart I T C fIn ∧ OccupationPart I T C fIn ∧ EntropyRangePart I T fIn

end VPFPChaos

/-! ## `VPFPChaos/Limit/Norms.lean` -/

namespace VPFPChaos

open CoulombCutoff MeasureTheory Metric Set Filter Topology

open scoped NNReal ENNReal

/-- Spatial density of `h : Phase → ℝ`: `ρ_h(y) = ∫ h(y, v) dv`. -/
noncomputable def rhoOf (h : Phase → ℝ) (y : Pos) : ℝ := ∫ v, h (y, v)

end VPFPChaos

/-! ## `VPFPChaos/Limit/Field.lean` -/

namespace VPFPChaos

open CoulombCutoff MeasureTheory Metric Set Filter Topology

open scoped NNReal ENNReal

/-- `∫ K(x - y) ρ(y) dy` over the cell, for a density `ρ` on position space. -/
noncomputable def kconv (I : Interaction) (ρ : Pos → ℝ) (x : Pos) : Pos :=
  ∫ y in I.geom.cell, ρ y • I.K (x - y)

/-- The field generated by a time-dependent phase-space density. -/
noncomputable def fieldOf (I : Interaction) (h : ℝ → Phase → ℝ) : ℝ → Pos → Pos :=
  fun t x => kconv I (rhoOf (h t)) x

end VPFPChaos

/-! ## `VPFPChaos/Remark3/Defs.lean` -/

namespace VPFPChaos

open CoulombCutoff MeasureTheory Set Filter Topology Asymptotics

open VPFPChaos

open scoped NNReal ENNReal

namespace Remark3

/-- The measure with density `h t` on the domain `Ω` (the cell × `ℝ³` on the torus). -/
noncomputable def hDens (G : Geometry) (h : ℝ → Phase → ℝ) (t : ℝ) : Measure Phase :=
  (volume.restrict G.domain).withDensity (fun z => ENNReal.ofReal (h t z))

/-- The curve of measures of `h` with the initial datum at `t = 0`. -/
noncomputable def hFam (I : Interaction) (fIn : Phase → ℝ) (h : ℝ → Phase → ℝ) (t : ℝ) : Measure Phase :=
  if t ≤ 0 then initialMeasure fIn else hDens I.geom h t

/-- **The prescribed solution of Remark 3** (L295-297: "a prescribed smooth probability solution `h` as in
[FW, Thm 1.3], with local `L¹` initial trace"). `h` is smooth for `0 < t < T`, nonnegative, periodic in `x` on the torus,
of unit mass on `Ω`, solves `∂_t h + v·∇_x h + E[h]·∇_v h = σ Δ_v h` (with `E[h] = K * ρ_h`, defined a.e.; the equation is
asked for a.e. `z` at each time, which is all that `E[h] ∈ L¹_loc` gives), and `h_t → f_in` in `L¹_loc` as `t → 0`. -/
structure IsSmoothProbSolution (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) (h : ℝ → Phase → ℝ) : Prop where
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Phase => h p.1 p.2) (Ioo (0 : ℝ) T ×ˢ (univ : Set Phase))
  nonneg : ∀ t ∈ Ioo (0 : ℝ) T, ∀ z, 0 ≤ h t z
  periodic : ∀ t ∈ Ioo (0 : ℝ) T, IsPeriodicPhase I.geom (h t)
  mass : ∀ t ∈ Ioo (0 : ℝ) T, ∫⁻ z in I.geom.domain, ENNReal.ofReal (h t z) = 1
  equation : ∀ t ∈ Ioo (0 : ℝ) T, ∀ᵐ z : Phase,
    deriv (fun s => h s z) t + inner ℝ z.2 (gradient (fun x => h t (x, z.2)) z.1)
      + inner ℝ (fieldOf I h t z.1) (gradient (fun v => h t (z.1, v)) z.2)
      = I.σ * Laplacian.laplacian (fun v => h t (z.1, v)) z.2
  trace : ∀ R : ℝ, Tendsto (fun t => ∫⁻ z in I.geom.domain ∩ {z : Phase | ‖z‖ ≤ R},
      ENNReal.ofReal |h t z - fIn z|) (𝓝[>] 0) (𝓝 0)

/-- The forward equation in the range `k = o(N^{1/3})`: Part (d) of Theorem 1 with `8/25` replaced by `1/3`. -/
def ForwardRangePart (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) : Prop :=
  ∀ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos), IsProbSolution I T fIn f E →
  ∀ μ : ∀ N : ℕ, Measure (Config N), (∀ N : ℕ, IsProbabilityMeasure (μ N)) →
    (∀ N : ℕ, IsSymmetric (μ N)) → HasBoundedEntropy fIn μ →
  ∀ ν : ∀ N : ℕ, ℝ → Measure (Config N), (∀ N : ℕ, IsForwardSol I T (μ N) (ν N)) →
  ∀ (k : ℕ → ℕ) (hk : ∀ N, k N ≤ N),
    (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) ^ (1 / 3 : ℝ)) →
    ∀ ε > 0, ∀ᶠ N in atTop, ∀ t ∈ Set.Icc (0 : ℝ) T,
      tvDist (firstMarginal (hk N) (ν N t)) (Measure.pi fun _ : Fin (k N) => f t) ≤ ε

/-- The statement of the forward range part, as `ForwardStatement`. -/
def ForwardRangeStatement (I : Interaction) (α Mα Λ : ℝ) : Prop :=
  ∃ T0 : ℝ≥0, 0 < T0 ∧ ∀ T : ℝ≥0, 0 < T → T ≤ T0 → ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
    ForwardRangePart I T fIn

end Remark3

end VPFPChaos

/-! ## `VPFPChaos/Remark3/Claims.lean` -/

namespace VPFPChaos

open CoulombCutoff MeasureTheory Set Filter Topology Asymptotics

open VPFPChaos

open scoped NNReal ENNReal

namespace Remark3

/-- **Remark 3** (L295-323). There are `T₁ > 0` and `C_E`, depending only on `(I, α, M_α, Λ)`, such that every prescribed smooth
probability solution `h` with an initial density of the class satisfies, up to `T₁`: `h ≤ ‖f_in‖_∞`, a bound for the tenth moment in
`v`, and a bounded field; and `h` is the probability solution `f` of Theorem 1(a) on every `[0,T']`, `T' < T`, `T' ≤ T₁`. -/
def Remark3Claim : Prop :=
  ∀ (I : Interaction) (α Mα Λ : ℝ), 0 < α →
    ∃ (T₁ : ℝ≥0) (CE : ℝ), 0 < T₁ ∧ 0 ≤ CE ∧ ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
      ∀ (T : ℝ≥0) (h : ℝ → Phase → ℝ), IsSmoothProbSolution I T fIn h →
        (∀ t ∈ Ioo (0 : ℝ) T, t ≤ T₁ → (∀ Λ' : ℝ, 0 < Λ' → Λ' ≤ Λ → (∀ z, fIn z ≤ Λ') → ∀ z, h t z ≤ Λ') ∧
          ∫⁻ z in I.geom.domain, ENNReal.ofReal (‖z.2‖ ^ 10 * h t z) ≤ ENNReal.ofReal CE ∧
          ∀ x, ‖fieldOf I h t x‖ ≤ CE) ∧
        ∀ T' : ℝ≥0, (T' : ℝ) < T → T' ≤ T₁ → ∀ (f : ℝ → Measure Phase) (E : ℝ → Pos → Pos),
          IsProbSolution I T' fIn f E → ∀ t ∈ Ioc (0 : ℝ) T', f t = hDens I.geom h t

/-- **The comparison with a prescribed smooth solution** (L172-176, L295-323): every solution of the forward equation with
symmetric initial laws of bounded entropy converges to `h` in total variation, for `k = o(N^{8/25})` particles, uniformly on `[0,T']`. -/
def Remark3ForwardClaim : Prop :=
  ∀ (I : Interaction) (α Mα Λ : ℝ), 0 < α →
    ∃ T₁ : ℝ≥0, 0 < T₁ ∧ ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
      ∀ (T : ℝ≥0) (h : ℝ → Phase → ℝ), IsSmoothProbSolution I T fIn h →
        ∀ T' : ℝ≥0, (T' : ℝ) < T → T' ≤ T₁ →
          ∀ μ : ∀ N : ℕ, Measure (Config N), (∀ N, IsProbabilityMeasure (μ N)) → (∀ N, IsSymmetric (μ N)) →
            HasBoundedEntropy fIn μ → ∀ ν : ∀ N : ℕ, ℝ → Measure (Config N),
              (∀ N, IsForwardSol I T' (μ N) (ν N)) →
              ∀ (k : ℕ → ℕ) (hk : ∀ N, k N ≤ N),
                (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) ^ (8 / 25 : ℝ)) →
                ∀ ε > 0, ∀ᶠ N in atTop, ∀ t ∈ Icc (0 : ℝ) T',
                  tvDist (firstMarginal (hk N) (ν N t)) (Measure.pi fun _ : Fin (k N) => hFam I fIn h t) ≤ ε

/-- **The forward equation in the range `k = o(N^{1/3})`** (`VPFP-occupation.tex`). -/
def ForwardRangeClaim : Prop :=
  ∀ (I : Interaction) (α Mα Λ : ℝ), 0 < α → ForwardRangeStatement I α Mα Λ

/-- **All the claims** of `VPFP-rev1.tex` and `VPFP-occupation.tex`. -/
theorem vlasov_poisson_fokker_planck_without_cutoff :
    (VPFPMainStatement ∧ RepulsionNoExplosionPart ∧ RepulsiveIIDBoundClaim ∧ OccupationClaim) ∧
      Remark3Claim ∧ Remark3ForwardClaim ∧ ForwardRangeClaim := by
  sorry

end Remark3
end VPFPChaos
