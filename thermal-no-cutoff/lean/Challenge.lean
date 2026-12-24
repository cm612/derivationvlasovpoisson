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
# Chaos for thermal data without cutoff, attractive and repulsive Coulomb forces: the statement

This file imports only Mathlib. It contains the definitions which the claims of `Coulomb-attractive.tex` need, and the claims,
and it ends with a deliberate `sorry`: the proofs are in the library `ThermalChaos`, where the definitions have the same names.

The claims are, for the torus and for the harmonic trap in `ℝ³`:

* `GreenClaim`, `ExamplesClaim`: the Green function of the torus exists and is unique; the two examples of thermal data;
* `AttractionClaim`: Theorem `theo:main`;
* `PartitionClaim`, `RepulsionClaim`: Proposition `prop:repulsion`;
* `PathsClaim`: Theorem `theo:paths`; `EncountersClaim` and `EmpiricalClaim`: the two consequences stated after it;
* `MotionClaim`, `FixedMarksClaim`, `LongTimeClaim`, `SharpClaim`: the Remarks `rem:motion`, `rem:fixed`, `rem:time`, `rem:sharp`.

Conventions. Positions on the torus are the representatives in `[0,1)³`, and the equations of motion are solved for lifts to `ℝ³`.
`tvDist` in Mathlib is the total variation norm, twice the supremum over events, hence the division by two. The configurations which
have failed are sent to a cemetery state. The constants depend only on the geometry, `β`, the bound `Cρ` of the density and the time.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Physical space `ℝ³`. -/
abbrev Pos := EuclideanSpace ℝ (Fin 3)

/-- Phase space `ℝ³ × ℝ³`, points `z = (x, v)`. -/
abbrev Phase := Pos × Pos

/-- Configurations of `N` particles in phase space. -/
abbrev Config (N : ℕ) := Fin N → Phase

end CoulombCutoff

namespace ThermalChaos

open MeasureTheory InformationTheory Set ProbabilityTheory
open scoped ENNReal

/-! ## Geometry, Green function, equations of motion -/

abbrev Pos := CoulombCutoff.Pos
abbrev LiftPhase := CoulombCutoff.Phase
abbrev LiftConfig := CoulombCutoff.Config

inductive Geometry where
  | torus
  | trap (omega : ℝ)

def ValidGeometry : Geometry → Prop
  | .torus => True
  | .trap ω => 0 < ω

inductive Sign where
  | attract
  | repel
  deriving DecidableEq

def Sign.val : Sign → ℝ
  | .attract => 1
  | .repel => -1

def cell : Set Pos := {x | ∀ i, 0 ≤ x i ∧ x i < 1}

def positionDomain : Geometry → Set Pos
  | .torus => cell
  | .trap _ => univ

abbrev Position (g : Geometry) := positionDomain g
abbrev Phase (g : Geometry) := Position g × Pos
abbrev Config (g : Geometry) (N : ℕ) := Fin N → Phase g
abbrev KilledPhase (g : Geometry) := Phase g ⊕ Unit
abbrev KilledConfig (g : Geometry) (N : ℕ) := Fin N → KilledPhase g

noncomputable def wrapVec (x : Pos) : Pos :=
  WithLp.toLp 2 (fun i : Fin 3 => x i - (Int.floor (x i) : ℝ))

theorem wrapVec_mem_cell (x : Pos) : wrapVec x ∈ cell := by
  change ∀ i : Fin 3, 0 ≤ x i - (Int.floor (x i) : ℝ) ∧
    x i - (Int.floor (x i) : ℝ) < 1
  intro i
  constructor
  · linarith [Int.floor_le (x i)]
  · linarith [Int.lt_floor_add_one (x i)]

noncomputable def wrap (g : Geometry) (x : Pos) : Position g :=
  match g with
  | .trap _ => ⟨x, mem_univ _⟩
  | .torus => ⟨wrapVec x,wrapVec_mem_cell x⟩

noncomputable def positionMeasure (g : Geometry) : Measure (Position g) :=
  (volume : Measure Pos).comap Subtype.val

noncomputable def phaseMeasure (g : Geometry) : Measure (Phase g) :=
  (positionMeasure g).prod volume

noncomputable def configMeasure (g : Geometry) (N : ℕ) : Measure (Config g N) :=
  Measure.pi (fun _ => phaseMeasure g)

def lift (g : Geometry) (z : Phase g) : LiftPhase := (z.1.val,z.2)

noncomputable def project (g : Geometry) (z : LiftPhase) : Phase g :=
  (wrap g z.1,z.2)

noncomputable def nearRepresentative (x : Pos) : Pos :=
  WithLp.toLp 2 (fun i : Fin 3 => x i - (Int.floor (x i+1/2) : ℝ))

noncomputable def distance (g : Geometry) (x y : Pos) : ℝ :=
  match g with
  | .torus => ‖nearRepresentative (x-y)‖
  | .trap _ => ‖x-y‖

noncomputable def phaseDistance (g : Geometry) (z w : Phase g) : ℝ :=
  distance g z.1.val w.1.val + ‖z.2-w.2‖

def lattice : Set Pos := {x | ∀ i, ∃ n : ℤ, x i = (n : ℝ)}

def singularSet : Geometry → Set Pos
  | .torus => lattice
  | .trap _ => {0}

def Periodic (h : Pos → ℝ) : Prop :=
  ∀ x k : Pos, k ∈ lattice → h (x+k) = h x

noncomputable def invRadius (x : Pos) : ℝ := ‖x‖⁻¹

noncomputable def laplacian (h : Pos → ℝ) (x : Pos) : ℝ :=
  ∑ i, fderiv ℝ (fun y => fderiv ℝ h y (EuclideanSpace.single i 1)) x
    (EuclideanSpace.single i 1)

/-- Exactly the periodic Green function characterized by distributional
equation, local singularity and zero mean. Value 0 on lattice is a
convention on a null set, not a finite physical interaction. -/
structure TorusGreenSpec (G : Pos → ℝ) : Prop where
  measurable : Measurable G
  periodic : Periodic G
  diagonal : ∀ x ∈ lattice, G x = 0
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) G latticeᶜ
  integrable_cell : IntegrableOn G cell volume
  zero_mean : (∫ x in cell, G x) = 0
  distribution : ∀ φ : Pos → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → Periodic φ →
    (∫ x in cell, G x * (-laplacian φ x)) = 4 * Real.pi * (φ 0 - (∫ x in cell, φ x))
  singular : ∃ R : ℝ, 0 < R ∧ R < 1/2 ∧ ∃ h : Pos → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) h ∧ ∀ x, 0 < ‖x‖ → ‖x‖ < R → G x = invRadius x + h x

noncomputable def torusGreen : Pos → ℝ := by
  classical
  exact if h : ∃ G, TorusGreenSpec G then Classical.choose h else fun _ => 0

noncomputable def green (g : Geometry) : Pos → ℝ :=
  match g with
  | .torus => torusGreen
  | .trap _ => invRadius

noncomputable def W (g : Geometry) (x : Pos) : ℝ :=
  match g with
  | .torus => 0
  | .trap ω => ω^2 * ‖x‖^2 / 2

noncomputable def q (N : ℕ) : ℝ := (N : ℝ)⁻¹

def distinct {N : ℕ} (g : Geometry) (Z : LiftConfig N) : Prop :=
  ∀ i j : Fin N, i ≠ j → (Z i).1 - (Z j).1 ∉ singularSet g

noncomputable def particleAcceleration (g : Geometry) (s : Sign) {N : ℕ}
    (Z : LiftConfig N) (i : Fin N) : Pos :=
  -gradient (W g) (Z i).1 + (s.val * q N) •
    ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), gradient (green g) ((Z i).1-(Z j).1)

noncomputable def particleField (g : Geometry) (s : Sign) {N : ℕ}
    (Z : LiftConfig N) : LiftConfig N :=
  fun i => ((Z i).2,particleAcceleration g s Z i)

/-! ## Thermal data and the reference flow -/

def probabilityDensity (g : Geometry) (C : ℝ) (ρ : Position g → ℝ) : Prop :=
  Measurable ρ ∧ (∀ᵐ x ∂positionMeasure g, 0 ≤ ρ x ∧ ρ x ≤ C) ∧
    Integrable ρ (positionMeasure g) ∧ (∫ x, ρ x ∂positionMeasure g) = 1

noncomputable def mu (g : Geometry) (ρ : Position g → ℝ) : Measure (Position g) :=
  (positionMeasure g).withDensity (fun x => ENNReal.ofReal (ρ x))

noncomputable def potential (g : Geometry) (ρ : Position g → ℝ) (x : Pos) : ℝ :=
  ∫ y, green g (x-y.val) ∂mu g ρ

noncomputable def thermalShape (g : Geometry) (s : Sign) (β : ℝ)
    (ρ : Position g → ℝ) (x : Pos) : ℝ :=
  Real.exp (-β * (W g x - s.val * potential g ρ x))

noncomputable def thermalNorm (g : Geometry) (s : Sign) (β : ℝ)
    (ρ : Position g → ℝ) : ℝ :=
  ∫ x, thermalShape g s β ρ x.val ∂positionMeasure g

noncomputable def canonicalRho (g : Geometry) (s : Sign) (β : ℝ)
    (ρ : Position g → ℝ) (x : Pos) : ℝ :=
  thermalShape g s β ρ x / thermalNorm g s β ρ

/-- The paper's bounded-density assumption and Gibbs equation, a.e. with
a finite positive normalization. No assumed field smoothness or reference flow. -/
structure Equilibrium (g : Geometry) (s : Sign) (β C : ℝ) (ρ : Position g → ℝ) : Prop where
  density : probabilityDensity g C ρ
  gibbs : ∀ᵐ x ∂positionMeasure g, ρ x = canonicalRho g s β ρ x.val

noncomputable def maxwell (β : ℝ) (v : Pos) : ℝ :=
  (β/(2*Real.pi))^(3/2 : ℝ) * Real.exp (-β*‖v‖^2/2)

noncomputable def thermalDensity (g : Geometry) (β : ℝ) (ρ : Position g → ℝ)
    (z : Phase g) : ℝ := ρ z.1 * maxwell β z.2

noncomputable def phaseLaw (g : Geometry) (β : ℝ) (ρ : Position g → ℝ) :
    Measure (Phase g) :=
  (phaseMeasure g).withDensity (fun z => ENNReal.ofReal (thermalDensity g β ρ z))

noncomputable def initialLaw (g : Geometry) (β : ℝ) (ρ : Position g → ℝ) (N : ℕ) :
    Measure (Config g N) := Measure.pi (fun _ => phaseLaw g β ρ)

noncomputable def E (g : Geometry) (s : Sign) (ρ : Position g → ℝ) (x : Pos) : Pos :=
  -gradient (W g) x + s.val • gradient (potential g ρ) x

def IsReferenceTrajectory (g : Geometry) (s : Sign) (ρ : Position g → ℝ)
    (z : LiftPhase) (γ : ℝ → LiftPhase) : Prop :=
  γ 0 = z ∧ ∀ t, HasDerivAt γ ((γ t).2,E g s ρ (γ t).1) t

noncomputable def referenceLift (g : Geometry) (s : Sign) (ρ : Position g → ℝ)
    (t : ℝ) (z : LiftPhase) : LiftPhase := by
  classical
  exact if h : ∃ γ, IsReferenceTrajectory g s ρ z γ then Classical.choose h t else z

noncomputable def referenceFlow (g : Geometry) (s : Sign) (ρ : Position g → ℝ)
    (t : ℝ) (z : Phase g) : Phase g := project g (referenceLift g s ρ t (lift g z))

/-! ## The particle flow with its lifetime, laws, marginals, conditioning -/

/-- F1: local trajectories in the Euclidean lift; only positive survival length used.
    All collision tests use the lattice in torus geometry. -/
def TrajectoryOn {N : ℕ} (g : Geometry) (s : Sign) (Z : LiftConfig N)
    (S : ℝ) (γ : ℝ → LiftConfig N) : Prop :=
  0 < S ∧ γ 0 = Z ∧ ContinuousOn γ (Icc 0 S) ∧
    ∀ t ∈ Icc 0 S, distinct g (γ t) ∧
      HasDerivWithinAt γ (particleField g s (γ t)) (Icc 0 S) t

noncomputable def lifetime {N : ℕ} (g : Geometry) (s : Sign) (Z : Config g N) : ℝ≥0∞ :=
  sSup {r | ∃ S : ℝ, r = ENNReal.ofReal S ∧
    ∃ γ, TrajectoryOn g s (fun i => lift g (Z i)) S γ}

def survives {N : ℕ} (g : Geometry) (s : Sign) (t : ℝ) (Z : Config g N) : Prop :=
  0 ≤ t ∧ ∃ S : ℝ, t < S ∧ ∃ γ, TrajectoryOn g s (fun i => lift g (Z i)) S γ

noncomputable def liveLift {N : ℕ} (g : Geometry) (s : Sign) (t : ℝ)
    (Z : Config g N) : LiftConfig N := by
  classical
  exact if h : survives g s t Z then Classical.choose (Classical.choose_spec h.2).2 t
    else fun i => lift g (Z i)

noncomputable def liveFlow {N : ℕ} (g : Geometry) (s : Sign) (t : ℝ)
    (Z : Config g N) : Config g N := fun i => project g (liveLift g s t Z i)

noncomputable def killedFlow {N : ℕ} (g : Geometry) (s : Sign) (t : ℝ)
    (Z : Config g N) : KilledConfig g N := by
  classical
  exact if survives g s t Z then fun i => Sum.inl (liveFlow g s t Z i)
    else fun _ => Sum.inr ()

noncomputable def Q (g : Geometry) (β : ℝ) (ρ : Position g → ℝ) (N : ℕ) :
    Measure (KilledConfig g N) :=
  Measure.pi (fun _ => (phaseLaw g β ρ).map Sum.inl)

noncomputable def F (g : Geometry) (s : Sign) (β : ℝ) (ρ : Position g → ℝ)
    (N : ℕ) (t : ℝ) : Measure (KilledConfig g N) :=
  (initialLaw g β ρ N).map (killedFlow g s t)

noncomputable def conditioned {α : Type*} [MeasurableSpace α] (P : Measure α)
    (G : Set α) : Measure α := (P G)⁻¹ • P.restrict G

noncomputable def conditionalF (g : Geometry) (s : Sign) (β : ℝ) (ρ : Position g → ℝ)
    {N : ℕ} (G : Set (Config g N)) (t : ℝ) : Measure (KilledConfig g N) :=
  (conditioned (initialLaw g β ρ N) G).map (killedFlow g s t)

def SymmetricEvent (g : Geometry) {N : ℕ} (G : Set (Config g N)) : Prop :=
  ∀ (π : Equiv.Perm (Fin N)) Z, Z ∈ G ↔ (fun i => Z (π i)) ∈ G

noncomputable def marginal (g : Geometry) {N k : ℕ} (hk : k ≤ N)
    (P : Measure (KilledConfig g N)) : Measure (KilledConfig g k) :=
  P.map (fun Z i => Z (Fin.castLE hk i))

noncomputable def rowMean {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (h : α → α → ℝ) (x : α) : ℝ := ∫ y, h x y ∂ν

noncomputable def centered {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (h : α → α → ℝ) (x y : α) : ℝ :=
  h x y - rowMean ν h x - rowMean ν h y + ∫ z, rowMean ν h z ∂ν

noncomputable def Bkernel {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (h : α → α → ℝ) (N : ℕ) {n : ℕ} (X : Fin n → α) : ℝ :=
  q N * ∑ i, ∑ j ∈ Finset.Ioi i, centered ν h (X i) (X j)

noncomputable def BG (g : Geometry) (ρ : Position g → ℝ) {N : ℕ}
    (X : Fin N → Position g) : ℝ :=
  Bkernel (mu g ρ) (fun x y => green g (x.val-y.val)) N X

/-- Actual attractor good initial event and uniform-in-time entropy on the killed space. -/
def AttractionConclusion (g : Geometry) (β T C α : ℝ) (ρ : Position g → ℝ)
    (N : ℕ) : Prop :=
  ∃ G : Set (Config g N), MeasurableSet G ∧ SymmetricEvent g G ∧
    (∀ Z ∈ G, ENNReal.ofReal T < lifetime g .attract Z) ∧
    0 < initialLaw g β ρ N G ∧
    initialLaw g β ρ N Gᶜ ≤ ENNReal.ofReal (C*(N:ℝ)^(-α)) ∧
    (∀ t ∈ Icc 0 T, klDiv (conditionalF g .attract β ρ G t) (Q g β ρ N) ≤ ENNReal.ofReal C) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ N, ∀ t ∈ Icc 0 T,
      tvDist (marginal g hk (F g .attract β ρ N t)) (Q g β ρ k) / 2 ≤
        C*(Real.sqrt ((k:ℝ)/N)+(N:ℝ)^(-α))

noncomputable def pathError (g : Geometry) (s : Sign) (ρ : Position g → ℝ)
    {N : ℕ} (T : ℝ) (Z : Config g N) : ℝ :=
  q N * ∑ i,
    ((sSup {r | ∃ t ∈ Icc 0 T, r =
        phaseDistance g (liveFlow g s t Z i) (referenceFlow g s ρ t (Z i))}) +
      (∫ t in Icc 0 T, ‖particleAcceleration g s (liveLift g s t Z) i -
        E g s ρ (referenceFlow g s ρ t (Z i)).1.val‖))

def pathBad (g : Geometry) (s : Sign) (ρ : Position g → ℝ)
    {N : ℕ} (T C : ℝ) (Z : Config g N) : Prop :=
  ¬ survives g s T Z ∨ pathError g s ρ T Z > C * (N:ℝ)^(-1/3 : ℝ)

def closeBad (g : Geometry) (s : Sign) {N : ℕ} (T b : ℝ)
    (Z : Config g N) : Prop :=
  ¬ survives g s T Z ∨ ∃ t ∈ Icc 0 T, ∃ i j : Fin N, i ≠ j ∧
    distance g (liveFlow g s t Z i).1.val (liveFlow g s t Z j).1.val ≤ b

def taggedBad (g : Geometry) (s : Sign) {N : ℕ} (i : Fin N) (T b : ℝ)
    (Z : Config g N) : Prop :=
  ¬ survives g s T Z ∨ ∃ t ∈ Icc 0 T, ∃ j : Fin N, i ≠ j ∧
    distance g (liveFlow g s t Z i).1.val (liveFlow g s t Z j).1.val ≤ b

/-! ## Prescribed positions, times, paths, moving profiles -/

/-- Law of `N` positions of which the first `k` coordinates are prescribed to the values
`x 0, ..., x (k-1)` and the remaining ones are i.i.d. `mu`.  Explicit product integrals replace
conditional expectations given `X_1,...,X_k` (AUDIT E16).  Entries `x i` with `k ≤ i` are unused. -/
noncomputable def markedLaw (g : Geometry) (ρ : Position g → ℝ) (k : ℕ) {N : ℕ}
    (x : Fin N → Position g) : Measure (Fin N → Position g) :=
  Measure.pi fun i => if (i : ℕ) < k then Measure.dirac (x i) else mu g ρ

/-- The prescribed positions (first `k` indices) are pairwise distinct in the periodic metric.
Needed wherever the Coulomb kernel itself is evaluated on two prescribed marks. -/
def MarksDistinct (g : Geometry) (k : ℕ) {N : ℕ} (x : Fin N → Position g) : Prop :=
  ∀ i j : Fin N, i ≠ j → (i : ℕ) < k → (j : ℕ) < k →
    0 < distance g (x i).val (x j).val

/-- `T_N = (2A)^{-1} log log N` (TeX L754), so that `e^{A T_N} = √(log N)` for `N ≥ 3`. -/
noncomputable def Tlong (A : ℝ) (N : ℕ) : ℝ := (2 * A)⁻¹ * Real.log (Real.log N)

/-- The path of particle `i` (continuous lift, `liveLift`; meaningful while alive). -/
noncomputable def livePath (g : Geometry) (s : Sign) {N : ℕ} (Z : Config g N) (i : Fin N) :
    ℝ → LiftPhase := fun t => liveLift g s t Z i

/-- The reference path started at the same initial lift (coupling at time `0`). -/
noncomputable def refPath (g : Geometry) (s : Sign) (ρ : Position g → ℝ) (z : Phase g) :
    ℝ → LiftPhase := fun t => referenceLift g s ρ t (lift g z)

/-- Sup distance of two paths on `[0,T]` in `ℝ≥0∞`: sum of position and velocity distances of the
lifts (a genuine supremum, no junk value for unbounded sets). -/
noncomputable def pathDist (T : ℝ) (γ γ' : ℝ → LiftPhase) : ℝ≥0∞ :=
  ⨆ t ∈ Icc 0 T, ENNReal.ofReal (‖(γ t).1 - (γ' t).1‖ + ‖(γ t).2 - (γ' t).2‖)

/-- Bounded-Lipschitz functionals on paths for the sup distance. -/
def PathBL (T L : ℝ) (Φ : (ℝ → LiftPhase) → ℝ) : Prop :=
  (∀ γ, |Φ γ| ≤ 1) ∧ ∀ γ γ', ENNReal.ofReal |Φ γ - Φ γ'| ≤ ENNReal.ofReal L * pathDist T γ γ'

/-- `ä` as a function of `a`: `-ω² a` in the trap, `0` on the torus (TeX L204-205). -/
noncomputable def profileAcc (g : Geometry) (a : Pos) : Pos :=
  match g with
  | .trap ω => (-(ω^2)) • a
  | .torus => 0

/-- `a : ℝ → Pos` with velocity `a'`, solving `ä = -ω² a` (trap) or `ä = 0` (torus). -/
structure MotionProfile (g : Geometry) (a a' : ℝ → Pos) : Prop where
  deriv_a : ∀ t, HasDerivAt a (a' t) t
  deriv_a' : ∀ t, HasDerivAt a' (profileAcc g (a t)) t

/-- Common translation of a phase point (positions wrapped to the cell on the torus). -/
noncomputable def shiftPhase (g : Geometry) (b u : Pos) (z : Phase g) : Phase g :=
  (wrap g (z.1.val + b), z.2 + u)

noncomputable def shiftConfig (g : Geometry) {N : ℕ} (b u : Pos) (Z : Config g N) : Config g N :=
  fun i => shiftPhase g b u (Z i)

/-- Translation on killed configurations; the cemetery is fixed. -/
noncomputable def shiftKilled (g : Geometry) {N : ℕ} (b u : Pos) (Z : KilledConfig g N) :
    KilledConfig g N :=
  fun i => Sum.map (shiftPhase g b u) id (Z i)

/-- The moving profile data (TeX L206-208): the reference law at time `t` is `f_t^{⊗N}`, the image of
the static one under the translation. -/
noncomputable def movingInitial (g : Geometry) (β : ℝ) (ρ : Position g → ℝ) (N : ℕ)
    (a a' : ℝ → Pos) : Measure (Config g N) :=
  (initialLaw g β ρ N).map (shiftConfig g (a 0) (a' 0))

noncomputable def movingReference (g : Geometry) (β : ℝ) (ρ : Position g → ℝ) (N : ℕ)
    (a a' : ℝ → Pos) (t : ℝ) : Measure (KilledConfig g N) :=
  (Q g β ρ N).map (shiftKilled g (a t) (a' t))

/-- The path error of the moving system (TeX L203-210): particles of the shifted initial law, reference
trajectory the translate `S_t φ_t(Z_i(0))`, reference field `E_t(x) = E(x - a(t)) + ä(t)`.  Same form as
`pathError` (periodic distance, same initial point: coupling at time `0`). -/
noncomputable def movingPathError (g : Geometry) (s : Sign) (ρ : Position g → ℝ) {N : ℕ}
    (a a' : ℝ → Pos) (T : ℝ) (Z : Config g N) : ℝ :=
  q N * ∑ i,
    ((sSup {r | ∃ t ∈ Icc 0 T, r = phaseDistance g
        (liveFlow g s t (shiftConfig g (a 0) (a' 0) Z) i)
        (shiftPhase g (a t) (a' t) (referenceFlow g s ρ t (Z i)))}) +
      (∫ t in Icc 0 T, ‖particleAcceleration g s
          (liveLift g s t (shiftConfig g (a 0) (a' 0) Z)) i -
        (E g s ρ ((shiftPhase g (a t) (a' t) (referenceFlow g s ρ t (Z i))).1.val - a t) +
          profileAcc g (a t))‖))

/-! ## The claims -/

/-- The Green function of the torus: there is exactly one function with the properties of `TorusGreenSpec`. -/
def GreenClaim : Prop := ∃! G, TorusGreenSpec G

/-- The two examples of thermal data: the constant density on the torus, and a trap with `β ω² = 1` and `β` small. -/
def ExamplesClaim : Prop :=
  (∀ (s : Sign) (β : ℝ), 0 < β → Equilibrium .torus s β 1 (fun _ => 1)) ∧
  ∀ s : Sign, ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, 0 < β → β ≤ β₀ → ∃ ω : ℝ, 0 < ω ∧ β * ω ^ 2 = 1 ∧
    ∃ ρ : Position (.trap ω) → ℝ, Equilibrium (.trap ω) s β 2 ρ ∧ ∀ x, ρ x ≤ 2 * maxwell 1 x.val

/-- Theorem `theo:main` (attraction). -/
def AttractionClaim : Prop :=
  ∀ (g : Geometry), ValidGeometry g → ∀ β Cρ T : ℝ, 0 < β → 0 < Cρ → 0 < T →
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∃ N₀ : ℕ, ∀ ρ, Equilibrium g .attract β Cρ ρ →
      ∀ N ≥ N₀, 2 ≤ N → AttractionConclusion g β T C α ρ N

/-- Proposition `prop:repulsion`, first part, `eq:partition`: any bounded density. -/
def PartitionClaim : Prop :=
  ∀ (g : Geometry), ValidGeometry g → ∀ Cρ : ℝ, 0 < Cρ →
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 2 ≤ N → ∀ s : ℝ, 0 ≤ s →
      Integrable (fun X : Fin N → Position g => Real.exp (-s * BG g ρ X)) (Measure.pi fun _ => mu g ρ) ∧
      0 ≤ Real.log (∫ X : Fin N → Position g, Real.exp (-s * BG g ρ X) ∂(Measure.pi fun _ => mu g ρ)) ∧
      Real.log (∫ X : Fin N → Position g, Real.exp (-s * BG g ρ X) ∂(Measure.pi fun _ => mu g ρ)) ≤
        C * min (s ^ 2) (s ^ (3 / 2 : ℝ))

/-- Proposition `prop:repulsion`, second part: global flow, entropy and marginals, uniformly in time. -/
def RepulsionClaim : Prop :=
  ∀ (g : Geometry), ValidGeometry g → ∀ β Cρ : ℝ, 0 < β → 0 < Cρ →
    ∃ C : ℝ, 0 < C ∧ ∀ ρ, Equilibrium g .repel β Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      (∀ Z : Config g N, distinct g (fun i => lift g (Z i)) → lifetime g .repel Z = ⊤) ∧
      (∀ t ≥ 0, klDiv (F g .repel β ρ N t) (Q g β ρ N) ≤ ENNReal.ofReal C) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ N, ∀ t ≥ 0,
        tvDist (marginal g hk (F g .repel β ρ N t)) (Q g β ρ k) / 2 ≤ C * Real.sqrt ((k : ℝ) / N)

/-- Theorem `theo:paths`: `eq:paths`, `eq:min` and `eq:tag`; failure before or at `T` is in every event. -/
def PathsClaim : Prop :=
  ∀ (g : Geometry), ValidGeometry g → ∀ (s : Sign) (β Cρ T : ℝ), 0 < β → 0 < Cρ → 0 < T →
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∃ N₀ : ℕ, ∀ ρ, Equilibrium g s β Cρ ρ →
      (∀ N ≥ N₀, 2 ≤ N →
        initialLaw g β ρ N {Z | pathBad g s ρ T C Z} ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-α))) ∧
      ∀ N : ℕ, 2 ≤ N →
        (∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          initialLaw g β ρ N {Z | closeBad g s T (δ / N) Z} ≤ ENNReal.ofReal (C * (δ + (N : ℝ)⁻¹) ^ α)) ∧
        ∀ (i : Fin N) (b : ℝ), 0 < b →
          initialLaw g β ρ N {Z | taggedBad g s i T b Z} ≤
            ENNReal.ofReal (C * ((N : ℝ) * b ^ 2 + (N : ℝ) ^ (-α)))

/-- After Theorem `theo:paths`: no close encounter at distance `o(1/N)` for the system, `o(N^{-1/2})` for one particle. -/
def EncountersClaim : Prop :=
  ∀ (g : Geometry), ValidGeometry g → ∀ (s : Sign) (β Cρ T : ℝ), 0 < β → 0 < Cρ → 0 < T → ∀ ε : ℝ, 0 < ε →
    ∃ δ₀ η : ℝ, 0 < δ₀ ∧ 0 < η ∧ ∃ N₁ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, N₁ ≤ N → 2 ≤ N →
        (∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → initialLaw g β ρ N {Z | closeBad g s T (δ / N) Z} ≤ ENNReal.ofReal ε) ∧
        ∀ (i : Fin N) (b : ℝ), 0 < b → b ≤ η * (N : ℝ) ^ (-(1 / 2 : ℝ)) →
          initialLaw g β ρ N {Z | taggedBad g s i T b Z} ≤ ENNReal.ofReal ε

/-- After Theorem `theo:paths`: the empirical measure on trajectories tends in probability to the law of the reference
trajectory, tested with bounded Lipschitz functionals for the uniform distance. -/
def EmpiricalClaim : Prop :=
  ∀ (g : Geometry), ValidGeometry g → ∀ (s : Sign) (β Cρ T L : ℝ), 0 < β → 0 < Cρ → 0 < T → 0 ≤ L → ∀ ε : ℝ, 0 < ε →
    ∃ N₁ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₁ ≤ N → 2 ≤ N →
      ∀ Φ : (ℝ → LiftPhase) → ℝ, PathBL T L Φ →
        AEStronglyMeasurable (fun z : Phase g => Φ (refPath g s ρ z)) (phaseLaw g β ρ) →
        initialLaw g β ρ N {Z | ε < |(q N * ∑ i, Φ (livePath g s Z i)) -
          ∫ z, Φ (refPath g s ρ z) ∂phaseLaw g β ρ|} ≤ ENNReal.ofReal ε

/-! ### Remark `rem:motion`: moving profiles -/

/-- The conclusion of Theorem `theo:main` for the moving profile. -/
def MovingAttractionConclusion (g : Geometry) (β T C α : ℝ) (ρ : Position g → ℝ) (a a' : ℝ → Pos) (N : ℕ) : Prop :=
  ∃ G : Set (Config g N), MeasurableSet G ∧ SymmetricEvent g G ∧
    (∀ Z ∈ G, ENNReal.ofReal T < lifetime g .attract Z) ∧
    0 < movingInitial g β ρ N a a' G ∧
    movingInitial g β ρ N a a' Gᶜ ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-α)) ∧
    (∀ t ∈ Icc 0 T, klDiv ((conditioned (movingInitial g β ρ N a a') G).map (killedFlow g .attract t))
      (movingReference g β ρ N a a' t) ≤ ENNReal.ofReal C) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ N, ∀ t ∈ Icc 0 T,
      tvDist (marginal g hk ((movingInitial g β ρ N a a').map (killedFlow g .attract t)))
        (movingReference g β ρ k a a' t) / 2 ≤ C * (Real.sqrt ((k : ℝ) / N) + (N : ℝ) ^ (-α))

/-- Remark `rem:motion`: the conclusions for the profiles `f(x - a(t), v - ȧ(t))`, with the same constants for all `a`. -/
def MotionClaim : Prop :=
  ∀ (g : Geometry), ValidGeometry g → ∀ β Cρ T : ℝ, 0 < β → 0 < Cρ → 0 < T →
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∃ N₀ : ℕ, ∀ (a a' : ℝ → Pos), MotionProfile g a a' →
      (∀ ρ, Equilibrium g .attract β Cρ ρ → ∀ N ≥ N₀, 2 ≤ N → MovingAttractionConclusion g β T C α ρ a a' N) ∧
      (∀ ρ, Equilibrium g .repel β Cρ ρ → ∀ N : ℕ, 2 ≤ N → ∀ t ≥ 0,
        klDiv ((movingInitial g β ρ N a a').map (killedFlow g .repel t)) (movingReference g β ρ N a a' t) ≤
          ENNReal.ofReal C ∧
        ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ N,
          tvDist (marginal g hk ((movingInitial g β ρ N a a').map (killedFlow g .repel t)))
            (movingReference g β ρ k a a' t) / 2 ≤ C * Real.sqrt ((k : ℝ) / N)) ∧
      ∀ s ρ, Equilibrium g s β Cρ ρ →
        (∀ N ≥ N₀, 2 ≤ N →
          initialLaw g β ρ N {Z | ¬ survives g s T (shiftConfig g (a 0) (a' 0) Z) ∨
            movingPathError g s ρ a a' T Z > C * (N : ℝ) ^ (-1 / 3 : ℝ)} ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-α))) ∧
        ∀ N : ℕ, 2 ≤ N →
          (∀ δ : ℝ, 0 < δ → δ ≤ 1 →
            movingInitial g β ρ N a a' {Z | closeBad g s T (δ / N) Z} ≤ ENNReal.ofReal (C * (δ + (N : ℝ)⁻¹) ^ α)) ∧
          ∀ (i : Fin N) (b : ℝ), 0 < b →
            movingInitial g β ρ N a a' {Z | taggedBad g s i T b Z} ≤
              ENNReal.ofReal (C * ((N : ℝ) * b ^ 2 + (N : ℝ) ^ (-α)))

/-- Remark `rem:fixed`: `eq:partition` with a fixed number of prescribed distinct positions. -/
def FixedMarksClaim : Prop :=
  ∀ (g : Geometry), ValidGeometry g → ∀ Cρ : ℝ, 0 < Cρ → ∀ s : ℝ, 0 ≤ s → ∀ k : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, 2 ≤ N → k ≤ N → ∀ x : Fin N → Position g, MarksDistinct g k x →
        ∫⁻ X, ENNReal.ofReal (Real.exp (-s * BG g ρ X)) ∂markedLaw g ρ k x ≤ ENNReal.ofReal C

/-- Remark `rem:time`: attraction up to the time `(2A)⁻¹ log log N`, for `k = o(N / √log N)`. -/
def LongTimeClaim : Prop :=
  ∀ (g : Geometry), ValidGeometry g → ∀ β Cρ : ℝ, 0 < β → 0 < Cρ →
    ∃ A : ℝ, 0 < A ∧
      (∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ N₁ : ℕ, ∀ ρ : Position g → ℝ,
        Equilibrium g .attract β Cρ ρ → ∀ N : ℕ, N₁ ≤ N → 3 ≤ N →
          ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ N, (k : ℝ) * Real.sqrt (Real.log N) ≤ η * N →
            ∀ t ∈ Icc 0 (Tlong A N), tvDist (marginal g hk (F g .attract β ρ N t)) (Q g β ρ k) / 2 ≤ ε) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ ρ : Position g → ℝ,
        Equilibrium g .attract β Cρ ρ → ∀ N : ℕ, N₁ ≤ N → 3 ≤ N →
          ∃ G : Set (Config g N), MeasurableSet G ∧ SymmetricEvent g G ∧
            (∀ Z ∈ G, ENNReal.ofReal (Tlong A N) < lifetime g .attract Z) ∧
            initialLaw g β ρ N Gᶜ ≤ ENNReal.ofReal ε ∧
            ∀ t ∈ Icc 0 (Tlong A N),
              klDiv (conditionalF g .attract β ρ G t) (Q g β ρ N) ≤ ENNReal.ofReal (C * Real.sqrt (Real.log N))

/-- The acceleration term of `eq:paths` alone. -/
noncomputable def accelerationError (g : Geometry) (s : Sign) (ρ : Position g → ℝ) {N : ℕ} (T : ℝ) (Z : Config g N) : ℝ :=
  q N * ∑ i, ∫ t in Icc 0 T, ‖particleAcceleration g s (liveLift g s t Z) i -
    E g s ρ (referenceFlow g s ρ t (Z i)).1.val‖

/-- Remark `rem:sharp`: the order `N^{-1/3}` is attained by the acceleration term alone. -/
def SharpClaim : Prop :=
  ∀ (g : Geometry), ValidGeometry g → ∀ (s : Sign) (β Cρ T : ℝ), 0 < β → 0 < Cρ → 0 < T →
    ∃ c C α : ℝ, 0 < c ∧ 0 < C ∧ 0 < α ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        initialLaw g β ρ N {Z | ¬ survives g s T Z ∨ accelerationError g s ρ T Z < c * (N : ℝ) ^ (-1 / 3 : ℝ)} ≤
          ENNReal.ofReal (C * (N : ℝ) ^ (-α))

/-- All the claims. -/
theorem thermal_claims :
    GreenClaim ∧ ExamplesClaim ∧ AttractionClaim ∧ PartitionClaim ∧ RepulsionClaim ∧ PathsClaim ∧ EncountersClaim ∧
      EmpiricalClaim ∧ MotionClaim ∧ FixedMarksClaim ∧ LongTimeClaim ∧ SharpClaim := by
  sorry

end ThermalChaos
