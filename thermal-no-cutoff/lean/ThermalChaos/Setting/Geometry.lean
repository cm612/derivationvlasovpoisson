module

public import CoulombCutoff.Setting.Densities
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-! Part E. Positions are actual canonical torus representatives, not lifted
probability laws. All differentiation is on lifts; the maps to the canonical
cell and periodic distance are proved in K1. -/

@[expose] public section
namespace ThermalChaos

open MeasureTheory Set
open scoped ENNReal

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

end ThermalChaos
