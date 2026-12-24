module
public import ThermalChaos.Setting.Geometry

@[expose] public section
namespace ThermalChaos
open MeasureTheory Set
open scoped ENNReal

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

end ThermalChaos
