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

/-- S2/S4: probability from the density normalization, without equilibrium. -/
theorem mu_probability (g : Geometry) (C : ℝ) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g C ρ) : IsProbabilityMeasure (mu g ρ) := by
  sorry

/-- S2: finite positive normalizer follows from mass/boundedness and confinement
or the compact cell; it is not an added Gibbs hypothesis. -/
theorem thermalNorm_facts (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (β C : ℝ) (hβ : 0 < β) (hC : 0 < C) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g C ρ) :
    Integrable (fun x : Position g => thermalShape g s β ρ x.val) (positionMeasure g) ∧
      0 < thermalNorm g s β ρ := by
  sorry

/-- S2: finite uniform potential and gradient for bounded density, independent of sign. -/
theorem potential_bounds (g : Geometry) (hg : ValidGeometry g) (C : ℝ) (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ ρ : Position g → ℝ, probabilityDensity g C ρ →
      ContDiff ℝ 1 (potential g ρ) ∧ (∀ x,
        Integrable (fun y => gradient (green g) (x-y.val)) (mu g ρ) ∧
        gradient (potential g ρ) x = ∫ y, gradient (green g) (x-y.val) ∂mu g ρ) ∧ ∀ x,
        |potential g ρ x| + ‖gradient (potential g ρ) x‖ ≤ B := by
  sorry

/-- S2: no smoothness hypothesis. The canonical Gibbs representative is positive,
C² and its potential's Hessian is uniformly bounded; Maxwell normalization exact. -/
theorem equilibrium_regular (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (β C : ℝ) (hβ : 0 < β) (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ ρ, Equilibrium g s β C ρ →
      ContDiff ℝ 2 (canonicalRho g s β ρ) ∧
      (∀ x, 0 < canonicalRho g s β ρ x) ∧
      ContDiff ℝ 2 (potential g ρ) ∧
      (∀ x, ‖fderiv ℝ (E g s ρ) x‖ ≤ B) ∧
      Integrable (maxwell β) volume ∧ (∫ v, maxwell β v) = 1 ∧
      IsProbabilityMeasure (phaseLaw g β ρ) ∧
      (∀ z : LiftPhase,
        fderiv ℝ (fun w : LiftPhase =>
          canonicalRho g s β ρ w.1 * maxwell β w.2) z (z.2,E g s ρ z.1) = 0) := by
  sorry

/-- S2: constructed global reference flow, with actual stationary law. -/
theorem referenceFlow_facts (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (β C : ℝ) (hβ : 0 < β) (hC : 0 < C) (ρ : Position g → ℝ)
    (heq : Equilibrium g s β C ρ) :
    (∀ z, ∃! γ, IsReferenceTrajectory g s ρ z γ) ∧
    Continuous (fun p : ℝ × LiftPhase => referenceLift g s ρ p.1 p.2) ∧
    (∀ t, Measurable (referenceFlow g s ρ t) ∧
      MeasurePreserving (referenceFlow g s ρ t) (phaseLaw g β ρ) (phaseLaw g β ρ)) := by
  sorry

/-- S3: uniform equilibrium on the actual torus, any β and either sign. -/
theorem torus_equilibrium (s : Sign) (β : ℝ) (hβ : 0 < β) :
    Equilibrium .torus s β 1 (fun _ => 1) := by
  sorry

/-- S3: small-β example in the harmonic trap, not a standing existence assumption. -/
theorem trap_equilibrium_example (s : Sign) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, 0 < β → β ≤ β₀ →
      ∃ ω : ℝ, 0 < ω ∧ β*ω^2=1 ∧
        ∃ ρ : Position (.trap ω) → ℝ, Equilibrium (.trap ω) s β 2 ρ ∧
          ∀ x, ρ x ≤ 2 * maxwell 1 x.val := by
  sorry

end ThermalChaos
