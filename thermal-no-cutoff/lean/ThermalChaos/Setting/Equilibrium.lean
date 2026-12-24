module
public import ThermalChaos.Setting.Equilibrium.ReferenceAssembly
public import ThermalChaos.Setting.Equilibrium.Regular
public import ThermalChaos.Setting.Equilibrium.TrapExample
public import ThermalChaos.Setting.Equilibrium.PotentialBounds
public import ThermalChaos.Setting.Equilibrium.Norm
public import ThermalChaos.Setting.Equilibrium.Gaussian
public import ThermalChaos.Setting.Equilibrium.TorusCase
public import ThermalChaos.Setting.EquilibriumDefs
public import ThermalChaos.Setting.Geometry

@[expose] public section
namespace ThermalChaos
open MeasureTheory Set
open scoped ENNReal

/-- S2/S4: probability from the density normalization, without equilibrium. -/
theorem mu_probability (g : Geometry) (C : ℝ) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g C ρ) : IsProbabilityMeasure (mu g ρ) :=
  EquilibriumProofs.mu_probability_proof g C ρ hρ

/-- S2: finite positive normalizer follows from mass/boundedness and confinement
or the compact cell; it is not an added Gibbs hypothesis. -/
theorem thermalNorm_facts (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (β C : ℝ) (hβ : 0 < β) (hC : 0 < C) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g C ρ) :
    Integrable (fun x : Position g => thermalShape g s β ρ x.val) (positionMeasure g) ∧
      0 < thermalNorm g s β ρ :=
  EquilibriumProofs.thermalNorm_facts_proof g hg s β C hβ hC ρ hρ

/-- S2: finite uniform potential and gradient for bounded density, independent of sign. -/
theorem potential_bounds (g : Geometry) (hg : ValidGeometry g) (C : ℝ) (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ ρ : Position g → ℝ, probabilityDensity g C ρ →
      ContDiff ℝ 1 (potential g ρ) ∧ (∀ x,
        Integrable (fun y => gradient (green g) (x-y.val)) (mu g ρ) ∧
        gradient (potential g ρ) x = ∫ y, gradient (green g) (x-y.val) ∂mu g ρ) ∧ ∀ x,
        |potential g ρ x| + ‖gradient (potential g ρ) x‖ ≤ B :=
  EquilibriumProofs.potential_bounds_proof g hg C hC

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
  exact EquilibriumProofs.equilibrium_regular_proof g hg s β C hβ hC

/-- S2: constructed global reference flow, with actual stationary law. -/
theorem referenceFlow_facts (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (β C : ℝ) (hβ : 0 < β) (hC : 0 < C) (ρ : Position g → ℝ)
    (heq : Equilibrium g s β C ρ) :
    (∀ z, ∃! γ, IsReferenceTrajectory g s ρ z γ) ∧
    Continuous (fun p : ℝ × LiftPhase => referenceLift g s ρ p.1 p.2) ∧
    (∀ t, Measurable (referenceFlow g s ρ t) ∧
      MeasurePreserving (referenceFlow g s ρ t) (phaseLaw g β ρ) (phaseLaw g β ρ)) := by
  obtain ⟨B, hB, h⟩ := EquilibriumProofs.equilibrium_regular_proof g hg s β C hβ hC
  obtain ⟨h1, _, h3, h4, _, _, _, h8⟩ := h ρ heq
  exact EquilibriumProofs.referenceFlow_facts_of g hg s β C hβ hC ρ heq h3 B hB h4
    (h1.of_le (by norm_num)) h8

/-- S3: uniform equilibrium on the actual torus, any β and either sign. -/
theorem torus_equilibrium (s : Sign) (β : ℝ) (hβ : 0 < β) :
    Equilibrium .torus s β 1 (fun _ => 1) :=
  EquilibriumProofs.torus_equilibrium_proof s β hβ

/-- S3: small-β example in the harmonic trap, not a standing existence assumption. -/
theorem trap_equilibrium_example (s : Sign) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, 0 < β → β ≤ β₀ →
      ∃ ω : ℝ, 0 < ω ∧ β*ω^2=1 ∧
        ∃ ρ : Position (.trap ω) → ℝ, Equilibrium (.trap ω) s β 2 ρ ∧
          ∀ x, ρ x ≤ 2 * maxwell 1 x.val :=
  EquilibriumProofs.trap_equilibrium_example_proof s

end ThermalChaos
