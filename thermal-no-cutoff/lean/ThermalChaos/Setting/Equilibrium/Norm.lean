module

public import ThermalChaos.Setting.Equilibrium.Gaussian
public import ThermalChaos.Infra.Flow.Potential
public import ThermalChaos.Infra.Torus.BoundsAssembly

/-! Discharge of the hypotheses of `Gaussian.lean`: measurability of `green` (from `green_bounds_proof`)
and the potential bound (`fe_potential_sup`).  Gives the EA statements and the frozen `thermalNorm_facts`
conclusion without extra hypotheses. -/

@[expose] public section
namespace ThermalChaos.EquilibriumProofs

open ThermalChaos MeasureTheory Set

/-- Measurability of the Green function, from the proved `green_bounds`. -/
theorem green_measurable_of (g : Geometry) (hg : ValidGeometry g) : Measurable (green g) := by
  obtain ⟨_, _, hmeas, _⟩ := GreenProofs.green_bounds_proof g hg
  exact hmeas

/-- EA2. The potential is measurable on `Pos`. -/
theorem ea_potential_measurable (g : Geometry) (hg : ValidGeometry g) (C : ℝ) (hC : 0 < C)
    (ρ : Position g → ℝ) (hρ : probabilityDensity g C ρ) : Measurable (potential g ρ) :=
  ea_potential_measurable_of g C (green_measurable_of g hg) ρ hρ

/-- EA4. Two-sided bounds on the thermal shape, from `fe_potential_sup`. -/
theorem ea_shape_bounds (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β C : ℝ) (hβ : 0 < β) (hC : 0 < C) :
    ∃ U₀ : ℝ, 0 < U₀ ∧ ∀ ρ : Position g → ℝ, probabilityDensity g C ρ → ∀ x : Pos,
      Real.exp (-β * U₀ - β * W g x) ≤ thermalShape g s β ρ x ∧ thermalShape g s β ρ x ≤ Real.exp (β * U₀ - β * W g x) :=
  ea_shape_bounds_of g s β C hβ (FlowProofs.fe_potential_sup g hg C hC)

/-- Frozen `thermalNorm_facts` conclusion, without extra hypotheses. -/
theorem thermalNorm_facts_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (β C : ℝ) (hβ : 0 < β) (hC : 0 < C) (ρ : Position g → ℝ)
    (hρ : probabilityDensity g C ρ) :
    Integrable (fun x : Position g => thermalShape g s β ρ x.val) (positionMeasure g) ∧
      0 < thermalNorm g s β ρ :=
  thermalNorm_facts_of g hg s β C hβ hC ρ hρ (FlowProofs.fe_potential_sup g hg C hC) (green_measurable_of g hg)

end ThermalChaos.EquilibriumProofs
