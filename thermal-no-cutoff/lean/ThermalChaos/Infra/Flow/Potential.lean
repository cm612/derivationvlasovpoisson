module

public import ThermalChaos.Infra.Torus.BoundsAssembly
public import ThermalChaos.Infra.Flow.Energy
public import ThermalChaos.Setting.GeometryProofs
public import ThermalChaos.Setting.EquilibriumDefs

/-! FE6: uniform bound on the mean-field potential (`fe_potential_sup` of `harness/blueprint/lean/FlowProofs.lean`).
Proof: `|∫ green(x-y) dμ| ≤ ∫ |green(x-y)| dμ ≤ B` from the row integral clause of `green_bounds_proof`,
applied at the wrapped point `wrap g x` (the clause is stated for `x : Position g`); the shift is
allowed by lattice periodicity of the torus Green function. -/

@[expose] public section
namespace ThermalChaos.FlowProofs

open ThermalChaos MeasureTheory Set

/-- Lattice periodicity of the Green function, reduced to the wrapped point. -/
theorem fe_green_shift (g : Geometry) (x y : Pos) :
    green g (x - y) = green g ((wrap g x).val - y) := by
  cases g with
  | torus =>
    obtain ⟨_, hk, _, _⟩ := GreenProofs.ga_wrap x
    have hsplit : x - y = ((wrap Geometry.torus x).val - y) + (x - (wrap Geometry.torus x).val) := by
      show x - y = (wrapVec x - y) + (x - wrapVec x)
      abel
    rw [hsplit]
    exact fc_torus_periodic _ _ hk
  | trap ω => rfl

/-- FE6. The mean-field potential is bounded uniformly in `x` and in the admissible densities. -/
theorem fe_potential_sup (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hC : 0 < Cρ) :
    ∃ U₀ : ℝ, 0 < U₀ ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ x : Pos, |potential g ρ x| ≤ U₀ := by
  obtain ⟨_, _, _, _, _, _, hint⟩ := GreenProofs.green_bounds_proof g hg
  obtain ⟨B, hB, hBd⟩ := hint Cρ hC
  refine ⟨B, hB, fun ρ hρ x => ?_⟩
  have hrow := (hBd ρ hρ (wrap g x)).2.2.1
  have heq : potential g ρ x = ∫ y, green g ((wrap g x).val - y.val) ∂mu g ρ := by
    unfold potential
    congr 1
    funext y
    exact fe_green_shift g x y.val
  rw [heq]
  calc |∫ y, green g ((wrap g x).val - y.val) ∂mu g ρ|
      = ‖∫ y, green g ((wrap g x).val - y.val) ∂mu g ρ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, ‖green g ((wrap g x).val - y.val)‖ ∂mu g ρ := norm_integral_le_integral_norm _
    _ = ∫ y, |green g ((wrap g x).val - y.val)| ∂mu g ρ := by simp only [Real.norm_eq_abs]
    _ ≤ B := hrow

end ThermalChaos.FlowProofs
