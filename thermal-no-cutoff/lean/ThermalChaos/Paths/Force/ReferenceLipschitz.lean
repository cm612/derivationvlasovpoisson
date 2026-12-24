module
public import ThermalChaos.Paths.Force.Basic
public import ThermalChaos.Setting.Equilibrium.Regular

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set

theorem E_periodic_lipschitz (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) :
    ∃ B : ℝ, 0 < B ∧ ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      (∀ x y : Pos, ‖E g s ρ x - E g s ρ y‖ ≤ B * ‖x - y‖) ∧
      (g = .torus → ∀ x k : Pos, k ∈ lattice → E g s ρ (x + k) = E g s ρ x) := by
  apply E_periodic_lipschitz_of g hg s β Cρ hβ hCρ
  obtain ⟨B,hB,h⟩ := EquilibriumProofs.equilibrium_regular_proof g hg s β Cρ hβ hCρ
  exact ⟨B,hB,fun ρ heq=>⟨(h ρ heq).2.2.1,(h ρ heq).2.2.2.1⟩⟩

end ThermalChaos.PathsProofs
