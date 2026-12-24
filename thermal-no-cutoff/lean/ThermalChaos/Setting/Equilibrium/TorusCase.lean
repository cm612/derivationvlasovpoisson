module

public import ThermalChaos.Setting.EquilibriumDefs
public import ThermalChaos.Infra.Torus.Bounds
public import ThermalChaos.Infra.Torus.Green
public import ThermalChaos.Infra.Torus.Periodize

/-! Part E, block EE: the uniform equilibrium on the torus (plan `harness/blueprint/E-PROOFS.md` section 4,
statements `harness/blueprint/lean/EquilibriumProofs.lean` EE1, EE2, and the assembly `torus_equilibrium`). -/

@[expose] public section
namespace ThermalChaos.EquilibriumProofs

open MeasureTheory Set
open scoped ENNReal

/-- EE1. Cell mean of the torus Green function is zero. -/
theorem ee_cell_mean (x : Pos) : ∫ y, torusGreen (x - y.val) ∂(positionMeasure .torus) = 0 := by
  rw [GreenProofs.gc_cell_translate GreenProofs.gb_torusGreen_spec.periodic
    GreenProofs.gb_torusGreen_spec.integrable_cell x]
  exact GreenProofs.gb_torusGreen_spec.zero_mean

theorem measurableSet_cell_torus : MeasurableSet (positionDomain .torus) := by
  show MeasurableSet cell
  have h : cell = ⋂ i : Fin 3, ({x : Pos | 0 ≤ x i} ∩ {x : Pos | x i < 1}) := by
    ext x
    simp [cell, forall_and]
  rw [h]
  refine MeasurableSet.iInter fun i => MeasurableSet.inter ?_ ?_
  · exact measurableSet_le measurable_const (by fun_prop)
  · exact measurableSet_lt (by fun_prop) measurable_const

/-- The position measure of the torus has total mass one. -/
theorem torus_positionMeasure_univ : positionMeasure .torus univ = 1 := by
  rw [positionMeasure, Measure.comap_apply _ Subtype.val_injective
    (fun s hs => ((MeasurableEmbedding.subtypeVal (measurableSet_cell_torus)).measurableSet_image).2 hs)
    _ MeasurableSet.univ, Set.image_univ, Subtype.range_coe]
  exact Torus.unitCell_volume

/-- EE2. The canonical representative of the constant density `1` on the torus is `1`. -/
theorem ee_canonical_one (s : Sign) (β : ℝ) : canonicalRho .torus s β (fun _ => 1) = fun _ => 1 := by
  have hmu : mu .torus (fun _ => 1) = positionMeasure .torus := by
    unfold mu
    simp
  have hpot : ∀ x, potential .torus (fun _ => 1) x = 0 := by
    intro x
    unfold potential
    rw [hmu]
    exact ee_cell_mean x
  have hshape : ∀ x, thermalShape .torus s β (fun _ => 1) x = 1 := by
    intro x
    unfold thermalShape
    rw [hpot]
    simp [W]
  have hnorm : thermalNorm .torus s β (fun _ => 1) = 1 := by
    unfold thermalNorm
    simp only [hshape]
    rw [integral_const, Measure.real, torus_positionMeasure_univ]
    simp
  funext x
  unfold canonicalRho
  rw [hshape, hnorm]
  simp

/-- EE3. `torus_equilibrium` (frozen statement in `Setting/Equilibrium.lean`). -/
theorem torus_equilibrium_proof (s : Sign) (β : ℝ) (hβ : 0 < β) :
    Equilibrium .torus s β 1 (fun _ => 1) := by
  have hfin : IsFiniteMeasure (positionMeasure .torus) :=
    ⟨by rw [torus_positionMeasure_univ]; exact ENNReal.one_lt_top⟩
  refine ⟨⟨measurable_const, Filter.Eventually.of_forall fun x => ⟨zero_le_one, le_refl _⟩,
    integrable_const 1, ?_⟩, Filter.Eventually.of_forall fun x => ?_⟩
  · rw [integral_const, Measure.real, torus_positionMeasure_univ]
    simp
  · rw [ee_canonical_one]

end ThermalChaos.EquilibriumProofs
