module
public import ThermalChaos.Infra.Flow.Probability
public import ThermalChaos.Stop.Shared.MarkLaw

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem phaseLaw_split (g : Geometry) (β Cρ : ℝ) (hβ : 0<β)
    (ρ : Position g→ℝ) (hρ : probabilityDensity g Cρ ρ) :
    phaseLaw g β ρ=(mu g ρ).prod (volume.withDensity (fun v : Pos=>ENNReal.ofReal (maxwell β v))) := by
  letI : SigmaFinite (positionMeasure g) := by unfold positionMeasure;infer_instance
  unfold phaseLaw mu phaseMeasure
  rw [prod_withDensity hρ.1.ennreal_ofReal (FlowProofs.fe_maxwell_meas β).ennreal_ofReal]
  congr 1
  funext z
  unfold thermalDensity
  rw [mul_comm (ρ z.1),ENNReal.ofReal_mul (FlowProofs.fe_maxwell_nonneg β hβ _),mul_comm]

theorem initialLaw_split (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N)
    (f : Config g N → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ Z, f Z ∂initialLaw g β ρ N =
      ∫⁻ X, ∫⁻ V, f (fun i => (X i, V i))
        ∂(Measure.pi fun _ : Fin N => volume.withDensity
          (fun v : Pos => ENNReal.ofReal (maxwell β v))) ∂(Measure.pi fun _ : Fin N => mu g ρ) := by
  letI := EquilibriumProofs.mu_probability_proof g Cρ ρ heq.density
  let ν := (volume : Measure Pos).withDensity (fun v=>ENNReal.ofReal (maxwell β v))
  letI : SigmaFinite ν := by unfold ν;infer_instance
  let e := MeasurableEquiv.arrowProdEquivProdArrow (Position g) Pos (Fin N)
  have hmp := measurePreserving_arrowProdEquivProdArrow (Position g) Pos (Fin N) (fun _=>mu g ρ) (fun _=>ν)
  simp only [initialLaw,phaseLaw_split g β Cρ hβ ρ heq.density]
  rw [←(hmp.symm e).lintegral_comp' hf.aemeasurable]
  exact lintegral_prod _ ((hf.comp e.symm.measurable).aemeasurable)

end ThermalChaos.StopProofs
