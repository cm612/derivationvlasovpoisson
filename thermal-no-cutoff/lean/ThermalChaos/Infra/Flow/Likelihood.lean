module
public import ThermalChaos.Infra.Flow.Laws

@[expose] public section
namespace ThermalChaos.FlowProofs
open ThermalChaos MeasureTheory Set

theorem fe_canonical_formula (g : Geometry) (s : Sign) (β : ℝ) (ρ : Position g→ℝ)
    {N : ℕ} (Z : Config g N) :
    canonicalProductDensity g s β ρ Z =
      ((thermalNorm g s β ρ)⁻¹*(β/(2*Real.pi))^(3/2 : ℝ))^N *
      Real.exp (-β*hamiltonian g s Z - s.val*β*B g ρ (fun i=>(Z i).1)
        + s.val*β*((N:ℝ)/2*(∫ x,potential g ρ x.val ∂mu g ρ))) := by
  let c := (thermalNorm g s β ρ)⁻¹*(β/(2*Real.pi))^(3/2 : ℝ)
  let u := fun i : Fin N=> -β*(W g (Z i).1.val-s.val*potential g ρ (Z i).1.val)+(-β*‖(Z i).2‖^2/2)
  have hf (i : Fin N) :
      canonicalRho g s β ρ (Z i).1.val * maxwell β (Z i).2=c*Real.exp (u i) := by
    unfold canonicalRho thermalShape maxwell c u
    rw [Real.exp_add,div_eq_mul_inv]
    ring
  unfold canonicalProductDensity
  simp_rw [hf,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,←Real.exp_sum]
  congr 2
  unfold u hamiltonian B
  simp only [mul_sub,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_add_distrib]
  ring_nf
  simp only [←Finset.mul_sum,←Finset.sum_mul]
  ring

theorem fe_likelihood (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ) (hβ : 0 < β) (hCρ : 0 < Cρ)
    (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N) (t : ℝ) (Z : Config g N)
    (hs : survives g s t Z) :
    canonicalProductDensity g s β ρ Z =
      likelihoodFactor g s β ρ Z t * canonicalProductDensity g s β ρ (liveFlow g s t Z) := by
  rw [fe_canonical_formula,fe_canonical_formula,flow_energy_const g hg s t Z hs]
  unfold likelihoodFactor
  conv_rhs => rw [mul_left_comm,←Real.exp_add]
  congr 2
  ring

end ThermalChaos.FlowProofs
