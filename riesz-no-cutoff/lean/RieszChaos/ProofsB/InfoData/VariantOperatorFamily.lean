module
public import RieszChaos.ProofsB.InfoData.VariantGeneratorSchur
public import RieszChaos.Proofs.PulledBackContinuity2

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory RieszChaos.Proofs
open scoped ENNReal NNReal

/-- Construct the true variant linearized operator on the fixed initial
L² space at every time. No Hilbert-Schmidt property of the singular
generator itself is assumed. -/
theorem w1_variant_operator_family {T : ℝ} {f : ℝ → Phase → ℝ}
    [IsFiniteMeasure (vlasovMeasure f 0)] (K : ℝ → Phase → Phase → ℝ)
    (C : ℝ) (hC : 0≤C)
    (hK : ∀ t∈fixedTimeInterval T,Measurable (Function.uncurry (K t)))
    (hrow : ∀ t∈fixedTimeInterval T,∀ᵐ z ∂vlasovMeasure f 0,
      ∫⁻ w,‖K t z w‖ₑ ∂vlasovMeasure f 0≤ENNReal.ofReal C)
    (hcol : ∀ t∈fixedTimeInterval T,∀ᵐ z ∂vlasovMeasure f 0,
      ∫⁻ w,‖K t w z‖ₑ ∂vlasovMeasure f 0≤ENNReal.ofReal C) :
    ∃ A : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)),
      (∀ t∈fixedTimeInterval T,RepresentsIntegralOperator (K t) (A t)) ∧
      ∀ t∈fixedTimeInterval T,‖A t‖≤C := by
  classical
  let I := fixedTimeInterval T
  have H (t : I) := pr_schur_exists_operator (hK t t.property)
    (Cr:=C.toNNReal) (Cc:=C.toNNReal) (hrow t t.property) (hcol t t.property)
  choose A hA using H
  let A' (t : ℝ) := if ht : t∈I then A ⟨t,ht⟩ else 0
  have Hrep (t : ℝ) (ht : t∈I) : RepresentsIntegralOperator (K t) (A' t) := by
    simp only [A',dif_pos ht]
    exact hA ⟨t,ht⟩
  refine ⟨A',Hrep,?_⟩
  intro t ht
  have H' := pr_norm_of_rep (hK t ht) (Hrep t ht) hC hC (hrow t ht) (hcol t ht)
  rw [←pow_two,Real.sqrt_sq hC] at H'
  exact H'

end RieszChaos.ProofsB
