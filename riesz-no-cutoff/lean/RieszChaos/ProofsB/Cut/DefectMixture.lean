module

public import RieszChaos.ProofsB.Cut.DefectMeas
public import RieszChaos.ProofsB.Cut.DefectWeightRows

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 690000 in
/-- The actual mixture field defect in the shifted M3 residual,
measured against the transported mixture law. -/
theorem cut_defect_mixture_residual (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) :
    ∃ E ≥ 0, ∀ N, 1 ≤ N → ∀ s ∈ Icc 0 D.T,
    ∀ (p : Phase → Phase → ℝ) (A : Phase → Phase → Pos)
      (F : Phase → Phase → ℝ) (U R : Phase → Phase → Pos),
    ∀ B C J₁ J₂ : ℝ, 0 ≤ B → 0 ≤ C → 0 ≤ J₁ → 0 ≤ J₂ →
    let G (z w : Phase) := fderiv ℝ (fun v : Pos => p (z.1,v) w) z.2
    let H (z w : Phase) := fderiv ℝ (fun v : Pos => p z (w.1,v)) w.2
    let A₁ (z u : Phase) := fderiv ℝ (fun v : Pos => A (z.1,v) u) z.2
    let A₂ (z u : Phase) := fderiv ℝ (fun v : Pos => A z (u.1,v)) u.2
    let μ := vlasovMeasure (D.F N) s
    Measurable (Function.uncurry G) → Measurable (Function.uncurry H) →
    Measurable (Function.uncurry A) → Measurable (Function.uncurry A₁) →
    Measurable (Function.uncurry A₂) →
    (∀ z, (∫⁻ w, ENNReal.ofReal ‖G z w‖ ∂μ) ≤ ENNReal.ofReal B) →
    (∀ z, (∫⁻ w, ENNReal.ofReal ‖H z w‖ ∂μ) ≤ ENNReal.ofReal C) →
    (∀ z, (∫⁻ u, ENNReal.ofReal ‖A₁ z u‖ ∂μ) ≤ ENNReal.ofReal J₁) →
    (∀ z, (∫⁻ u, ENNReal.ofReal ‖A₂ z u‖ ∂μ) ≤ ENNReal.ofReal J₂) →
    let P := fun Z : Config N => (N:ℝ)⁻¹ * midTripleSum (fun i j k =>
      midShiftedResidualDensity D.α D.g s p A F U R Z i j k -
        midShiftedResidualDensity D.α (D.F N) s p A F U R Z i j k)
    Integrable P (productLaw (D.F N) s N) ∧
      configL1Norm (D.F N) s P ≤ E*(B*((N:ℝ)⁻¹*(J₁+J₂)) + 2*B + 2*C) := by
  obtain ⟨E,hE,HE⟩ := cut_defect_field_bound D hm
  refine ⟨E,hE,?_⟩
  intro N hN s hs p A F U R B C J₁ J₂ hB hC hJ₁ hJ₂ G H A₁ A₂ μ hG hH hA hA₁ hA₂ hG₁ hH₁ hD₁ hD₂ P
  let : IsProbabilityMeasure μ := D.prob N hN s (profileTimeInterval_subset hs)
  have hW := cut_defect_shift_weight_rows (N := N) (μ := μ) A hJ₁ hJ₂ hA₁ hD₁ hD₂
  exact cut_defect_residual_bound hN D.α (D.F N) D.g s p A F U R hE hB hC (by positivity)
    hG hH hA hA₁ hA₂ (cut_defect_field_meas D hm hN hs) (fun z => HE N hN s hs (position z))
    hG₁ hH₁ hW

end RieszChaos.ProofsB
