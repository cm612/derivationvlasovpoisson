module
public import RieszChaos.ProofsB.Mid.MidQuadIntegralOrder
@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory
set_option backward.isDefEq.respectTransparency false
/-- Match the empty N7 column's (triple,force-mark) law with the
right-associated four-coordinate law used in the table. -/
theorem mid_quad_assoc_integral {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (G : X×X×X×X→ℝ) :
    (∫ q : (X×X×X)×X,G (q.1.1,q.1.2.1,q.1.2.2,q.2) ∂((μ.prod (μ.prod μ)).prod μ))=
      ∫ q,G q ∂(μ.prod (μ.prod (μ.prod μ))) := by
  let e1 : (X×(X×X))×X ≃ᵐ X×((X×X)×X) := MeasurableEquiv.prodAssoc
  let e2 : X×((X×X)×X) ≃ᵐ X×(X×X×X) :=
    (MeasurableEquiv.refl X).prodCongr MeasurableEquiv.prodAssoc
  have H1 : MeasurePreserving e1 ((μ.prod (μ.prod μ)).prod μ) (μ.prod ((μ.prod μ).prod μ)) :=
    measurePreserving_prodAssoc μ (μ.prod μ) μ
  have H2 : MeasurePreserving e2 (μ.prod ((μ.prod μ).prod μ)) (μ.prod (μ.prod (μ.prod μ))) :=
    (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc μ μ μ)
  exact (H1.integral_comp' (fun q=>G (e2 q))).trans (H2.integral_comp' G)
end RieszChaos.ProofsB
