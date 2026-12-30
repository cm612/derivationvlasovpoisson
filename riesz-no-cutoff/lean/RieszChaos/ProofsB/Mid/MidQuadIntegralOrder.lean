module
public import RieszChaos.ProofsB.Mid.MidQuadLaw
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos.Proofs MeasureTheory
set_option backward.isDefEq.respectTransparency false
/-- Four-mark law under any injective ordering of the physical
coordinates; integrals can be grouped without changing the law. -/
theorem mid_quad_integral_order {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (p : Fin 4→Fin 4) (hp : Function.Injective p)
    (G : X×X×X×X→ℝ) (hG : Measurable G) :
    ∫ z : Fin 4→X,G (z (p 0),z (p 1),z (p 2),z (p 3)) ∂(Measure.pi fun _ : Fin 4=>μ) =
      ∫ q,G q ∂(μ.prod (μ.prod (μ.prod μ))) := by
  have ht : Measurable (fun y : Fin 4→X=>(y 0,y 1,y 2,y 3)) :=
    (measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk ((measurable_pi_apply 2).prodMk (measurable_pi_apply 3)))
  have hG4 : Measurable (fun a : Fin 4→X=>G (a 0,a 1,a 2,a 3)) := hG.comp ht
  rw [←mid_map_quad (μ:=μ),integral_map ht.aemeasurable hG.aestronglyMeasurable]
  exact be_integral_tuple hp _ hG4
end RieszChaos.ProofsB
