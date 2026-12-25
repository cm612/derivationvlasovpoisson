module
public import RieszChaos.ProofsB.Mid.MidFiniteTupleLaw
public import RieszChaos.Proofs.BeTriple
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos.Proofs MeasureTheory
set_option backward.isDefEq.respectTransparency false
/-- Four independent marks in their iterated product law. -/
theorem mid_map_quad {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] :
    Measure.map (fun x : Fin 4→X=>(x 0,x 1,x 2,x 3)) (Measure.pi fun _ : Fin 4=>μ)
      = μ.prod (μ.prod (μ.prod μ)) := by
  let G (x : Fin 3→X) := (x 0,x 1,x 2)
  have hm : Measurable G := (measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
  have hG : MeasurePreserving G (Measure.pi fun _ : Fin 3=>μ) (μ.prod (μ.prod μ)) := ⟨hm,be_map_triple⟩
  have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin 4=>μ) 0
  have H := ((MeasurePreserving.id μ).prod hG).comp h1
  have he : (fun x : Fin 4→X=>(x 0,x 1,x 2,x 3))= (Prod.map id G) ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4=>X) 0) := by
    funext x
    simp [G,MeasurableEquiv.piFinSuccAbove_apply]
    exact ⟨rfl,rfl,rfl⟩
  rw [he]
  exact H.map_eq
end RieszChaos.ProofsB
