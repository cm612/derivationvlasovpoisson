module
public import RieszChaos.Proofs.BeMoments
@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory ProbabilityTheory
set_option backward.isDefEq.respectTransparency false
/-- An injective finite sub-tuple (including selections of frozen
marks from a subtype) has exactly its independent product law. -/
theorem mid_map_finite_tuple {X I J : Type} [MeasurableSpace X] [Fintype I] [Fintype J]
    {μ : Measure X} [IsProbabilityMeasure μ] {p : J→I} (hp : Function.Injective p) :
    Measure.map (fun Z : I→X=>fun a : J=>Z (p a)) (Measure.pi fun _ : I=>μ)
      = Measure.pi fun _ : J=>μ := by
  have hi : iIndepFun (fun (i : I) (Z : I→X)=>Z i) (Measure.pi fun _ : I=>μ) :=
    iIndepFun_pi (fun _=>measurable_id.aemeasurable)
  have hi2 := hi.precomp hp
  rw [iIndepFun_iff_map_fun_eq_pi_map
    (f:=fun a (Z : I→X)=>Z (p a)) (fun _=>(measurable_pi_apply _).aemeasurable)] at hi2
  rw [hi2]
  congr 1
  funext a
  exact (measurePreserving_eval (fun _ : I=>μ) (p a)).map_eq
end RieszChaos.ProofsB
