module
public import ChaosF.Section6.PredDefs
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6

set_option backward.isDefEq.respectTransparency false in
/-- On a matching, projecting the independent offsets to the disjoint
pairs has exactly the product of the two-offset laws. The omitted
coordinates are integrated out, not frozen after observing offsets. -/
theorem current_matching_pair_law {N n : ℕ} (M : Fin n→Fin N×Fin N)
    (hM : IsMatching M) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Fin N→Measure Ω) [∀ i,IsProbabilityMeasure (μ i)] :
    MeasurePreserving (fun ξ : Fin N→Ω=>fun e : Fin n=>(ξ (M e).1,ξ (M e).2))
      (Measure.pi μ) (Measure.pi fun e=>(μ (M e).1).prod (μ (M e).2)) := by
  classical
  let g : Fin n⊕Fin n→Fin N := Sum.elim (fun e=>(M e).1) (fun e=>(M e).2)
  let p : Fin N→Prop := fun i=>i∈Set.range g
  letI : Fintype (Subtype p) := Subtype.fintype p
  letI : Fintype {i // ¬p i} := Subtype.fintype (fun i=>¬p i)
  let e : (Fin n⊕Fin n) ≃ Subtype p := Equiv.ofInjective g hM
  let ν : (Fin n⊕Fin n)→Measure Ω := fun k=>μ (g k)
  have h₁ := (measurePreserving_fst (μ:=Measure.pi (fun i : Subtype p=>μ i.val))
    (ν:=Measure.pi (fun i : {i // ¬p i}=>μ i.val))).comp
      (measurePreserving_piEquivPiSubtypeProd μ p)
  have h₂ := (measurePreserving_piCongrLeft (α:=fun _ : Subtype p=>Ω)
    (fun i : Subtype p=>μ i.val) e).symm (MeasurableEquiv.piCongrLeft (fun _ : Subtype p=>Ω) e)
  have h₃ := measurePreserving_sumPiEquivProdPi (X:=fun _ : Fin n⊕Fin n=>Ω) ν
  have h₄ := (measurePreserving_arrowProdEquivProdArrow Ω Ω (Fin n)
    (fun k=>μ (M k).1) (fun k=>μ (M k).2)).symm
      (MeasurableEquiv.arrowProdEquivProdArrow Ω Ω (Fin n))
  have h := h₄.comp (h₃.comp (h₂.comp h₁))
  convert h using 1
  funext ξ k
  rfl

end ChaosF.Proofs
