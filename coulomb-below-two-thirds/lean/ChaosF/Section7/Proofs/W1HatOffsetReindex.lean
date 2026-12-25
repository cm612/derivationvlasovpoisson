module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped ENNReal

/-- Relabel selected offsets with their own conditional laws. Unlike
the constant-law version, this preserves their different densities. -/
theorem w1_hat_active_map {α : Type*} [MeasurableSpace α] {N k : ℕ} (j : Fin k↪Fin N)
    (μ : Fin N→Measure (α)) [∀ i,IsProbabilityMeasure (μ i)] :
    (Measure.pi fun i : {i : Fin N // i∈Set.range j}=>μ i).map
      (fun x=>fun e : Fin k=>x ⟨j e,⟨e,rfl⟩⟩)=Measure.pi fun e : Fin k=>μ (j e) := by
  classical
  let e : Fin k≃{i : Fin N // i∈Set.range j} := Equiv.ofInjective j j.injective
  let q := MeasurableEquiv.piCongrLeft (fun _ : Fin k=>α) e.symm
  have he : (fun x : {i : Fin N // i∈Set.range j}→(α)=>fun a : Fin k=>x ⟨j a,⟨a,rfl⟩⟩)=q := by
    funext x a
    change x (e a)=q x a
    simpa only [Equiv.symm_apply_apply,q] using (MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Fin k=>α) e.symm x (e a)).symm
  rw [he]
  have H := (measurePreserving_piCongrLeft (fun i : Fin k=>μ (j i)) e.symm).map_eq
  have hμ : (fun i : {i : Fin N // i∈Set.range j}=>μ (j (e.symm i))) = fun i : {i : Fin N // i∈Set.range j}=>μ i := by
    funext i
    exact congrArg μ (congrArg Subtype.val (e.apply_symm_apply i))
  rw [hμ] at H
  exact H

/-- Attach fixed partners by Dirac laws. -/
theorem w1_hat_dirac_map {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {k : ℕ} (μ : Fin k→Measure (α)) [∀ i,IsProbabilityMeasure (μ i)]
    (v : Fin k→(α)) :
    (Measure.pi μ).map (fun x=>fun e=>(x e,v e))=Measure.pi fun e=>(μ e).prod (Measure.dirac (v e)) := by
  have hm (e : Fin k) : Measurable (fun x : α=>(x,v e)) := measurable_id.prodMk measurable_const
  letI (e : Fin k) : IsProbabilityMeasure ((μ e).map (fun x : α=>(x,v e))) :=
    (Measure.isProbabilityMeasure_map_iff (hm e).aemeasurable).mpr inferInstance
  rw [Measure.pi_map_pi (fun e=>(hm e).aemeasurable)]
  congr 1
  funext e
  exact (Measure.prod_dirac (μ:=μ e) (v e)).symm

end ChaosF.Proofs
