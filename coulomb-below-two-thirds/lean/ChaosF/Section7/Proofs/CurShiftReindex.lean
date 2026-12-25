module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open scoped ENNReal

/-- A coordinate subset selected by an injection is equivalent to
the original finite indexing type. The complement remains fixed;
the chosen offsets are exactly the injected coordinates. -/
theorem cur_reindex_offset_split {N k : ℕ} {α : Type*} [Zero α]
    (j : Fin k↪Fin N) (x : {i : Fin N // i∈Set.range j}→α)
    (u : {i : Fin N // i∉Set.range j}→α) :
    let f := fun e : Fin k=>x ⟨j e,⟨e,rfl⟩⟩
    let ξ := fun i : Fin N=>if h : i∉Set.range j then u ⟨i,h⟩ else 0
    (Equiv.piEquivPiSubtypeProd (fun i : Fin N=>i∈Set.range j) (fun _=>α)).symm (x,u)
      =Function.extend j f ξ := by
  classical
  intro f ξ
  funext i
  by_cases hi : i∈Set.range j
  · obtain ⟨e,rfl⟩ := hi
    rw [j.injective.extend_apply]
    simp [f,Equiv.piEquivPiSubtypeProd]
  · rw [Function.extend_apply' _ _ _ hi]
    have hno : ¬∃ e,j e=i := hi
    have hno' : ∀ e,¬ j e=i := fun e he=>hi ⟨e,he⟩
    simp [ξ,Equiv.piEquivPiSubtypeProd,hno,hno']

/-- Relabeling the active product coordinates preserves their
Lebesgue measure (or any common underlying measure). -/
theorem cur_reindex_active_measure {N k : ℕ} {α : Type*} [MeasurableSpace α]
    (j : Fin k↪Fin N) (μ : Measure α) [SigmaFinite μ]
    (E : Set (Fin k→α)) :
    (Measure.pi fun _ : {i : Fin N // i∈Set.range j}=>μ)
      {x | (fun e : Fin k=>x ⟨j e,⟨e,rfl⟩⟩)∈E} =
    (Measure.pi fun _ : Fin k=>μ) E := by
  classical
  let e : Fin k≃{i : Fin N // i∈Set.range j} := Equiv.ofInjective j j.injective
  let q := MeasurableEquiv.piCongrLeft (fun _ : Fin k=>α) e.symm
  have hq := measurePreserving_piCongrLeft (fun _ : Fin k=>μ) e.symm
  have he : (fun x : {i : Fin N // i∈Set.range j}→α=>fun a : Fin k=>x ⟨j a,⟨a,rfl⟩⟩)=q := by
    funext x a
    change x (e a)=q x a
    simpa only [Equiv.symm_apply_apply,q] using (MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Fin k=>α) e.symm x (e a)).symm
  change (Measure.pi fun _ : {i : Fin N // i∈Set.range j}=>μ) ((fun x=>fun a : Fin k=>x ⟨j a,⟨a,rfl⟩⟩) ⁻¹' E)=_
  rw [he,←MeasurableEquiv.map_apply,hq.map_eq]

end ChaosF.Proofs
