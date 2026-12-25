module

public import RieszChaos.ProofsB.Mid.MidProjectionRemove

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs Finset MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- The exact multiplicity formula for an unused mark in any slot. -/
theorem mid_tuple_remove {X : Type} {N n : ℕ} (a : Fin (n+1))
    (f : (Fin n→X)→ℝ) (Z : Fin N→X) :
    (∑ p : Fin (n+1)→Fin N,beTuple (fun z=>f (fun b=>z (a.succAbove b))) p Z)=
      ((N-n:ℕ):ℝ)*(∑ p : Fin n→Fin N,beTuple f p Z) := by
  classical
  let e := Fin.insertNthEquiv (fun _ : Fin (n+1)=>Fin N) a
  have he : (∑ p : Fin (n+1)→Fin N,beTuple (fun z=>f (fun b=>z (a.succAbove b))) p Z)=
      ∑ q : Fin N×(Fin n→Fin N),beTuple (fun z=>f (fun b=>z (a.succAbove b))) (a.insertNth q.1 q.2) Z := by
    apply Fintype.sum_equiv e.symm
    intro p
    rw [←Fin.insertNthEquiv_apply]
    congr 1
    exact (e.apply_symm_apply p).symm
  rw [he,Fintype.sum_prod_type,Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hinj (i : Fin N) : Function.Injective (a.insertNth i p) ↔
      Function.Injective p ∧ i∉Set.range p := by
    constructor
    · intro h
      refine ⟨fun k l hkl=>Fin.succAbove_right_injective (p:=a) (h (by simpa using hkl)),?_⟩
      rintro ⟨b,hb⟩
      have He : a=a.succAbove b := h (by simpa using hb.symm)
      exact (Fin.succAbove_ne _ _) He.symm
    · rintro ⟨h,hnot⟩ j k hjk
      revert hjk
      refine Fin.succAboveCases a ?_ (fun j'=>?_) j <;>
        refine Fin.succAboveCases a ?_ (fun k'=>?_) k <;> intro hjk
      · rfl
      · exfalso
        exact hnot ⟨k',by simpa using hjk.symm⟩
      · exfalso
        exact hnot ⟨j',by simpa using hjk⟩
      · congr 1
        exact h (by simpa using hjk)
  by_cases hp' : Function.Injective p
  · have h (i : Fin N) : beTuple (fun z=>f (fun b=>z (a.succAbove b))) (a.insertNth i p) Z=
          if i∉Set.range p then f (fun b=>Z (p b)) else 0 := by
      unfold beTuple
      simp [hinj,hp']
    simp_rw [h]
    unfold beTuple
    rw [if_pos hp',←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have hs : (univ : Finset (Fin N)).filter (fun i=>i∉Set.range p)=univ \ univ.image p := by
      ext i
      simp [Set.mem_range]
    rw [hs,Finset.card_sdiff_of_subset (subset_univ _),Finset.card_univ,Fintype.card_fin,
      Finset.card_image_of_injective _ hp',Finset.card_univ,Fintype.card_fin]
  · unfold beTuple
    simp [hinj,hp']

end RieszChaos.ProofsB
