module

public import RieszChaos.ProofsB.Mid.MidFiniteL1

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs Finset
set_option backward.isDefEq.respectTransparency false

/-- Adding one unused ordered label to an injection tuple has
multiplicity N−n, exactly, independently of the surviving labels. -/
theorem mid_tuple_lift_one {X : Type} {N n : ℕ} (f : (Fin n→X)→ℝ) (Z : Fin N→X) :
    (∑ p : Fin (n+1)→Fin N,beTuple (fun z=>f (fun a=>z a.succ)) p Z)=
      ((N-n:ℕ):ℝ)*(∑ p : Fin n→Fin N,beTuple f p Z) := by
  classical
  have he : (∑ p : Fin (n+1)→Fin N,beTuple (fun z=>f (fun a=>z a.succ)) p Z)=
      ∑ q : Fin N×(Fin n→Fin N),beTuple (fun z=>f (fun a=>z a.succ)) (Fin.cons q.1 q.2) Z := by
    exact (Fintype.sum_equiv (Fin.consEquiv (fun _=>Fin N)).symm _ _ (fun p=>by
      rw [←Fin.consEquiv_apply]
      congr 1
      exact (Fin.consEquiv (fun _=>Fin N)).apply_symm_apply p |>.symm)).symm.symm
  rw [he,Fintype.sum_prod_type,Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hinj : Function.Injective p
  · have h : ∀ i : Fin N,
        beTuple (fun z=>f (fun a=>z a.succ)) (Fin.cons i p) Z=
          if i∉Set.range p then f (fun a=>Z (p a)) else 0 := by
      intro i
      unfold beTuple
      simp only [Fin.cons_injective_iff,hinj,and_true,Fin.cons_succ]
    simp_rw [h]
    unfold beTuple
    rw [if_pos hinj,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have hset : (univ : Finset (Fin N)).filter (fun i=>i∉Set.range p)=univ \ univ.image p := by
      ext i
      simp [Set.mem_range]
    rw [hset,Finset.card_sdiff_of_subset (subset_univ _),Finset.card_univ,Fintype.card_fin,
      Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin]
  · unfold beTuple
    simp [Fin.cons_injective_iff,hinj]

/-- Iterated tuple sums are invariant under an arbitrary permutation
of slots. This lets each N7 projection place its unused marks first. -/
theorem mid_tuple_permute {X : Type} {N n : ℕ} (f : (Fin n→X)→ℝ) (σ : Equiv.Perm (Fin n))
    (Z : Fin N→X) :
    (∑ p : Fin n→Fin N,beTuple (fun z=>f (z ∘ σ)) p Z)=
      ∑ p : Fin n→Fin N,beTuple f p Z := by
  classical
  let e : (Fin n→Fin N) ≃ (Fin n→Fin N) := Equiv.arrowCongr σ.symm (Equiv.refl _)
  refine Fintype.sum_equiv e _ _ (fun p=>?_ )
  unfold beTuple
  have he : e p=p ∘ σ := rfl
  rw [he]
  have hi : Function.Injective (p ∘ σ) ↔ Function.Injective p :=
    ⟨fun h a b hab=>by
      have hh := h (show p (σ (σ.symm a))=p (σ (σ.symm b)) by simpa using hab)
      exact σ.symm.injective hh,
      fun h=>h.comp σ.injective⟩
  simp only [hi,Function.comp_apply]
  rfl

end RieszChaos.ProofsB
