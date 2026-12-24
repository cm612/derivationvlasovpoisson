module

public import ChaosF.Section9.Proofs.LngAExtract

/-! # Part F, Section 9: disjoint witnesses from pairs with disjoint groups -/

@[expose] public section

namespace ChaosF.Proofs

open S9 Classical

lemma lngA_apart_ext {N : ℕ} {D : S3.Block N} {M : Finset (Fin N × Fin N)} (hM : Apart D M)
    (w : ℕ) (T : Fin N × Fin N → (Fin w ↪ Fin N))
    (ht : ∀ e ∈ M, ∀ j, T e j ∈ grp D e.1 ∪ grp D e.2) (hw : 0 < w) :
    ∃ F : Finset (Fin w ↪ Fin N), F.card = M.card ∧
      (∀ f ∈ F, ∃ e ∈ M, f = T e) ∧
      (∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → ∀ j j', e j ≠ e' j') := by
  have hsep {e e' : Fin N × Fin N} (he : e ∈ M) (he' : e' ∈ M) (hne : e ≠ e')
      (j j' : Fin w) : T e j ≠ T e' j' := by
    intro h
    exact (Finset.disjoint_left.mp (hM.2 e he e' he' hne)) (ht e he j) (h.symm ▸ ht e' he' j')
  have hinj : Set.InjOn T (M : Set (Fin N × Fin N)) := by
    intro e he e' he' h
    by_contra hne
    let j : Fin w := ⟨0, hw⟩
    exact hsep he he' hne j j (congrArg (fun f : Fin w ↪ Fin N => f j) h)
  refine ⟨M.image T, Finset.card_image_of_injOn hinj, ?_, ?_⟩
  · intro f hf
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨e, he, rfl⟩
  · intro f hf f' hf' hne j j'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hf'
    exact hsep he he' (fun h => hne (congrArg T h)) j j'

lemma lngA_apart {N : ℕ} {D : S3.Block N} {M : Finset (Fin N × Fin N)} (hM : Apart D M) :
    ∃ F : Finset (Fin 2 ↪ Fin N), F.card = M.card ∧
      (∀ e ∈ F, (e 0, e 1) ∈ M) ∧
      (∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → ∀ j j', e j ≠ e' j') := by
  rcases M.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact ⟨∅, by simp⟩
  let embed (e : Fin N × Fin N) (hne : e.1 ≠ e.2) : Fin 2 ↪ Fin N :=
    ⟨![e.1, e.2], by
      intro j j' h
      fin_cases j <;> fin_cases j' <;> simp_all⟩
  let T (e : Fin N × Fin N) : Fin 2 ↪ Fin N :=
    if h : e ∈ M then embed e (hM.1 e h).2.2 else embed p (hM.1 p hp).2.2
  have hT (e : Fin N × Fin N) (he : e ∈ M) : T e = embed e (hM.1 e he).2.2 :=
    dite_eq_left he
  have ht (e : Fin N × Fin N) (he : e ∈ M) (j : Fin 2) : T e j ∈ grp D e.1 ∪ grp D e.2 := by
    rw [hT e he]
    fin_cases j
    · exact Finset.mem_union_left _ (lngA_grp_self D e.1)
    · exact Finset.mem_union_right _ (lngA_grp_self D e.2)
  obtain ⟨F, hcard, hF, hdis⟩ := lngA_apart_ext hM 2 T ht (by norm_num)
  refine ⟨F, hcard, ?_, hdis⟩
  intro f hf
  obtain ⟨e, he, rfl⟩ := hF f hf
  rw [hT e he]
  change (e.1, e.2) ∈ M
  exact he

end ChaosF.Proofs
