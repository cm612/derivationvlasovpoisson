module

public import ChaosF.Section9.Proofs.LngAApart

/-! # Part F, Section 9: disjoint witnesses for pairs with secondary partners -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc)
open S9 Set Classical

private lemma lngA_partner_prepend {N w : ℕ} {D : S3.Block N} (p : Fin N × Fin N)
    (h₁ : ¬ Sec D p.1) (h₂ : Sec D p.2) (f : Fin w ↪ Fin N) (hf : ∀ j, f j ∈ grp D p.2) :
    ∃ e : Fin (w + 1) ↪ Fin N, e 0 = p.1 ∧ (∀ j, e j.succ = f j) ∧
      ∀ j, e j ∈ grp D p.1 ∪ grp D p.2 := by
  have hnot : p.1 ∉ grp D p.2 := by
    intro hp
    apply h₁
    unfold Sec
    rw [lngA_grp_eq D hp]
    exact h₂
  have hnr : p.1 ∉ Set.range f := by
    rintro ⟨j, hj⟩
    exact hnot (hj ▸ hf j)
  let e : Fin (w + 1) ↪ Fin N := ⟨Fin.cons p.1 f, Fin.cons_injective_of_injective hnr f.injective⟩
  refine ⟨e, rfl, ?_, ?_⟩
  · intro j
    simp [e]
  · intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact Finset.mem_union_left _ (lngA_grp_self D p.1)
    · exact Finset.mem_union_right _ (hf k)

private lemma lngA_partner_collect {N w : ℕ} {D : S3.Block N} {M A : Finset (Fin N × Fin N)}
    (hM : Apart D M) (hA : A ⊆ M) (j₀ : Fin w) (Q : (Fin w ↪ Fin N) → Prop)
    (h : ∀ p ∈ A, ∃ e : Fin w ↪ Fin N, Q e ∧ ∀ j, e j ∈ grp D p.1 ∪ grp D p.2) :
    ∃ F : Finset (Fin w ↪ Fin N), F.card = A.card ∧ (∀ e ∈ F, Q e) ∧
      (∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → ∀ j j', e j ≠ e' j') := by
  choose g hg using (fun p : ↥A => h p p.property)
  have hsep (p q : ↥A) (hne : p ≠ q) (j j' : Fin w) : g p j ≠ g q j' := by
    intro he
    have hne' : p.1 ≠ q.1 := fun h => hne (Subtype.ext h)
    exact (Finset.disjoint_left.mp (hM.2 p (hA p.property) q (hA q.property) hne'))
      ((hg p).2 j) (he.symm ▸ (hg q).2 j')
  let emb : ↥A ↪ (Fin w ↪ Fin N) := ⟨g, fun p q hpq => by
    by_contra hne
    exact hsep p q hne j₀ j₀ (congrArg (fun e : Fin w ↪ Fin N => e j₀) hpq)⟩
  refine ⟨A.attach.map emb, by rw [Finset.card_map, Finset.card_attach], ?_, ?_⟩
  · intro e he
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp he
    exact (hg p).1
  · intro e he e' he' hne j j'
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp he'
    exact hsep p q (fun hpq => hne (congrArg emb hpq)) j j'

theorem lngA_partner_select {N : ℕ} {D : S3.Block N} {M : Finset (Fin N × Fin N)}
    (hM : Apart D M) (h₁ : ∀ e ∈ M, ¬ Sec D e.1) (h₂ : ∀ e ∈ M, Sec D e.2) :
    ∃ F : Finset (Fin 3 ↪ Fin N), ∃ G : Finset (Fin 4 ↪ Fin N), M.card ≤ F.card + G.card ∧
      (∀ e ∈ F, (e 0, e 1) ∈ M ∧ Meets D (100 * sc (xT + xD) N) (10 * sc xs N) (e 1) (e 2)) ∧
      (∀ e ∈ G, (e 0, e 1) ∈ M ∧ e 2 ∈ grp D (e 1) ∧
        Meets D (100 * sc (xT + xD) N) (10 * sc xs N) (e 2) (e 3)) ∧
      (∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → ∀ j j', e j ≠ e' j') ∧
      (∀ e ∈ G, ∀ e' ∈ G, e ≠ e' → ∀ j j', e j ≠ e' j') := by
  let R := Meets D (100 * sc (xT + xD) N) (10 * sc xs N)
  let Q₃ (e : Fin 3 ↪ Fin N) := (e 0, e 1) ∈ M ∧ R (e 1) (e 2)
  let Q₄ (e : Fin 4 ↪ Fin N) := (e 0, e 1) ∈ M ∧ e 2 ∈ grp D (e 1) ∧ R (e 2) (e 3)
  let Has₃ (p : Fin N × Fin N) :=
    ∃ e : Fin 3 ↪ Fin N, Q₃ e ∧ ∀ j, e j ∈ grp D p.1 ∪ grp D p.2
  let A := M.filter Has₃
  let B := M.filter fun p => ¬ Has₃ p
  have hA : ∀ p ∈ A, Has₃ p := fun _ hp => (Finset.mem_filter.mp hp).2
  have hB : ∀ p ∈ B, ∃ e : Fin 4 ↪ Fin N, Q₄ e ∧ ∀ j, e j ∈ grp D p.1 ∪ grp D p.2 := by
    intro p hp
    obtain ⟨hpM, hno⟩ := Finset.mem_filter.mp hp
    rcases lngA_sec_embed D p.2 (h₂ p hpM) with ⟨f, hf₀, hg, hm⟩ | ⟨f, hf₀, hg, hm⟩
    · obtain ⟨e, he₀, hs, hgrp⟩ := lngA_partner_prepend p (h₁ p hpM) (h₂ p hpM) f hg
      have he₁ : e 1 = p.2 := (hs 0).trans hf₀
      have he₂ : e 2 = f 1 := hs 1
      exact (hno ⟨e, ⟨by rwa [he₀, he₁], by rwa [he₁, he₂, ← hf₀]⟩, hgrp⟩).elim
    · obtain ⟨e, he₀, hs, hgrp⟩ := lngA_partner_prepend p (h₁ p hpM) (h₂ p hpM) f hg
      have he₁ : e 1 = p.2 := (hs 0).trans hf₀
      have he₂ : e 2 = f 1 := hs 1
      have he₃ : e 3 = f 2 := hs 2
      exact ⟨e, ⟨by rwa [he₀, he₁], by rw [he₁, he₂]; exact hg 1, by rwa [he₂, he₃]⟩, hgrp⟩
  obtain ⟨F, hF, hcF, hdF⟩ := lngA_partner_collect hM (Finset.filter_subset Has₃ M) 0 Q₃ hA
  obtain ⟨G, hG, hcG, hdG⟩ := lngA_partner_collect hM (Finset.filter_subset (fun p => ¬ Has₃ p) M) 0 Q₄ hB
  refine ⟨F, G, ?_, hcF, hcG, hdF, hdG⟩
  rw [hF, hG]
  exact (Finset.card_filter_add_card_filter_not (s := M) Has₃).ge

end ChaosF.Proofs
