module

public import ChaosF.Section9.Proofs.LngALocal

/-! # Part F, Section 9: disjoint group representatives and secondary witnesses -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open S9 Classical

theorem lngA_extract {N m₀ : ℕ} (D : Block N) (A : Finset (Fin N))
    (hsize : ∀ i ∈ A, (grp D i).card ≤ m₀) :
    ∃ R : Finset (Fin N), R ⊆ A ∧ A.card ≤ R.card * m₀ ∧
      ∀ i ∈ R, ∀ j ∈ R, i ≠ j → ∀ l ∈ grp D i, ∀ k ∈ grp D j, l ≠ k := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · exact ⟨∅, by simp⟩
    let L := A \ grp D i
    have hLA : L ⊆ A := Finset.sdiff_subset
    have hiL : i ∉ L := fun h => (Finset.mem_sdiff.mp h).2 (lngA_grp_self D i)
    have hlt : L ⊂ A := (Finset.ssubset_iff_of_subset hLA).mpr ⟨i, hi, hiL⟩
    obtain ⟨R, hRL, hRcard, hdis⟩ := ih L hlt (fun j hj => hsize j (hLA hj))
    have hiR : i ∉ R := fun h => hiL (hRL h)
    have hnew {j : Fin N} (hj : j ∈ R) {l k : Fin N}
        (hl : l ∈ grp D i) (hk : k ∈ grp D j) : l ≠ k := by
      intro he
      subst k
      have hgrp : grp D j = grp D i := (lngA_grp_eq D hk).symm.trans (lngA_grp_eq D hl)
      exact (Finset.mem_sdiff.mp (hRL hj)).2 (hgrp ▸ lngA_grp_self D j)
    refine ⟨insert i R, Finset.insert_subset hi (hRL.trans hLA), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hiR, Nat.add_mul, one_mul]
      have hcard : A.card ≤ L.card + (grp D i).card := Finset.card_le_card_sdiff_add_card
      exact hcard.trans (Nat.add_le_add hRcard (hsize i hi))
    · intro j hj k hk hjk l hl v hv
      rcases Finset.mem_insert.mp hj with hj0 | hjR
      · subst j
        rcases Finset.mem_insert.mp hk with hk0 | hkR
        · exact (hjk hk0.symm).elim
        · exact hnew hkR hl hv
      · rcases Finset.mem_insert.mp hk with hk0 | hkR
        · subst k
          exact (hnew hjR hv hl).symm
        · exact hdis j hjR k hkR hjk l hl v hv

theorem lngA_sec_embed {N : ℕ} (D : Block N) (i : Fin N) (h : Sec D i) :
    (∃ e : Fin 2 ↪ Fin N, e 0 = i ∧ (∀ j, e j ∈ grp D i) ∧
      Meets D (100 * sc (xT + xD) N) (10 * sc xs N) (e 0) (e 1)) ∨
    (∃ e : Fin 3 ↪ Fin N, e 0 = i ∧ (∀ j, e j ∈ grp D i) ∧
      Meets D (100 * sc (xT + xD) N) (10 * sc xs N) (e 1) (e 2)) := by
  have hpair (k : Fin N) (hk : k ∈ grp D i) (hik : i ≠ k)
      (hm : Meets D (100 * sc (xT + xD) N) (10 * sc xs N) i k) :
      ∃ e : Fin 2 ↪ Fin N, e 0 = i ∧ (∀ j, e j ∈ grp D i) ∧
        Meets D (100 * sc (xT + xD) N) (10 * sc xs N) (e 0) (e 1) := by
    let v : Fin 2 → Fin N := ![i, k]
    have hinj : Function.Injective v := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [v]
    refine ⟨⟨v, hinj⟩, rfl, ?_, hm⟩
    intro a
    fin_cases a
    · exact lngA_grp_self D i
    · exact hk
  obtain ⟨j, hj, k, hk, hjk, hm⟩ := h
  by_cases hji : j = i
  · subst j
    exact Or.inl (hpair k hk hjk hm)
  by_cases hki : k = i
  · subst k
    obtain ⟨u, hu, hp, hv⟩ := hm
    exact Or.inl (hpair j hj hjk.symm ⟨u, hu, by rwa [norm_sub_rev], by rwa [norm_sub_rev]⟩)
  let v : Fin 3 → Fin N := ![i, j, k]
  have hinj : Function.Injective v := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [v]
  refine Or.inr ⟨⟨v, hinj⟩, rfl, ?_, hm⟩
  intro a
  fin_cases a
  · exact lngA_grp_self D i
  · exact hj
  · exact hk

end ChaosF.Proofs
