module

public import ChaosF.Section9.Proofs.LngASelection

/-! # Part F, Section 9: two witness classes for a symmetric relation on a group -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block)
open S9 Classical

private lemma lngA_colour_embed {N : ℕ} (D : Block N) (M : Fin N → Fin N → Prop)
    (hsymm : ∀ i j, M i j → M j i) (i : Fin N)
    (h : ∃ j ∈ grp D i, ∃ k ∈ grp D i, j ≠ k ∧ M j k) :
    (∃ e : Fin 2 ↪ Fin N, e 0 = i ∧ (∀ j, e j ∈ grp D i) ∧
      M (e 0) (e 1)) ∨
    (∃ e : Fin 3 ↪ Fin N, e 0 = i ∧ (∀ j, e j ∈ grp D i) ∧
      M (e 1) (e 2)) := by
  have hpair (k : Fin N) (hk : k ∈ grp D i) (hik : i ≠ k)
      (hm : M i k) :
      ∃ e : Fin 2 ↪ Fin N, e 0 = i ∧ (∀ j, e j ∈ grp D i) ∧
        M (e 0) (e 1) := by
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
    exact Or.inl (hpair j hj hjk.symm (hsymm j i hm))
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

theorem lngA_colour {N : ℕ} (D : Block N) (m₀ : ℕ) (A : Finset (Fin N))
    (hsize : ∀ i ∈ A, (grp D i).card ≤ m₀) (M : Fin N → Fin N → Prop)
    (hsymm : ∀ i j, M i j → M j i)
    (hsec : ∀ i ∈ A, ∃ j ∈ grp D i, ∃ k ∈ grp D i, j ≠ k ∧ M j k)
    (E₂ : (Fin 2 ↪ Fin N) → Prop) (E₃ : (Fin 3 ↪ Fin N) → Prop) (c₂ c₃ : ℝ)
    (h₂ : ∀ F : Finset (Fin 2 ↪ Fin N), (∀ e ∈ F, E₂ e) →
      (∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → ∀ j j', e j ≠ e' j') → (F.card : ℝ) ≤ c₂)
    (h₃ : ∀ F : Finset (Fin 3 ↪ Fin N), (∀ e ∈ F, E₃ e) →
      (∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → ∀ j j', e j ≠ e' j') → (F.card : ℝ) ≤ c₃)
    (he₂ : ∀ e : Fin 2 ↪ Fin N, e 0 ∈ A → (∀ j, e j ∈ grp D (e 0)) →
      M (e 0) (e 1) → E₂ e)
    (he₃ : ∀ e : Fin 3 ↪ Fin N, e 0 ∈ A → (∀ j, e j ∈ grp D (e 0)) →
      M (e 1) (e 2) → E₃ e) :
    (A.card : ℝ) ≤ (c₂ + c₃) * m₀ := by
  obtain ⟨R,hR,hcard,hdis⟩ := lngA_extract D A hsize
  let Q := fun i => ∃ e : Fin 2 ↪ Fin N, e 0 = i ∧ (∀ j, e j ∈ grp D i) ∧ E₂ e
  letI : DecidablePred Q := fun _ => Classical.propDecidable _
  have hdis' (p : Fin N → Prop) [DecidablePred p] : ∀ i ∈ R.filter p, ∀ j ∈ R.filter p, i ≠ j →
      ∀ l ∈ grp D i, ∀ k ∈ grp D j, l ≠ k :=
    fun i hi j hj => hdis i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
  have hb₂ := lngA_selected_card D (R.filter Q) (hdis' Q) E₂ c₂ h₂ 0 (fun i hi => (Finset.mem_filter.mp hi).2)
  have hb₃ : ((R.filter fun i => ¬Q i).card : ℝ) ≤ c₃ := by
    refine lngA_selected_card D (R.filter fun i => ¬Q i) (hdis' (fun i => ¬Q i)) E₃ c₃ h₃ 0 ?_
    intro i hi
    obtain ⟨hir, hne⟩ := Finset.mem_filter.mp hi
    have hiA := hR hir
    rcases lngA_colour_embed D M hsymm i (hsec i hiA) with ⟨e,he,hg,hm⟩|⟨e,he,hg,hm⟩
    · exact (hne ⟨e,he,hg,he₂ e (he.symm ▸ hiA) (by simpa only [he] using hg) hm⟩).elim
    exact ⟨e,he,hg,he₃ e (he.symm ▸ hiA) (by simpa only [he] using hg) hm⟩
  have hb := add_le_add hb₂ hb₃
  rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not] at hb
  exact le_trans (by exact_mod_cast hcard : (A.card : ℝ) ≤ R.card * (m₀ : ℝ))
    (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))

end ChaosF.Proofs
