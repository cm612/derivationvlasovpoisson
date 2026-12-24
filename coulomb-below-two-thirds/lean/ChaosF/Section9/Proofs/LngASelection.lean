module

public import ChaosF.Section9.Proofs.LngAExtract
public import ChaosF.Section9.Proofs.LngAGroupBox

/-! # Counting secondary labels using two types of disjoint witnesses -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open S9 Classical

variable {N : ℕ}

lemma lngA_selected_card {w : ℕ} (D : Block N) (R : Finset (Fin N))
    (hdis : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → ∀ l ∈ grp D i, ∀ k ∈ grp D j, l ≠ k)
    (E : (Fin w ↪ Fin N) → Prop) (c : ℝ)
    (hbound : ∀ F : Finset (Fin w ↪ Fin N), (∀ e ∈ F, E e) →
      (∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → ∀ j j', e j ≠ e' j') → (F.card : ℝ) ≤ c)
    (k : Fin w) (h : ∀ i ∈ R, ∃ e : Fin w ↪ Fin N, e k = i ∧ (∀ j, e j ∈ grp D i) ∧ E e) :
    (R.card : ℝ) ≤ c := by
  choose e he using (fun i : ↥R => h i i.property)
  let emb : ↥R ↪ (Fin w ↪ Fin N) := ⟨e, fun i j hij => Subtype.ext
    ((he i).1.symm.trans ((congrArg (fun f : Fin w ↪ Fin N => f k) hij).trans (he j).1))⟩
  let F := R.attach.map emb
  have hb : (F.card : ℝ) ≤ c := by
    apply hbound
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact (he i).2.2
    intro x hx y hy hne j j'
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hy
    exact hdis i i.property l l.property (fun hi => hne (congrArg emb (Subtype.ext hi)))
      _ ((he i).2.1 j) _ ((he l).2.1 j')
  simpa only [F, Finset.card_map, Finset.card_attach] using hb

theorem lngA_two_classes (D : Block N) (m₀ : ℕ) (A : Finset (Fin N))
    (hsize : ∀ i ∈ A, (grp D i).card ≤ m₀) (hsec : ∀ i ∈ A, Sec D i)
    (E₂ : (Fin 2 ↪ Fin N) → Prop) (E₃ : (Fin 3 ↪ Fin N) → Prop) (c₂ c₃ : ℝ)
    (h₂ : ∀ F : Finset (Fin 2 ↪ Fin N), (∀ e ∈ F, E₂ e) →
      (∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → ∀ j j', e j ≠ e' j') → (F.card : ℝ) ≤ c₂)
    (h₃ : ∀ F : Finset (Fin 3 ↪ Fin N), (∀ e ∈ F, E₃ e) →
      (∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → ∀ j j', e j ≠ e' j') → (F.card : ℝ) ≤ c₃)
    (he₂ : ∀ e : Fin 2 ↪ Fin N, e 0 ∈ A → Meets D (100 * sc (xT + xD) N)
      (10 * sc xs N) (e 0) (e 1) → E₂ e)
    (he₃ : ∀ e : Fin 3 ↪ Fin N, e 0 ∈ A → e 1 ∈ grp D (e 0) →
      Meets D (100 * sc (xT + xD) N) (10 * sc xs N) (e 1) (e 2) → E₃ e) :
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
    rcases lngA_sec_embed D i (hsec i hiA) with ⟨e,he,hg,hm⟩|⟨e,he,hg,hm⟩
    · exact (hne ⟨e,he,hg,he₂ e (he.symm ▸ hiA) hm⟩).elim
    exact ⟨e,he,hg,he₃ e (he.symm ▸ hiA) (by rw [he]; exact hg 1) hm⟩
  have hb := add_le_add hb₂ hb₃
  rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not] at hb
  exact le_trans (by exact_mod_cast hcard : (A.card : ℝ) ≤ R.card * (m₀ : ℝ))
    (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))

end ChaosF.Proofs
