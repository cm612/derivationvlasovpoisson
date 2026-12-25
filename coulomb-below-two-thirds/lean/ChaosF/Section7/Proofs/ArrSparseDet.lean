module

public import ChaosF.Section7.Proofs.TupleTrim

/-! # Covering pairs with sparse third labels -/

@[expose] public section

namespace ChaosF.Proofs

open Set Classical

theorem arr_sparse_det {N : ℕ} (S : Finset (Fin N)) (P B : Fin N → Fin N → Prop)
    (A D K : ℝ) (_hA : 0 ≤ A) (_hD : 0 ≤ D) (hK : 0 ≤ K)
    (hp : ∀ i j, P i j → i ≠ j)
    (hi : ∀ i, ((Finset.univ.filter fun e : Fin N × Fin N =>
      e.1 ∈ S ∧ e.2 ∈ S ∧ P e.1 e.2 ∧ (e.1=i ∨ e.2=i)).card:ℝ) ≤ A)
    (hb : ∀ k ∈ S, ((Finset.univ.filter fun e : Fin N × Fin N =>
      e.1 ∈ S ∧ e.2 ∈ S ∧ P e.1 e.2 ∧ B e.1 k).card:ℝ) ≤ D)
    (hm : ∀ t : ℕ, ∀ M : Fin t → Fin 3 → Fin N, Function.Injective (Function.uncurry M) →
      (∀ e, M e 0 ∈ S ∧ M e 1 ∈ S ∧ M e 2 ∈ S ∧ P (M e 0) (M e 1) ∧ B (M e 0) (M e 2)) →
      (t:ℝ) ≤ K) :
    ((Finset.univ.filter fun e : Fin N × Fin N => e.1 ∈ S ∧ e.2 ∈ S ∧ P e.1 e.2 ∧
      ∃ k ∈ S, k ≠ e.1 ∧ k ≠ e.2 ∧ B e.1 k).card:ℝ) ≤ 3*K*(A+D) := by
  let T : Finset (Fin 3 → Fin N) := Finset.univ.filter fun q =>
    Function.Injective q ∧ q 0 ∈ S ∧ q 1 ∈ S ∧ q 2 ∈ S ∧ P (q 0) (q 1) ∧ B (q 0) (q 2)
  have hcap (E : Finset (Fin 3 → Fin N)) (hE : E ⊆ T)
      (hdis : ∀ t ∈ E, ∀ u ∈ E, t ≠ u → ∀ i j, t i ≠ u j) : E.card ≤ ⌊K⌋₊ := by
    let M (e : Fin E.card) := (E.equivFin.symm e).val
    have hmem (e : Fin E.card) : M e ∈ E := (E.equivFin.symm e).property
    have hT (e : Fin E.card) := (Finset.mem_filter.mp (hE (hmem e))).2
    have hi' : Function.Injective M := fun _ _ h => E.equivFin.symm.injective (Subtype.ext h)
    apply Nat.le_floor
    refine hm E.card M ?_ (fun e => (hT e).2)
    rintro ⟨e,i⟩ ⟨f,j⟩ heq
    have hef : e = f := by
      by_contra hne
      exact hdis _ (hmem e) _ (hmem f) (fun h => hne (hi' h)) i j heq
    subst f
    have hij := (hT e).1 (show M e i = M e j from heq)
    exact Prod.ext rfl hij
  obtain ⟨⟨O,hO,hcover⟩,_⟩ := tuple_trim_proof 3 ⌊K⌋₊ T (by decide) hcap
  let C (i : Fin N) := Finset.univ.filter fun e : Fin N × Fin N =>
    e.1 ∈ S ∧ e.2 ∈ S ∧ P e.1 e.2 ∧ (e.1=i ∨ e.2=i)
  let E (i : Fin N) := Finset.univ.filter fun e : Fin N × Fin N =>
    e.1 ∈ S ∧ e.2 ∈ S ∧ P e.1 e.2 ∧ B e.1 i
  let R := Finset.univ.filter fun e : Fin N × Fin N => e.1 ∈ S ∧ e.2 ∈ S ∧ P e.1 e.2 ∧
    ∃ k ∈ S, k ≠ e.1 ∧ k ≠ e.2 ∧ B e.1 k
  have hsub : R ⊆ (O ∩ S).biUnion fun i => C i ∪ E i := by
    intro e he
    obtain ⟨_,h₁,h₂,hP,k,hk,hk₁,hk₂,hB⟩ := Finset.mem_filter.mp he
    let q : Fin 3 → Fin N := ![e.1,e.2,k]
    have hq : Function.Injective q := by
      intro i j h
      have hne := hp _ _ hP
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hne h).elim
      · exact (hk₁ h.symm).elim
      · exact (hne h.symm).elim
      · rfl
      · exact (hk₂ h.symm).elim
      · exact (hk₁ h).elim
      · exact (hk₂ h).elim
      · rfl
    have hT : q ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq,h₁,h₂,hk,hP,hB⟩
    obtain ⟨i,hi'⟩ := hcover q hT
    fin_cases i
    · exact Finset.mem_biUnion.mpr ⟨e.1,Finset.mem_inter.mpr ⟨hi',h₁⟩,Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁,h₂,hP,Or.inl rfl⟩)⟩
    · exact Finset.mem_biUnion.mpr ⟨e.2,Finset.mem_inter.mpr ⟨hi',h₂⟩,Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁,h₂,hP,Or.inr rfl⟩)⟩
    · exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_inter.mpr ⟨hi',hk⟩,Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁,h₂,hP,hB⟩)⟩
  have hOc : (O.card:ℝ) ≤ 3*K :=
    (by exact_mod_cast hO : (O.card:ℝ) ≤ 3*(⌊K⌋₊:ℝ)).trans
      (mul_le_mul_of_nonneg_left (Nat.floor_le hK) (by norm_num))
  change (R.card:ℝ) ≤ _
  calc
    _ ≤ ∑ i ∈ O ∩ S, ((C i ∪ E i).card:ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ O ∩ S, (A+D) := by
      apply Finset.sum_le_sum
      intro i hS
      have h := (Finset.mem_inter.mp hS).2
      exact (by exact_mod_cast Finset.card_union_le (C i) (E i) :
        ((C i ∪ E i).card:ℝ) ≤ (C i).card+(E i).card).trans (add_le_add (hi i) (hb i h))
    _ = ((O ∩ S).card:ℝ)*(A+D) := by simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((by exact_mod_cast Finset.card_le_card Finset.inter_subset_left :
        ((O ∩ S).card:ℝ) ≤ O.card).trans hOc) (add_nonneg _hA _hD)

end ChaosF.Proofs
