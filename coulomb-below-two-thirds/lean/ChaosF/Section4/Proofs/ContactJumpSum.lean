module
public import ChaosF.Section4.Proofs.ContactJumpPrice

@[expose] public section
namespace ChaosF.Proofs
open Set Classical
set_option backward.isDefEq.respectTransparency false

theorem contact_insert_mem {ι : Type*} [Fintype ι] (s t : ι→ℝ) (u : ℝ) (j : ι) :
    j∈contactRight s t u \ contactLeft s t u ↔ s j=u ∧ u<t j := by
  classical
  simp only [contactRight,contactLeft,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    refine ⟨le_antisymm h.1.1 ?_,h.1.2⟩
    by_contra! h'
    exact h.2 ⟨h',h.1.2.le⟩
  · rintro ⟨rfl,h⟩
    exact ⟨⟨le_rfl,h⟩,fun h'=>lt_irrefl _ h'.1⟩

theorem contact_remove_mem {ι : Type*} [Fintype ι] (s t : ι→ℝ) (u : ℝ) (j : ι) :
    j∈contactLeft s t u \ contactRight s t u ↔ t j=u ∧ s j<u := by
  classical
  simp only [contactRight,contactLeft,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    refine ⟨le_antisymm ?_ h.1.2,h.1.1⟩
    by_contra! h'
    exact h.2 ⟨h.1.1.le,h'⟩
  · rintro ⟨rfl,h⟩
    exact ⟨⟨h,le_rfl⟩,fun h'=>lt_irrefl _ h'.2⟩

/-- The sum of the values of inserted summands, over all switch times,
is at most the sum of their values at their individual insertion times. -/
theorem contact_insert_sum {ι : Type*} [Fintype ι] (s t : ι→ℝ) (J : Finset ℝ)
    (F : ι→ℝ→ℝ) (hF : ∀ j,0≤F j (s j)) :
    ∑ u∈J,∑ j∈contactRight s t u \ contactLeft s t u,F j u ≤ ∑ j : ι,F j (s j) := by
  classical
  have he (u : ℝ) : ∑ j∈contactRight s t u \ contactLeft s t u,F j u =
      ∑ j : ι, if s j=u ∧ u<t j then F j u else 0 := by
    have hset : contactRight s t u \ contactLeft s t u =
        Finset.univ.filter (fun j=>s j=u ∧ u<t j) := by ext j; rw [contact_insert_mem]; simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rw [hset,Finset.sum_filter]
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j hj
  by_cases hs : s j∈J
  · rw [Finset.sum_eq_single (s j)]
    · by_cases h : s j<t j <;> simp [h,hF]
    · intro b hb hne; simp [Ne.symm hne]
    · exact fun hn=>(hn hs).elim
  · have hz : ∑ u∈J,(if s j=u ∧ u<t j then F j u else 0)=0 := by
      apply Finset.sum_eq_zero
      intro u hu
      have hne : s j≠u := fun h=>hs (h ▸ hu)
      simp [hne]
    rw [hz]; exact hF j

theorem contact_remove_sum {ι : Type*} [Fintype ι] (s t : ι→ℝ) (J : Finset ℝ)
    (F : ι→ℝ→ℝ) (hF : ∀ j,0≤F j (t j)) :
    ∑ u∈J,∑ j∈contactLeft s t u \ contactRight s t u,F j u ≤ ∑ j : ι,F j (t j) := by
  classical
  have he (u : ℝ) : ∑ j∈contactLeft s t u \ contactRight s t u,F j u =
      ∑ j : ι, if t j=u ∧ s j<u then F j u else 0 := by
    have hset : contactLeft s t u \ contactRight s t u =
        Finset.univ.filter (fun j=>t j=u ∧ s j<u) := by ext j; rw [contact_remove_mem]; simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rw [hset,Finset.sum_filter]
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j hj
  by_cases ht : t j∈J
  · rw [Finset.sum_eq_single (t j)]
    · by_cases h : s j<t j <;> simp [h,hF]
    · intro b hb hne; simp [Ne.symm hne]
    · exact fun hn=>(hn ht).elim
  · have hz : ∑ u∈J,(if t j=u ∧ s j<u then F j u else 0)=0 := by
      apply Finset.sum_eq_zero
      intro u hu
      have hne : t j≠u := fun h=>ht (h ▸ hu)
      simp [hne]
    rw [hz]; exact hF j

/-- Summing the Hessian jump bound charges only the endpoint values of
each summand on each fixed-set physical label. -/
theorem contact_total_jump {ι κ : Type*} [Fintype ι] (s t : ι→ℝ) (F : ι→ℝ×Phase→ℝ)
    (hF : ∀ j,ContDiff ℝ (⊤ : ℕ∞) (F j))
    (U : Finset κ) (Z : ℝ→κ→Phase) (J : Finset ℝ) (C : ℝ) (hC : 0≤C)
    (hn : ∀ j u z,0≤F j (u,z))
    (hD : ∀ u∈J,∀ i∈U,∀ j∈(contactRight s t u \ contactLeft s t u)∪(contactLeft s t u \ contactRight s t u),
      ‖iteratedFDeriv ℝ 2 (fun v => F j (u,((Z u i).1,v))) (Z u i).2‖≤C*F j (u,Z u i)) :
    ∑ u∈J,∑ i∈U,‖Work.jump (contact_test s t F) u (Z u i).1 (Z u i).2‖ ≤
      C*((∑ j : ι,∑ i∈U,F j (s j,Z (s j) i)) + ∑ j : ι,∑ i∈U,F j (t j,Z (t j) i)) := by
  classical
  calc
    _ ≤ ∑ u∈J,∑ i∈U,C*((∑ j∈contactRight s t u \ contactLeft s t u,F j (u,Z u i))+
      ∑ j∈contactLeft s t u \ contactRight s t u,F j (u,Z u i)) := by
      apply Finset.sum_le_sum
      intro u hu
      apply Finset.sum_le_sum
      intro i hi
      exact contact_jump_bound s t F hF u (Z u i).1 (Z u i).2 C (hD u hu i hi)
    _ = C*((∑ i∈U,∑ u∈J,∑ j∈contactRight s t u \ contactLeft s t u,F j (u,Z u i))+
      ∑ i∈U,∑ u∈J,∑ j∈contactLeft s t u \ contactRight s t u,F j (u,Z u i)) := by
      rw [Finset.sum_comm (s:=J) (t:=U)]
      simp_rw [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply add_le_add
      · calc
          _ ≤ ∑ i∈U,∑ j : ι,F j (s j,Z (s j) i) :=
            Finset.sum_le_sum fun i _=>contact_insert_sum s t J (fun j u=>F j (u,Z u i)) (fun j=>hn j _ _)
          _ = _ := Finset.sum_comm
      · calc
          _ ≤ ∑ i∈U,∑ j : ι,F j (t j,Z (t j) i) :=
            Finset.sum_le_sum fun i _=>contact_remove_sum s t J (fun j u=>F j (u,Z u i)) (fun j=>hn j _ _)
          _ = _ := Finset.sum_comm

end ChaosF.Proofs
