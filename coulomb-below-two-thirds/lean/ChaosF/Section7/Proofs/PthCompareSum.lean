module

public import ChaosF.Section7.RestartDefs

/-! # Adding and restricting the costs of ordered pairs -/

@[expose] public section

namespace ChaosF.Proofs

open Classical S6 S7

variable {N : ℕ}

noncomputable def pth_total (S : Finset (Fin N)) (Q : Fin N → Fin N → Prop)
    (f : Fin N → Fin N → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (Q i), f i j

variable (S : Finset (Fin N)) (Q R : Fin N → Fin N → Prop)
  (f g : Fin N → Fin N → ℝ)

lemma pth_total_mono (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Q i j → f i j ≤ g i j) :
    pth_total S Q f ≤ pth_total S Q g := by
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨hj,hq⟩ := Finset.mem_filter.mp hj
  obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
  exact h i hi j hj hne.symm hq

lemma pth_total_restrict (h : ∀ i j, Q i j → R i j)
    (hn : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → R i j → 0 ≤ f i j) :
    pth_total S Q f ≤ pth_total S R f := by
  apply Finset.sum_le_sum
  intro i hi
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,h i j (Finset.mem_filter.mp hj).2⟩
  · intro j hj _
    obtain ⟨hj,hr⟩ := Finset.mem_filter.mp hj
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    exact hn i hi j hj hne.symm hr

lemma pth_total_add : pth_total S Q (fun i j => f i j + g i j) =
    pth_total S Q f + pth_total S Q g := by
  simp only [pth_total, Finset.sum_add_distrib]

lemma pth_total_mul (a : ℝ) : pth_total S Q (fun i j => a * f i j) =
    a * pth_total S Q f := by
  simp only [pth_total, Finset.mul_sum]

lemma pth_total_sum {α : Type*} (s : Finset α) (w : α → Fin N → Fin N → ℝ) :
    pth_total S Q (fun i j => ∑ a ∈ s, w a i j) =
    ∑ a ∈ s, pth_total S Q (w a) := by
  unfold pth_total
  rw [Finset.sum_comm (s := s)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

lemma pth_total_split : pth_total S (fun i j => Q i j ∨ R i j) f =
    pth_total S Q f + pth_total S (fun i j => ¬ Q i j ∧ R i j) f := by
  simp only [pth_total, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : Q i j <;> simp [h]

lemma pth_total_union (hn : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → R i j → 0 ≤ f i j) :
    pth_total S (fun i j => Q i j ∨ R i j) f ≤ pth_total S Q f + pth_total S R f := by
  rw [pth_total_split]
  exact add_le_add le_rfl (pth_total_restrict S _ R f (fun _ _ h => h.2) hn)

lemma pth_total_all :
    pth_total S (fun _ _ => True) f = ∑ i ∈ S, ∑ j ∈ S.erase i, f i j := by
  simp [pth_total]

end ChaosF.Proofs
