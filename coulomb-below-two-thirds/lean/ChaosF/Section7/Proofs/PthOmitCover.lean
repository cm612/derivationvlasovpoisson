module

public import ChaosF.Section7.Proofs.PthCompareSum

/-! # Aggregating finitely many pair tests -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (S : Finset (Fin N)) (Q R : Fin N → Fin N → Prop)
    (f : Fin N → Fin N → ℝ)

lemma pth_omit_indicator :
    pth_total S Q (fun i j => if R i j then f i j else 0) =
      pth_total S (fun i j => Q i j ∧ R i j) f := by
  simp only [pth_total, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : Q i j <;> simp [h]

lemma pth_omit_target (H : Fin N → Prop) :
    pth_total S (fun i _ => H i) f =
      ∑ i ∈ S.filter H, ∑ j ∈ S.erase i, f i j := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : H i <;> simp [hi]

lemma pth_omit_cover {α : Type*} (J : Finset α) (P : α → Fin N → Fin N → Prop)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Q i j → ∃ p ∈ J, P p i j)
    (hf : ∀ i j, 0 ≤ f i j) :
    pth_total S Q f ≤ ∑ p ∈ J, pth_total S (P p) f := by
  let g := fun p i j => if P p i j then f i j else 0
  calc
    _ ≤ pth_total S Q (fun i j => ∑ p ∈ J, g p i j) := by
      refine pth_total_mono S Q _ _ ?_
      intro i hi j hj hij hq
      obtain ⟨p,hp,hp'⟩ := h i hi j hj hij hq
      refine le_trans ?_ (Finset.single_le_sum (f := fun p => g p i j) ?_ hp)
      · simp [g,hp']
      · intro q _
        unfold g
        split
        · exact hf i j
        · exact le_rfl
    _ = ∑ p ∈ J, pth_total S Q (g p) := pth_total_sum S Q J g
    _ ≤ _ := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [show pth_total S Q (g p) = _ from pth_omit_indicator S Q (P p) f]
      exact pth_total_restrict S _ _ _ (fun i j h => h.2) (fun i _ j _ _ _ => hf i j)

end ChaosF.Proofs
