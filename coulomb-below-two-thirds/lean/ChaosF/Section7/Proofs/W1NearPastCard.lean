module
public import ChaosF.Section7.Proofs.W1NearPastBudget

@[expose] public section
namespace ChaosF.Proofs
open Set Finset ChaosF.S6 ChaosF.S7 Classical

/-- The lower dyadic price can be charged against the full frozen
source list. This includes late source marks not in the retained S. -/
theorem w1_near_past_card {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (Z : Config N) (S S₀ : Finset (Fin N)) (hS : S⊆S₀)
    (Q : Fin N→Fin N→Prop) (B : ℝ) (hB : 0≤B)
    (hQ : ∀ i l,Q i l→Ne F L back Z S₀ i l ∧ B≤bn F L back Z S₀ i l)
    (hnon : ∀ i l,0≤bn F L back Z S₀ i l) :
    B*((S ×ˢ S₀).filter (fun e=>Q e.1 e.2)).card≤
      ∑ i∈S₀,∑ l∈S₀.erase i,bn F L back Z S₀ i l := by
  have hdiag (i : Fin N) : ¬Q i i := fun h=>(hQ i i h).1.2.2.1 rfl
  calc
    _ = ∑ e∈(S ×ˢ S₀).filter (fun e=>Q e.1 e.2),B := by simp [nsmul_eq_mul,mul_comm]
    _ = ∑ e∈S ×ˢ S₀,if Q e.1 e.2 then B else 0 := Finset.sum_filter _ _
    _ = ∑ i∈S,∑ l∈S₀,if Q i l then B else 0 := Finset.sum_product ..
    _ ≤ ∑ i∈S,∑ l∈S₀,bn F L back Z S₀ i l := by
      apply Finset.sum_le_sum; intro i hi
      apply Finset.sum_le_sum; intro l hl
      split_ifs with h
      · exact (hQ i l h).2
      · exact hnon i l
    _ ≤ ∑ i∈S₀,∑ l∈S₀,bn F L back Z S₀ i l :=
      Finset.sum_le_sum_of_subset_of_nonneg hS (fun i _ _=>sum_nonneg (fun l _=>hnon i l))
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      have H := Finset.sum_erase_add S₀ (fun l=>bn F L back Z S₀ i l) hi
      have hz : bn F L back Z S₀ i i=0 := by
        unfold bn
        rw [if_neg (fun h=>h.2.2.1 rfl)]
      rw [hz,add_zero] at H
      exact H.symm

end ChaosF.Proofs
