module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

/-- After a capped kernel sum is controlled, delete receivers of all
heavy pairs. The number of additional deleted receivers is at most
the capped sum, and the original uncapped sum on the final list is
bounded by the threshold times this budget. -/
theorem cur_delete_heavy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : ι→ι→ℝ) (hH : ∀ i j,0≤H i j) (D : Finset ι) (s B : ℝ) (hs : 0<s)
    (hSum : (∑ i∈Dᶜ,∑ j∈Dᶜ.erase i,min 1 (H i j/s))≤B) :
    ∃ E : Finset ι,D⊆E ∧ (E.card:ℝ)≤D.card+B ∧
      (∑ i∈Eᶜ,∑ j∈Eᶜ.erase i,H i j)≤s*B := by
  classical
  let U := fun i j=>min 1 (H i j/s)
  have hU (i j : ι) : 0≤U i j := le_min zero_le_one (div_nonneg (hH _ _) hs.le)
  let A := Dᶜ.filter (fun i=>∃ j∈Dᶜ.erase i,s<H i j)
  have hA : (A.card:ℝ)≤B := by
    refine le_trans ?_ hSum
    rw [show (A.card:ℝ)=∑ _∈A,(1:ℝ) by simp]
    calc
      _ ≤ ∑ i∈A,∑ j∈Dᶜ.erase i,U i j := by
        apply sum_le_sum
        intro i hi
        obtain ⟨j,hj,hij⟩ := (mem_filter.mp hi).2
        have he : U i j=1 := min_eq_left ((le_div_iff₀ hs).mpr (by simpa using hij.le))
        rw [←he]
        exact single_le_sum (fun j _=>hU i j) hj
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _=>sum_nonneg fun j _=>hU i j)
  have hS : (D∪A)ᶜ⊆Dᶜ := by intro i hi; simp at hi ⊢; exact hi.1
  refine ⟨D∪A,subset_union_left,?_,?_⟩
  · have hcard : ((D∪A).card:ℝ)≤(D.card:ℝ)+A.card := by exact_mod_cast card_union_le D A
    linarith
  · calc
      _ = s*(∑ i∈(D∪A)ᶜ,∑ j∈(D∪A)ᶜ.erase i,U i j) := by
        simp only [mul_sum]
        apply sum_congr rfl
        intro i hi
        apply sum_congr rfl
        intro j hj
        have hnot : i∉A := fun he=>mem_compl.mp hi (mem_union_right D he)
        have hj' : j∈Dᶜ.erase i := erase_subset_erase _ hS hj
        have hle : H i j≤s := by
          by_contra! hh
          exact hnot (mem_filter.mpr ⟨hS hi,j,hj',hh⟩)
        dsimp [U]
        rw [min_eq_right ((div_le_one hs).mpr hle)]
        field_simp
      _ ≤ s*(∑ i∈Dᶜ,∑ j∈Dᶜ.erase i,U i j) := by
        apply mul_le_mul_of_nonneg_left _ hs.le
        refine (sum_le_sum fun i _=>sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ hS) (fun j _ _=>hU i j)).trans ?_
        exact sum_le_sum_of_subset_of_nonneg hS (fun i _ _=>sum_nonneg fun j _=>hU i j)
      _ ≤ _ := mul_le_mul_of_nonneg_left hSum hs.le

end ChaosF.Proofs
