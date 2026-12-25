module
public import ChaosF.Section4.Proofs.ContactListRemove

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- Reverse the capped-row test: omit sources with arbitrary centre
positions, then remove targets with any uncapped weight above one. -/
theorem contact_capped_omissions {κ : Type*} [DecidableEq κ] (S A : Finset κ) (K : κ→κ→ℝ)
    (Λ : ℝ) (hΛ : 0≤Λ) (hK : ∀ i j,0≤K i j) (hSym : ∀ i j,K i j=K j i)
    (hRow : ∀ j∈A,∑ i∈S,min 1 (K j i)≤Λ) :
    ∃ Bad : Finset κ,Bad⊆S ∧ (Bad.card:ℝ)≤Λ*(A.card:ℝ) ∧
      (∀ i∈S,i∉Bad→∀ j∈A,K i j≤1) ∧
      ∑ i∈S\Bad,∑ j∈A,K i j≤Λ*(A.card:ℝ) := by
  let B := fun j=>S.filter (fun i=>1<K i j)
  let Bad := A.biUnion B
  have hB (j : κ) (hj : j∈A) : ((B j).card:ℝ)≤Λ := by
    calc
      _ = ∑ _i∈B j,(1:ℝ) := by simp
      _ = ∑ i∈B j,min 1 (K j i) := by
        apply sum_congr rfl
        intro i hi
        rw [hSym j i,min_eq_left (mem_filter.mp hi).2.le]
      _ ≤ ∑ i∈S,min 1 (K j i) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _=>le_min zero_le_one (hK _ _))
      _ ≤ _ := hRow j hj
  have hBad : (Bad.card:ℝ)≤Λ*(A.card:ℝ) := by
    calc
      _ ≤ ∑ j∈A,((B j).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _j∈A,Λ := sum_le_sum hB
      _ = _ := by simp [nsmul_eq_mul,mul_comm]
  have hsmall (i : κ) (hi : i∈S) (hiB : i∉Bad) (j : κ) (hj : j∈A) : K i j≤1 := by
    exact le_of_not_gt (fun h=>hiB (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hi,h⟩⟩))
  refine ⟨Bad,?_,hBad,hsmall,?_⟩
  · intro i hi
    obtain ⟨j,hj,hi'⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hi').1
  · rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _j∈A,Λ := by
        apply sum_le_sum
        intro j hj
        calc
          _ = ∑ i∈S\Bad,min 1 (K j i) := by
            apply sum_congr rfl
            intro i hi
            rw [hSym j i,min_eq_right (hsmall i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2 j hj)]
          _ ≤ ∑ i∈S,min 1 (K j i) := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i _ _=>le_min zero_le_one (hK _ _))
          _ ≤ _ := hRow j hj
      _ = _ := by simp [nsmul_eq_mul,mul_comm]
end ChaosF.Proofs
