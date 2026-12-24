module
public import ChaosF.Section4.StepDefs

@[expose] public section
namespace ChaosF.Proofs
open Finset

theorem future_comp_mem {N : ℕ} (I : Step N) (Z : ℝ→Config N) (i j : Fin N) :
    j∈I.comp Z i ↔ (I.graph Z).Reachable i j := by
  classical
  simp [Step.comp]

/-- Delete the components meeting a new omission set only from the
target list. The original source list remains available. -/
theorem future_component_omit {N : ℕ} (I : Step N) (Z : ℝ→Config N) (Λ : ℝ) (m₁ : ℕ)
    (S O : Finset (Fin N)) (hS : I.IsList Z Λ m₁ S) :
    ∃ S'⊆S,Disjoint S' O ∧ (S'ᶜ.card : ℝ)≤Λ*I.P+(m₁:ℝ)*O.card ∧
      (∀ i∈S',I.comp Z i⊆S') ∧ Disjoint S' I.J ∧
      (∀ i∈S',(I.comp Z i).card≤m₁) ∧
      ∀ i∈S',∀ u∈Set.Icc I.a I.b,‖(Z u i).2‖≤2*logScale N^2 := by
  classical
  let D := (O∩S).biUnion fun i=>I.comp Z i
  let S' := S\D
  have hD : D.card≤m₁*O.card := by
    calc
      _ ≤ ∑ i∈O∩S,(I.comp Z i).card := card_biUnion_le
      _ ≤ ∑ _i∈O∩S,m₁ := sum_le_sum fun i hi=>hS.bounded i (mem_inter.mp hi).2
      _ = (O∩S).card*m₁ := by simp
      _ ≤ _ := by rw [mul_comm m₁]; exact Nat.mul_le_mul_right _ (card_le_card inter_subset_left)
  have hsub : S'⊆S := sdiff_subset
  refine ⟨S',hsub,?_,?_,?_,hS.avoid.mono_left hsub,?_,?_⟩
  · apply disjoint_left.mpr
    intro i hiS hiO
    exact (mem_sdiff.mp hiS).2 (mem_biUnion.mpr ⟨i,mem_inter.mpr ⟨hiO,hsub hiS⟩,(future_comp_mem I Z i i).mpr SimpleGraph.Reachable.rfl⟩)
  · have hcompl : S'ᶜ⊆Sᶜ∪D := by
      intro i hi
      by_cases h : i∈S
      · exact mem_union.mpr (Or.inr (by by_contra hd; exact (mem_compl.mp hi) (mem_sdiff.mpr ⟨h,hd⟩)))
      · exact mem_union.mpr (Or.inl (mem_compl.mpr h))
    have hc := (card_le_card hcompl).trans ((card_union_le _ _).trans (Nat.add_le_add_left hD _))
    have hc' : (S'ᶜ.card:ℝ)≤(Sᶜ.card:ℝ)+(m₁:ℝ)*O.card := by exact_mod_cast hc
    exact hc'.trans (add_le_add_left hS.missing _)
  · intro i hi j hj
    refine mem_sdiff.mpr ⟨hS.closed i (hsub hi) hj,?_⟩
    intro hjD
    obtain ⟨k,hk,hkj⟩ := mem_biUnion.mp hjD
    exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨k,hk,(future_comp_mem I Z k i).mpr
      (((future_comp_mem I Z k j).mp hkj).trans ((future_comp_mem I Z i j).mp hj).symm)⟩)
  · intro i hi; exact hS.bounded i (hsub hi)
  · intro i hi u hu; exact hS.speed i (hsub hi) u hu
end ChaosF.Proofs
