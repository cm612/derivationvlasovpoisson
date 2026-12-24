module
public import ChaosF.Section6.Proofs.CoarseChainExpand

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical
set_option backward.isDefEq.respectTransparency false

theorem far_square_expand {I : Type*} [Fintype I] (K : I → I → ℝ)
    (hsym : ∀ i j,K i j=K j i) (hdiag : ∀ i,K i i=0) :
    ∑ j : I, (∑ i : I,K j i)^2 =
      (∑ t : Fin 2 → I, coarseChainDistinct (fun _ i j => K i j^2) t) +
      ∑ t : Fin 3 → I, coarseChainDistinct ![K,K] t := by
  classical
  rw [coarseChain_pair,coarseChain_triple]
  have hp : (∑ i : I,∑ j : I,if i≠j then K i j^2 else 0) = ∑ j : I,∑ i : I,K j i^2 := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases h : i=j
    · subst j; simp [hdiag]
    · simp [h]
  rw [hp]
  rw [sum_comm (f := fun i j => ∑ k : I, if i≠j ∧ i≠k ∧ j≠k then K i j*K j k else 0)]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [pow_two,sum_mul]
  simp_rw [mul_sum]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have he : K j i^2 = ∑ k : I, if i=k then K j i*K j k else 0 := by
    simp [pow_two,eq_comm]
  rw [he,←sum_add_distrib]
  apply sum_congr rfl
  intro k _
  by_cases hij : i=j
  · subst i; simp [hdiag]
  by_cases hik : i=k
  · subst k; simp [hij]
  by_cases hjk : j=k
  · subst k; simp [hdiag,hik]
  simp [hij,hik,hjk,hsym i j]

theorem far_square_row_cap {I : Type*} [Fintype I] (K : I → I → ℝ)
    (A : ℝ) (hK : ∀ i j,0≤K i j) (hr : ∀ i,∑ j,K i j≤A) (hA : 0≤A) (i : I) :
    ∑ j,K i j^2≤A^2 := by
  have hpoint (j : I) : K i j≤A := (single_le_sum (fun j _ => hK i j) (mem_univ j)).trans (hr i)
  calc
    _ ≤ ∑ j,A*K i j := sum_le_sum fun j _ => by nlinarith [mul_le_mul_of_nonneg_right (hpoint j) (hK i j)]
    _ = A*(∑ j,K i j) := (mul_sum _ _ _).symm
    _ ≤ A*A := mul_le_mul_of_nonneg_left (hr i) hA
    _ = _ := by ring
end ChaosF.Proofs
