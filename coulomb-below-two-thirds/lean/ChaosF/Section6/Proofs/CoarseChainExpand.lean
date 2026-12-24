module
public import ChaosF.Section6.Proofs.CoarseChainTest

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical
private theorem inj0 {I : Type*} (t : Fin 0 → I) : Function.Injective t := fun i => Fin.elim0 i

theorem coarseChain_pair {I : Type*} [Fintype I] (f : I → I → ℝ) :
    ∑ t : Fin 2 → I, coarseChainDistinct (fun _ => f) t =
      ∑ i : I, ∑ j : I, if i ≠ j then f i j else 0 := by
  classical
  rw [coarse_sum_cons]
  apply sum_congr rfl
  intro i _
  rw [coarse_sum_cons]
  apply sum_congr rfl
  intro j _
  simp [coarseChainDistinct,coarseChain,Fin.cons_injective_iff,Set.mem_range,Fin.exists_fin_succ,inj0]

theorem coarseChain_triple {I : Type*} [Fintype I] (f g : I → I → ℝ) :
    ∑ t : Fin 3 → I, coarseChainDistinct ![f,g] t =
      ∑ i : I, ∑ j : I, ∑ k : I, if i≠j ∧ i≠k ∧ j≠k then f i j*g j k else 0 := by
  classical
  rw [coarse_sum_cons]
  apply sum_congr rfl
  intro i _
  rw [coarse_sum_cons]
  apply sum_congr rfl
  intro j _
  rw [coarse_sum_cons]
  apply sum_congr rfl
  intro k _
  simp [coarseChainDistinct,coarseChain,Fin.cons_injective_iff,Set.mem_range,Fin.exists_fin_succ,Fin.prod_univ_succ,not_or,inj0,and_assoc]

theorem coarseChain_quad {I : Type*} [Fintype I] (f g h : I → I → ℝ) :
    ∑ t : Fin 4 → I, coarseChainDistinct ![f,g,h] t =
      ∑ i : I, ∑ j : I, ∑ k : I, ∑ l : I,
        if i≠j ∧ i≠k ∧ i≠l ∧ j≠k ∧ j≠l ∧ k≠l then f i j*g j k*h k l else 0 := by
  classical
  rw [coarse_sum_cons]
  apply sum_congr rfl
  intro i _
  rw [coarse_sum_cons]
  apply sum_congr rfl
  intro j _
  rw [coarse_sum_cons]
  apply sum_congr rfl
  intro k _
  rw [coarse_sum_cons]
  apply sum_congr rfl
  intro l _
  simp [coarseChainDistinct,coarseChain,Fin.cons_injective_iff,Set.mem_range,Fin.exists_fin_succ,Fin.prod_univ_succ,not_or,mul_assoc,and_assoc,inj0]
end ChaosF.Proofs
