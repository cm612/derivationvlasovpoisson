module
public import RieszChaos.ProofsB.IndDAlg
public import RieszChaos.ProofsB.Mid.MidTripleNormScale
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
/-- Exact independent residual decomposition after removing the
retained three-label term. The pair part keeps the two missing means,
and the remaining triple involves K-E-R, allowing the genuine soft
split without an unaccounted transition. -/
theorem mid_independent_retained_balance {N : ℕ} (G : Fin N→Fin N→(Pos→L[ℝ]ℝ)) (x : Fin N→Pos)
    (K E : Pos→Pos) (R : Fin N→Fin N→Pos) :
    (N:ℝ)⁻¹*∑ i : Fin N,∑ j : Fin N,
      (if i≠j then G i j ((N:ℝ)⁻¹•∑ k∈Finset.univ.erase i,K (x i-x k)-E (x i)) else 0)-
      ((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>G i j (R i k)) =
      ((N:ℝ)^2)⁻¹*(∑ i : Fin N,∑ j : Fin N,if i≠j then G i j (K (x i-x j)-2•E (x i)) else 0)+
      ((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>G i j (K (x i-x k)-E (x i)-R i k)) := by
  have H := indd_alg G x K (fun _=>0) K E (fun _=>0) E (fun v=>by simp) (fun v=>by simp)
  simp only [sub_self,map_zero,ite_self,sum_const_zero,mul_zero,add_zero] at H
  rw [H]
  have hp : (∑ i : Fin N,∑ j : Fin N,if i≠j then G i j (K (x i-x j)-2•E (x i)) else 0)=
      (∑ i : Fin N,∑ j : Fin N,if i≠j then G i j (K (x i-x j)-E (x i)) else 0)-
      (∑ i : Fin N,∑ j : Fin N,if i≠j then G i j (E (x i)) else 0) := by
    simp_rw [←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>?_))
    split_ifs
    · simp only [map_sub,map_nsmul]
      ring
    · simp
  have ht : (∑ i : Fin N,∑ j : Fin N,∑ k : Fin N,
        if i≠j ∧ j≠k ∧ i≠k then G i j (K (x i-x k)-E (x i)) else 0)=
        midTripleSum (fun i j k=>G i j (K (x i-x k)-E (x i))) := by
    unfold midTripleSum
    refine Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>Finset.sum_congr rfl (fun k _=>?_)))
    by_cases h : i≠j ∧ j≠k ∧ i≠k
    · rw [if_pos h,if_pos ⟨h.1,h.2.2,h.2.1⟩]
    · rw [if_neg h,if_neg (fun hh=>h ⟨hh.1,hh.2.2,hh.2.1⟩)]
  have hs : midTripleSum (fun i j k=>G i j (K (x i-x k)-E (x i)-R i k))=
      midTripleSum (fun i j k=>G i j (K (x i-x k)-E (x i)))-midTripleSum (fun i j k=>G i j (R i k)) := by
    unfold midTripleSum
    simp_rw [←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>Finset.sum_congr rfl (fun k _=>?_)))
    split_ifs <;> simp
  rw [hp,ht,hs,inv_pow]
  ring
end RieszChaos.ProofsB
