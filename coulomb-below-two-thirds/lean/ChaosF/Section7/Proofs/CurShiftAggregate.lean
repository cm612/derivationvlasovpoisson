module
public import ChaosF.Section7.Proofs.CurShiftShellAll

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical
set_option backward.isDefEq.respectTransparency false

private theorem cur_ordered_pair_swap_fin {N : ℕ} (S : Finset (Fin N))
    (A B : Fin N→Fin N→ℝ) (hA : ∀ i j,A i j=A j i) :
    (∑ i∈S,∑ j∈S.erase i,A i j*(B i j+B j i))=
      2*(∑ i∈S,∑ j∈S.erase i,A i j*B i j) := by
  classical
  have H : (∑ i∈S,∑ j∈S.erase i,A i j*B j i)=∑ i∈S,∑ j∈S.erase i,A i j*B i j := by
    simp only [←Finset.filter_ne',Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hA j i]
    by_cases h : i=j <;> simp [h,ne_comm]
  simp_rw [mul_add,Finset.sum_add_distrib]
  rw [H]
  ring

/-- Scalar summation of all nonnegative ordered-pair costs. The
symmetry is needed only for fine prices, not the receiver kernels. -/
theorem cur_aggregate_pair_cost {N : ℕ} {ι : Type*} [Fintype ι]
    (S : Finset (Fin N)) (W V : ι→Fin N→Fin N→ℝ)
    (C D E : Fin N→Fin N→ℝ) (hW : ∀ r i j,W r i j=W r j i)
    (hV : ∀ r i j,V r i j=V r j i)
    (a b d u v : ℝ)
    (A : Fin N→Fin N→ℝ)
    (hA : ∀ i∈S,∀ j∈S.erase i,
      A i j≤ u*((a+b*(∑ k∈(Finset.univ.erase i).erase j,C i k)+d*(∑ k∈(Finset.univ.erase i).erase j,D i k))+
        (a+b*(∑ k∈(Finset.univ.erase j).erase i,C j k)+d*(∑ k∈(Finset.univ.erase j).erase i,D j k)))*(∑ r,W r i j)+
        v*(∑ r,V r i j)*((∑ k∈(Finset.univ.erase i).erase j,E i k)+(∑ k∈(Finset.univ.erase j).erase i,E j k))) :
    ∑ i∈S,∑ j∈S.erase i,A i j≤
      2*u*(∑ r : ι,(a*curPriceSum S (W r)+b*curStarSum S (W r) C+d*curStarSum S (W r) D))+
      2*v*(∑ r,curStarSum S (V r) E) := by
  let P := fun i j=>a+b*(∑ k∈(Finset.univ.erase i).erase j,C i k)+d*(∑ k∈(Finset.univ.erase i).erase j,D i k)
  let Q := fun i j=>∑ k∈(Finset.univ.erase i).erase j,E i k
  let X := fun i j=>∑ r,W r i j
  let Y := fun i j=>∑ r,V r i j
  have hX (i j : Fin N) : X i j=X j i := Finset.sum_congr rfl fun r _=>hW r i j
  have hY (i j : Fin N) : Y i j=Y j i := Finset.sum_congr rfl fun r _=>hV r i j
  have hx := cur_ordered_pair_swap_fin S X P hX
  have hy := cur_ordered_pair_swap_fin S Y Q hY
  have h1 : (∑ i∈S,∑ j∈S.erase i,X i j*P i j)=
      ∑ r : ι,(a*curPriceSum S (W r)+b*curStarSum S (W r) C+d*curStarSum S (W r) D) := by
    unfold X
    simp_rw [Finset.sum_mul]
    have he (i : Fin N) : (∑ j∈S.erase i,∑ r,W r i j*P i j)=∑ r,∑ j∈S.erase i,W r i j*P i j := Finset.sum_comm
    simp_rw [he]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    unfold P curPriceSum curStarSum
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [←Finset.mul_sum]
    ring
  have h2 : (∑ i∈S,∑ j∈S.erase i,Y i j*Q i j)=∑ r,curStarSum S (V r) E := by
    unfold Y
    simp_rw [Finset.sum_mul]
    have he (i : Fin N) : (∑ j∈S.erase i,∑ r,V r i j*Q i j)=∑ r,∑ j∈S.erase i,V r i j*Q i j := Finset.sum_comm
    simp_rw [he]
    rw [Finset.sum_comm]
    rfl
  calc
    _ ≤ ∑ i∈S,∑ j∈S.erase i,(u*(X i j*(P i j+P j i))+v*(Y i j*(Q i j+Q j i))) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      have H := hA i hi j hj
      change A i j≤u*(P i j+P j i)*X i j+v*Y i j*(Q i j+Q j i) at H
      nlinarith only [H]
    _ = _ := by
      simp_rw [Finset.sum_add_distrib,←Finset.mul_sum,hx,hy,h1,h2]
      simp only [Finset.sum_add_distrib,←Finset.mul_sum]
      ring

end ChaosF.Proofs
