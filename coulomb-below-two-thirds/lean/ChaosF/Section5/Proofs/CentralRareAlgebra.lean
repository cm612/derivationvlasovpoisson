module
public import ChaosF.Section5.Proofs.CentralQuadApply

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

/-- When i,j,k are distinct, removing repeated sources from the
two possible row sums has exactly the displayed three exceptions. -/
theorem central_rare_split {N : ℕ} (Z : Fin N→Fin N→ℝ) (hdiag : ∀ i,Z i i=0)
    (i j k : Fin N) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    (∑ l,Z j l)=Z j i+Z j k+(∑ l,if centralDistinct (i,j,k,l) then Z j l else 0) ∧
    (∑ l,Z i l)-Z i k=Z i j+(∑ l,if centralDistinct (i,j,k,l) then Z i l else 0) := by
  have h₁ (l : Fin N) : Z j l=(if l=i then Z j i else 0)+(if l=k then Z j k else 0)+
      (if centralDistinct (i,j,k,l) then Z j l else 0) := by
    by_cases hli : l=i
    · subst l; simp [centralDistinct,hik,ne_comm]
    · by_cases hlk : l=k
      · subst l; simp [centralDistinct,hik,ne_comm]
      · by_cases hlj : l=j
        · subst l; simp [centralDistinct,hij,hjk,hdiag,ne_comm]
        · have hli' : i≠l := Ne.symm hli
          have hlj' : j≠l := Ne.symm hlj
          have hlk' : k≠l := Ne.symm hlk
          simp only [centralDistinct,hij,hik,hjk,hli',hlj',hlk',true_and,ite_true,hli,hlk,ite_false,zero_add,ne_eq,not_false_eq_true]
  have h₂ (l : Fin N) : Z i l=(if l=j then Z i j else 0)+(if l=k then Z i k else 0)+
      (if centralDistinct (i,j,k,l) then Z i l else 0) := by
    by_cases hlj : l=j
    · subst l; simp [centralDistinct,hjk,ne_comm]
    · by_cases hlk : l=k
      · subst l; simp [centralDistinct,hjk,ne_comm]
      · by_cases hli : l=i
        · subst l; simp [centralDistinct,hij,hik,hdiag,ne_comm]
        · have hli' : i≠l := Ne.symm hli
          have hlj' : j≠l := Ne.symm hlj
          have hlk' : k≠l := Ne.symm hlk
          simp only [centralDistinct,hij,hik,hjk,hli',hlj',hlk',true_and,ite_true,hlj,hlk,ite_false,zero_add,ne_eq,not_false_eq_true]
  have hs₁ := sum_congr (s₁:=univ) rfl (fun l _=>h₁ l)
  have hs₂ := sum_congr (s₁:=univ) rfl (fun l _=>h₂ l)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at hs₁ hs₂
  refine ⟨hs₁,?_⟩
  linarith only [hs₂]

/-- Pointwise rare-term decomposition. The last source is unrestricted;
all repeated labels are paid by the diagonal test or the near-position
three-label test. -/
theorem central_rare_pair_algebra {N : ℕ} (D Z : Fin N→Fin N→ℝ)
    (hD : ∀ i k,0≤D i k) (hDii : ∀ i,D i i=0)
    (hZ : ∀ i k,0≤Z i k ∧ Z i k≤1) (hZii : ∀ i,Z i i=0)
    (i j : Fin N) (hij : i≠j) (κ L : ℝ) (hκ : 0≤κ ∧ κ≤1)
    (hi : ∑ l,Z i l≤L) (hj : ∑ l,Z j l≤L)
    (near : Prop) [Decidable near] (hnear : ¬near → Z j i=0 ∧ Z i j=0 ∧ ∀ k,D i k*Z j k=0) :
    (∑ k,D i k)*(κ+∑ l,Z j l)+(∑ k,D i k*((∑ l,Z i l)-Z i k))≤
      D i j*(1+2*L)+(κ+if near then 3 else 0)*(∑ k∈univ.erase j,D i k)+
      ∑ k,∑ l,if centralDistinct (i,j,k,l) then D i k*(Z j l+Z i l) else 0 := by
  let zi := ∑ l,Z i l
  let zj := ∑ l,Z j l
  let F := fun k l : Fin N=>if centralDistinct (i,j,k,l) then D i k*(Z j l+Z i l) else 0
  let b := if near then (3:ℝ) else 0
  have hzi : 0≤zi := sum_nonneg fun l _=>(hZ _ _).1
  have hzj : 0≤zj := sum_nonneg fun l _=>(hZ _ _).1
  have hL : 0≤L := hzi.trans hi
  have hsum (k : Fin N) (hkj : k≠j) :
      D i k*(κ+zj+zi-Z i k)≤(κ+b)*D i k+∑ l,F k l := by
    by_cases hki : k=i
    · subst k
      simp [hDii,F,centralDistinct]
    · have hsep := central_rare_split Z hZii i j k hij (Ne.symm hki) (Ne.symm hkj)
      have he : (∑ l,F k l)=D i k*((∑ l,if centralDistinct (i,j,k,l) then Z j l else 0)+
          (∑ l,if centralDistinct (i,j,k,l) then Z i l else 0)) := by
        rw [←sum_add_distrib,Finset.mul_sum]
        apply sum_congr rfl
        intro l _
        unfold F
        split <;> simp_all
      rw [he]
      have hsplit : D i k*(κ+zj+zi-Z i k)=
          κ*D i k+D i k*(Z j i+Z j k+Z i j)+D i k*((∑ l,if centralDistinct (i,j,k,l) then Z j l else 0)+
          (∑ l,if centralDistinct (i,j,k,l) then Z i l else 0)) := by
        have hsep₁ : zj=Z j i+Z j k+(∑ l,if centralDistinct (i,j,k,l) then Z j l else 0) := hsep.1
        have hsep₂ : zi-Z i k=Z i j+(∑ l,if centralDistinct (i,j,k,l) then Z i l else 0) := hsep.2
        nlinarith only [congrArg (fun x=>D i k*x) hsep₁,congrArg (fun x=>D i k*x) hsep₂]
      rw [hsplit]
      have hcost : D i k*(Z j i+Z j k+Z i j)≤b*D i k := by
        by_cases hn : near
        · unfold b
          rw [if_pos hn]
          exact (mul_le_mul_of_nonneg_left (show Z j i+Z j k+Z i j≤3 by linarith [(hZ j i).2,(hZ j k).2,(hZ i j).2]) (hD _ _)).trans_eq (by ring)
        · obtain ⟨h₁,h₂,h₃⟩ := hnear hn
          unfold b
          rw [if_neg hn,h₁,h₂,zero_add,add_zero,h₃]
          simp
      linarith only [hcost]
  have hdiag : D i j*(κ+zj+zi-Z i j)≤D i j*(1+2*L) :=
    mul_le_mul_of_nonneg_left (by linarith [hκ.2,(hZ i j).1]) (hD _ _)
  have he : (∑ k,D i k)*(κ+zj)+(∑ k,D i k*(zi-Z i k))=
      ∑ k,D i k*(κ+zj+zi-Z i k) := by
    rw [sum_mul,←sum_add_distrib]
    apply sum_congr rfl
    intro k _
    ring
  change (∑ k,D i k)*(κ+zj)+(∑ k,D i k*(zi-Z i k))≤D i j*(1+2*L)+(κ+b)*(∑ k∈univ.erase j,D i k)+∑ k,∑ l,F k l
  rw [he,←Finset.sum_erase_add univ (fun k=>D i k*(κ+zj+zi-Z i k)) (mem_univ j)]
  have hs : (∑ k∈univ.erase j,D i k*(κ+zj+zi-Z i k))≤(κ+b)*(∑ k∈univ.erase j,D i k)+∑ k,∑ l,F k l := by
    calc
      _ ≤ ∑ k∈univ.erase j,((κ+b)*D i k+∑ l,F k l) := sum_le_sum fun k hk=>hsum k (mem_erase.mp hk).1
      _ = (κ+b)*(∑ k∈univ.erase j,D i k)+∑ k∈univ.erase j,∑ l,F k l := by rw [sum_add_distrib,←mul_sum]
      _ ≤ _ := add_le_add_right (sum_le_sum_of_subset_of_nonneg (f:=fun k=>∑ l,F k l) (erase_subset j univ) (fun k _ _=>sum_nonneg fun l _=>by
        unfold F; split; exact mul_nonneg (hD _ _) (add_nonneg (hZ _ _).1 (hZ _ _).1); exact le_rfl)) _
  linarith only [hs,hdiag]

end ChaosF.Proofs
