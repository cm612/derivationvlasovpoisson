module
public import ChaosF.Section5.Proofs.BallVisitPairTest

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical Finset

/-- The two incidences of an ordered pair are paid by its row and
column budgets. -/
theorem ball_pair_incidence {N : ℕ} (F : Fin N→Fin N→ℝ) (hF : ∀ i j,0≤F i j)
    {J : ℝ} (hrow : ∀ i,∑ j,F i j≤J) (hcol : ∀ j,∑ i,F i j≤J) (k : Fin N) :
    ∑ p∈univ.filter (fun p : Fin N×Fin N=>k∈ballPairSupport p),F p.1 p.2≤2*J := by
  rw [sum_filter]
  calc
    _ ≤ ∑ p : Fin N×Fin N,((if p.1=k then F p.1 p.2 else 0)+(if p.2=k then F p.1 p.2 else 0)) := by
      apply sum_le_sum
      intro p _
      by_cases h₁ : p.1=k <;> by_cases h₂ : p.2=k <;>
        simp [ballPairSupport,h₁,h₂,hF,eq_comm (a:=k)]
    _ = (∑ j,F k j)+(∑ i,F i k) := by
      rw [sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type]
      have h₁ : ∀ i,(∑ j : Fin N,if i=k then F i j else 0)=if i=k then ∑ j,F i j else 0 := by
        intro i; by_cases h : i=k <;> simp [h]
      simp_rw [h₁]
      simp
    _ ≤ _ := by linarith only [hrow k,hcol k]

/-- Apply the adaptive pair test to a retained list with the symmetric
visit-row cap. This is the precise weighted pair estimate used in
ball_visits; the deletion list can depend on the sampled array. -/
theorem ball_visit_pair_apply {α : Type} {N : ℕ} (Z : Fin N→α) (A : Set α)
    (W : α→α→ℝ) (hW : ∀ x y,0≤W x y) (hWs : ∀ x y,W x y=W y x)
    (S : Finset (Fin N)) {J : ℝ} (hJ : 0≤J)
    (hrow : ∀ i,∑ j∈S.erase i,W (Z i) (Z j)≤J)
    (n : ℕ) (m : ℝ)
    (hTest : ∀ w : (Fin N×Fin N)→ℝ,(∀ p,0≤w p ∧ w p≤1)→
        ∀ J' : ℝ,0≤J'→
          (∀ j,∑ p∈univ.filter (fun p=>j∈ballPairSupport p),w p*ballPairTerm A W p Z≤J')→
            ∑ p,w p*ballPairTerm A W p Z≤m+4*(n:ℝ)*J') :
    (∑ i∈S,∑ j∈S.erase i,if Z i∈A then W (Z i) (Z j) else 0)≤m+8*(n:ℝ)*J := by
  let w := fun p : Fin N×Fin N=>if p.1∈S ∧ p.2∈S then (1:ℝ) else 0
  let F := fun i j=>if i∈S ∧ j∈S.erase i ∧ Z i∈A then W (Z i) (Z j) else 0
  have hw (p : Fin N×Fin N) : 0≤w p ∧ w p≤1 := by
    unfold w; split <;> norm_num
  have hF (i j : Fin N) : 0≤F i j := by unfold F; split; exact hW _ _; exact le_rfl
  have hEq (p : Fin N×Fin N) : w p*ballPairTerm A W p Z=F p.1 p.2 := by
    by_cases hi : p.1∈S <;> by_cases hj : p.2∈S <;>
      by_cases hij : p.1=p.2 <;> by_cases hz : Z p.1∈A <;>
        simp [w,ballPairTerm,F,hi,hj,hij,hz,Finset.mem_erase,eq_comm]
  have hRow (i : Fin N) : ∑ j,F i j≤J := by
    calc
      _ ≤ ∑ j : Fin N,if j∈S.erase i then W (Z i) (Z j) else 0 := by
        apply sum_le_sum
        intro j _
        unfold F
        by_cases hh : i∈S ∧ j∈S.erase i ∧ Z i∈A
        · rw [if_pos hh,if_pos hh.2.1]
        · rw [if_neg hh]
          split_ifs
          · exact hW _ _
          · exact le_rfl
      _ = ∑ j∈S.erase i,W (Z i) (Z j) := by rw [←sum_filter]; congr 1; ext j; simp
      _ ≤ _ := hrow i
  have hCol (j : Fin N) : ∑ i,F i j≤J := by
    calc
      _ ≤ ∑ i : Fin N,if i∈S.erase j then W (Z j) (Z i) else 0 := by
        apply sum_le_sum
        intro i _
        by_cases hi : i∈S <;> by_cases hj : j∈S <;> by_cases hij : i=j <;> by_cases hz : Z i∈A <;>
          simp [F,hi,hj,hij,hz,mem_erase,eq_comm,hW,hWs]
      _ = ∑ i∈S.erase j,W (Z j) (Z i) := by rw [←sum_filter]; congr 1; ext i; simp
      _ ≤ _ := hrow j
  have hInc (j : Fin N) : ∑ p∈univ.filter (fun p=>j∈ballPairSupport p),w p*ballPairTerm A W p Z≤2*J := by
    simp_rw [hEq]
    exact ball_pair_incidence F hF hRow hCol j
  have htest := hTest w hw (2*J) (by positivity) hInc
  have he : (∑ p : Fin N×Fin N,w p*ballPairTerm A W p Z)=
      ∑ i∈S,∑ j∈S.erase i,if Z i∈A then W (Z i) (Z j) else 0 := by
    simp_rw [hEq]
    rw [Fintype.sum_prod_type]
    have h (i : Fin N) : (∑ j,F i j)=if i∈S then ∑ j∈S.erase i,if Z i∈A then W (Z i) (Z j) else 0 else 0 := by
      by_cases hi : i∈S
      · rw [if_pos hi]
        calc
          _ = ∑ j : Fin N, if j∈S.erase i then (if Z i∈A then W (Z i) (Z j) else 0) else 0 := by
            apply sum_congr rfl
            intro j _
            by_cases hj : j∈S.erase i <;> by_cases hz : Z i∈A <;> simp only [F,hi,hj,hz,true_and,false_and,and_true,and_false,if_true,if_false]
          _ = _ := by rw [←sum_filter]; congr 1; ext j; simp
      · simp [F,hi]
    simp_rw [h]
    rw [←sum_filter]
    congr 1
    ext i
    simp
  rw [he] at htest
  exact htest.trans_eq (by ring)

end ChaosF.Proofs
