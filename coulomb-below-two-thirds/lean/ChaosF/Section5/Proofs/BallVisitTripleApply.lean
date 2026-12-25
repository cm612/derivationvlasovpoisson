module
public import ChaosF.Section5.Proofs.BallVisitTripleIncidence

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical Finset

set_option maxHeartbeats 650000 in
/-- Apply the triple test with an actual coefficient array, dominated
pointwise by the product-test envelope. Only the two visit labels are
required to be retained, and the third label is never silently removed. -/
theorem ball_visit_triple_apply {α : Type} {N : ℕ} (Z : Fin N→α) (A : Set α)
    (W B : α→α→ℝ) (hW : ∀ x y,0≤W x y) (hWs : ∀ x y,W x y=W y x)
    (Y : Fin N→Fin N→ℝ) (hY : ∀ i k,0≤Y i k ∧ Y i k≤B (Z i) (Z k))
    (hYii : ∀ i,Y i i=0) (S : Finset (Fin N)) {J L : ℝ} (hJ : 0≤J) (hL : 0≤L)
    (hWrow : ∀ i,∑ j∈S.erase i,W (Z i) (Z j)≤J)
    (hYrow : ∀ i∈S,∑ k,Y i k≤L) (hYcol : ∀ k,∑ i∈S,Y i k≤L)
    (n : ℕ) (m : ℝ)
    (hTest : ∀ w : BallTriple N→ℝ,(∀ p,0≤w p ∧ w p≤1)→∀ J' : ℝ,0≤J'→
      (∀ j,∑ p∈univ.filter (fun p=>j∈ballTripleSupport p),w p*ballTripleTerm A W B p Z≤J')→
      ∑ p,w p*ballTripleTerm A W B p Z≤m+6*(n:ℝ)*J') :
    (∑ i∈S,∑ j∈S.erase i,if Z i∈A ∨ Z j∈A then W (Z i) (Z j)*∑ k∈univ.erase j,Y i k else 0)≤
      m+18*(n:ℝ)*J*L := by
  let X := fun i j=>if i∈S ∧ j∈S.erase i then W (Z i) (Z j) else 0
  let Y' := fun i k=>if i∈S then Y i k else 0
  let F := fun p : BallTriple N=> if p.1≠p.2.1 ∧ p.1≠p.2.2 ∧ p.2.1≠p.2.2 ∧
      (Z p.1∈A ∨ Z p.2.1∈A) then X p.1 p.2.1*Y' p.1 p.2.2 else 0
  have hX (i j : Fin N) : 0≤X i j := by unfold X; split; exact hW _ _; exact le_rfl
  have hY' (i k : Fin N) : 0≤Y' i k := by unfold Y'; split; exact (hY _ _).1; exact le_rfl
  have hXle (i j : Fin N) : X i j≤W (Z i) (Z j) := by unfold X; split; exact le_rfl; exact hW _ _
  have hYle (i k : Fin N) : Y' i k≤B (Z i) (Z k) := by unfold Y'; split; exact (hY _ _).2; exact (hY _ _).1.trans (hY _ _).2
  have hXsym (i j : Fin N) : X i j=X j i := by
    unfold X
    by_cases hi : i∈S <;> by_cases hj : j∈S <;> by_cases hij : i=j <;>
      simp [hi,hj,hij,mem_erase,eq_comm,hWs]
  have hXrow (i : Fin N) : ∑ j,X i j≤J := by
    by_cases hi : i∈S
    · have he : (∑ j,X i j)=∑ j∈S.erase i,W (Z i) (Z j) := by
        unfold X
        simp only [hi,true_and]
        rw [←sum_filter]
        congr 1
        ext j; simp
      rw [he]
      exact hWrow i
    · simp [X,hi,hJ]
  have hXcol (j : Fin N) : ∑ i,X i j≤J := by simp_rw [hXsym _ j]; exact hXrow j
  have hYrow' (i : Fin N) : ∑ k,Y' i k≤L := by
    by_cases hi : i∈S
    · simpa [Y',hi] using hYrow i hi
    · simp [Y',hi,hL]
  have hYcol' (k : Fin N) : ∑ i,Y' i k≤L := by
    have he : (∑ i,Y' i k)=∑ i∈S,Y i k := by
      unfold Y'
      rw [←sum_filter]
      congr 1
      ext i; simp
    rw [he]
    exact hYcol k
  have hF (p : BallTriple N) : 0≤F p ∧ F p≤X p.1 p.2.1*Y' p.1 p.2.2 := by
    unfold F
    split
    · exact ⟨mul_nonneg (hX _ _) (hY' _ _),le_rfl⟩
    · exact ⟨le_rfl,mul_nonneg (hX _ _) (hY' _ _)⟩
  have hv (p : BallTriple N) : 0≤F p ∧ F p≤ballTripleTerm A W B p Z := by
    refine ⟨(hF p).1,?_⟩
    unfold F ballTripleTerm
    split
    · exact mul_le_mul (hXle _ _) (hYle _ _) (hY' _ _) (hW _ _)
    · exact le_rfl
  have hInc (j : Fin N) : ∑ p∈univ.filter (fun p=>j∈ballTripleSupport p), F p≤3*J*L :=
    ball_triple_incidence X Y' hX hY' hJ hL hXrow hXcol hYrow' hYcol' F hF j
  have htest := ball_triple_adaptive (fun p=>ballTripleTerm A W B p Z) F hv n (show 0≤3*J*L by positivity) hInc hTest
  have hsum : (∑ p : BallTriple N,F p)=
      ∑ i∈S,∑ j∈S.erase i,if Z i∈A ∨ Z j∈A then W (Z i) (Z j)*∑ k∈univ.erase j,Y i k else 0 := by
    rw [Fintype.sum_prod_type]
    have he (i : Fin N) (j : Fin N) :
        (∑ k,F (i,j,k))=if i∈S ∧ j∈S.erase i then
          (if Z i∈A ∨ Z j∈A then W (Z i) (Z j)*∑ k∈univ.erase j,Y i k else 0) else 0 := by
      by_cases hij : i∈S ∧ j∈S.erase i
      · have hi := hij.1
        have hj := (Finset.mem_erase.mp hij.2).2
        have hne := (Finset.mem_erase.mp hij.2).1.symm
        rw [if_pos hij]
        by_cases hA : Z i∈A ∨ Z j∈A
        · rw [if_pos hA]
          have h₀ : (∑ k∈univ.erase j,Y i k)=∑ k : Fin N,if k≠j then Y i k else 0 := by
            rw [←Finset.sum_filter]; congr 1; ext k; simp
          rw [h₀,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          by_cases hk : k=j
          · subst k
            simp [F]
          · by_cases hki : k=i
            · subst k
              simp [F,hYii]
            · have hk' : j≠k := Ne.symm hk
              have hki' : i≠k := Ne.symm hki
              simp only [F, hne,hki',hk',hA,true_and,ite_true, X, hij, Y', hi, hk,ite_false,ne_eq,not_false_eq_true,true_and,and_true]
        · simp [F,hA]
      · have hx : X i j=0 := if_neg hij
        rw [if_neg hij]
        simp [F,hx]
    have he' (i : Fin N) :
        (∑ jk : Fin N×Fin N,F (i,jk.1,jk.2)) =
          if i∈S then ∑ j∈S.erase i,if Z i∈A ∨ Z j∈A then W (Z i) (Z j)*∑ k∈univ.erase j,Y i k else 0 else 0 := by
      rw [Fintype.sum_prod_type]
      simp_rw [he]
      by_cases hi : i∈S
      · simp only [hi,true_and,if_true]; rw [←sum_filter]; congr 1; ext j; simp
      · simp [hi]
    simp_rw [he']
    rw [←sum_filter]
    congr 1
    ext i
    simp
  rw [hsum] at htest
  exact htest.trans_eq (by ring)

end ChaosF.Proofs
