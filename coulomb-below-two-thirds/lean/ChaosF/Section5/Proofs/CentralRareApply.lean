module
public import ChaosF.Section5.Proofs.CentralEdgeMask
public import ChaosF.Section5.Proofs.CentralRareSum
public import ChaosF.Section5.Proofs.CentralTripleBudget

@[expose] public section
namespace ChaosF.Proofs
open Set Classical Finset ChaosF.S5

set_option maxHeartbeats 750000 in
/-- Deterministic application of the four coincidence budgets and the
bounded diagonal estimate. All receiving masks are adaptive, with
unrestricted source labels. -/
theorem central_rare_apply {N : ℕ} (w : Config N) (a : Fin N→Fin N→Phase)
    (W Wn B C : Phase→Phase→ℝ) (H ell tc κ U : ℝ) (S : Finset (Fin N))
    {J L δ : ℝ} (hJ : 0≤J) (hL : 0≤L) (hU : 0≤U) (hH : 0≤H) (hκ : 0≤κ ∧ κ≤1)
    (hW : ∀ x y,0≤W x y) (hWs : ∀ x y,W x y=W y x)
    (hWn : ∀ x y,Wn x y=if ‖x.1-y.1‖≤2*H then W x y else 0)
    (hWrow : ∀ i,∑ j∈S.erase i,W (w i) (w j)≤J)
    (hrow : ∀ i∈S,((edges a tc i).card:ℝ)≤L)
    (hcol : ∀ k,((S.filter (fun i=>k∈edges a tc i)).card:ℝ)≤L)
    (hpos : ∀ i∈S,∀ k∈edges a tc i,‖(w i).1-(w k).1‖≤H)
    (hB : ∀ i k,ballVisitEdge a ell tc i k≤B (w i) (w k))
    (hC : ∀ i k,centralEdgeZ a ell tc i k≤C (w i) (w k))
    (hBn : ∀ x y,0≤B x y) (hCn : ∀ x y,0≤C x y)
    (hdiag : U*(∑ i∈S,∑ j∈S.erase i,W (w i) (w j)*ballVisitEdge a ell tc i j)≤δ)
    (m₁ m₂ m₃ : ℝ) (n : ℕ)
    (ht₁ : FutureTupleBudget ballTripleSupport (fun p=>ballTripleTerm (Set.univ : Set Phase) W B p w) m₁ n 3)
    (ht₂ : FutureTupleBudget ballTripleSupport (fun p=>ballTripleTerm (Set.univ : Set Phase) Wn B p w) m₂ n 3)
    (ht₃ : FutureTupleBudget futureQuadSupport (fun p=>centralQuadTerm W B C true p w) m₃ n 4)
    (ht₄ : FutureTupleBudget futureQuadSupport (fun p=>centralQuadTerm W B C false p w) m₃ n 4) :
    (∑ i∈S,∑ j∈S.erase i,U*W (w i) (w j)*
      (rowD a ell tc i*(κ+rowZ a ell tc j)+rowB a ell tc i))≤
      (1+2*L)*δ+U*(κ*(2*Real.exp 1*m₁+18*(n:ℝ)*J*L)+
        3*(2*Real.exp 1*m₂+18*(n:ℝ)*J*L)+2*(2*Real.exp 1*m₃+128*(n:ℝ)*J*L^2)) := by
  let X := centralVisitMask (fun i j=>W (w i) (w j)) S
  let D := centralDMask a ell tc S
  let Z := centralZMask a ell tc S
  let Bm := centralEdgeDegreeMask a tc S
  let R := fun i k=>Bm i k+Bm k i
  obtain ⟨hDb,hZb,hB1,hDii,hZii,hBr,hBc,hR,hRs,hRr⟩ := central_edge_mask_rows a ell tc S hL hrow hcol
  obtain ⟨hX,hXii,hXs,hXr⟩ := central_visit_mask_facts (fun i j=>W (w i) (w j)) (fun _ _=>hW _ _) (fun _ _=>hWs _ _) S hJ hWrow
  have hD (i k : Fin N) : 0≤D i k ∧ D i k≤B (w i) (w k) := by
    refine ⟨(hDb i k).1,?_⟩
    unfold D centralDMask
    split
    · exact hB _ _
    · exact hBn _ _
  have hZ (i k : Fin N) : 0≤Z i k ∧ Z i k≤C (w i) (w k) := by
    refine ⟨(hZb i k).1,?_⟩
    unfold Z centralZMask
    split
    · exact hC _ _
    · exact hCn _ _
  have hZ1 (i k : Fin N) : 0≤Z i k ∧ Z i k≤1 := ⟨(hZb i k).1,(hZb i k).2.trans (hB1 i k)⟩
  have hDr (i : Fin N) : ∑ k,D i k≤L := (sum_le_sum fun k _=>(hDb i k).2).trans (hBr i)
  have hZr (i : Fin N) : ∑ k,Z i k≤L := (sum_le_sum fun k _=>(hZb i k).2).trans (hBr i)
  have hDc (k : Fin N) : ∑ i∈S,D i k≤L := (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=>(hDb i k).1)).trans
    ((sum_le_sum fun i _=>(hDb i k).2).trans (hBc k))
  let near := fun i j : Fin N=>‖(w i).1-(w j).1‖≤2*H
  have hnear := central_edge_mask_near w a ell tc H hH S hpos
  have hsum := central_rare_sum X D Z (fun i j=>(hX i j).1) hXii (fun i k=>(hD i k).1) hDii hZ1 hZii κ L hκ hZr near hnear
  have hfull (i : Fin N) (hi : i∈S) := central_edge_mask_eq a ell tc S i hi
  have hleft :
    (∑ i,∑ j,X i j*((∑ k,D i k)*(κ+∑ l,Z j l)+(∑ k,D i k*((∑ l,Z i l)-Z i k))))=
      ∑ i∈S,∑ j∈S.erase i,W (w i) (w j)*(rowD a ell tc i*(κ+rowZ a ell tc j)+rowB a ell tc i) := by
    rw [central_visit_mask_sum]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [(hfull i hi).1,(hfull j (mem_erase.mp hj).2).2.1,(hfull i hi).2.2]
  have hdg : U*(∑ i,∑ j,X i j*D i j)≤δ := by
    rw [central_visit_mask_sum]
    have he : (∑ i∈S,∑ j∈S.erase i,W (w i) (w j)*D i j)=
        ∑ i∈S,∑ j∈S.erase i,W (w i) (w j)*ballVisitEdge a ell tc i j := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j _
      simp [D,centralDMask,hi]
    rw [he]
    exact hdiag
  have ht₁' := central_triple_apply w W B hW hWs D hD hDii S hJ hL hWrow (fun i _=>hDr i) hDc m₁ n ht₁
  have hWn0 (x y : Phase) : 0≤Wn x y := by rw [hWn]; split; exact hW _ _; exact le_rfl
  have hWns (x y : Phase) : Wn x y=Wn y x := by rw [hWn,hWn,norm_sub_rev x.1 y.1,hWs x y]
  have hWnr (i : Fin N) : ∑ j∈S.erase i,Wn (w i) (w j)≤J := by
    refine (sum_le_sum fun j _=>?_).trans (hWrow i)
    rw [hWn]
    split; exact le_rfl; exact hW _ _
  have ht₂' := central_triple_apply w Wn B hWn0 hWns D hD hDii S hJ hL hWnr (fun i _=>hDr i) hDc m₂ n ht₂
  have ht₃' := central_quad_apply w W B C X D Z R hX hD hZ hR hXs hRs hJ (show 0≤2*L by positivity) hXr hRr true m₃ n ht₃
  have ht₄' := central_quad_apply w W B C X D Z R hX hD hZ hR hXs hRs hJ (show 0≤2*L by positivity) hXr hRr false m₃ n ht₄
  have ht₁'' : (∑ i,∑ j,X i j*∑ k∈univ.erase j,D i k)≤2*Real.exp 1*m₁+18*(n:ℝ)*J*L := by
    rw [central_visit_mask_sum]
    exact ht₁'
  have ht₂'' : (∑ i,∑ j,(if near i j then X i j else 0)*∑ k∈univ.erase j,D i k)≤2*Real.exp 1*m₂+18*(n:ℝ)*J*L := by
    have he (i j : Fin N) : (if near i j then X i j else 0)=centralVisitMask (fun i j=>Wn (w i) (w j)) S i j := by
      dsimp only [X,centralVisitMask]
      rw [hWn]
      by_cases hn : near i j <;> by_cases hs : i∈S ∧ j∈S.erase i <;> simp [hn,hs,near] at *
    simp_rw [he]
    rw [central_visit_mask_sum]
    exact ht₂'
  have htot := mul_le_mul_of_nonneg_left hsum hU
  rw [hleft] at htot
  have hscaled :
      (∑ i∈S,∑ j∈S.erase i,U*W (w i) (w j)*(rowD a ell tc i*(κ+rowZ a ell tc j)+rowB a ell tc i))=
        U*(∑ i∈S,∑ j∈S.erase i,W (w i) (w j)*(rowD a ell tc i*(κ+rowZ a ell tc j)+rowB a ell tc i)) := by
    simp_rw [mul_assoc,←mul_sum]
  rw [hscaled]
  refine htot.trans ?_
  have h₁ := mul_le_mul_of_nonneg_left hdg (show 0≤1+2*L by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht₁'' hκ.1) hU
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht₂'' (by norm_num : (0:ℝ)≤3)) hU
  have h₄ := mul_le_mul_of_nonneg_left ht₃' hU
  have h₅ := mul_le_mul_of_nonneg_left ht₄' hU
  nlinarith only [h₁,h₂,h₃,h₄,h₅]

end ChaosF.Proofs
