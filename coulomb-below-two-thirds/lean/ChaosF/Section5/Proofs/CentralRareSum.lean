module
public import ChaosF.Section5.Proofs.CentralRareAlgebra

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

/-- Summation of the pointwise decomposition: diagonal, two
three-label tests, and the two distinct four-label tests. -/
theorem central_rare_sum {N : ℕ} (X D Z : Fin N→Fin N→ℝ)
    (hX : ∀ i j,0≤X i j) (hXii : ∀ i,X i i=0)
    (hD : ∀ i k,0≤D i k) (hDii : ∀ i,D i i=0)
    (hZ : ∀ i k,0≤Z i k ∧ Z i k≤1) (hZii : ∀ i,Z i i=0)
    (κ L : ℝ) (hκ : 0≤κ ∧ κ≤1) (hL : ∀ i,∑ l,Z i l≤L)
    (near : Fin N→Fin N→Prop)
    (hnear : ∀ i j,¬near i j → Z j i=0 ∧ Z i j=0 ∧ ∀ k,D i k*Z j k=0) :
    (∑ i,∑ j,X i j*((∑ k,D i k)*(κ+∑ l,Z j l)+(∑ k,D i k*((∑ l,Z i l)-Z i k))))≤
      (1+2*L)*(∑ i,∑ j,X i j*D i j)+
      κ*(∑ i,∑ j,X i j*∑ k∈univ.erase j,D i k)+
      3*(∑ i,∑ j,(if near i j then X i j else 0)*∑ k∈univ.erase j,D i k)+
      (∑ p,centralQuadActual X D Z true p)+(∑ p,centralQuadActual X D Z false p) := by
  have hpair (i j : Fin N) :
      X i j*((∑ k,D i k)*(κ+∑ l,Z j l)+(∑ k,D i k*((∑ l,Z i l)-Z i k)))≤
      (1+2*L)*(X i j*D i j)+κ*(X i j*∑ k∈univ.erase j,D i k)+
      3*((if near i j then X i j else 0)*∑ k∈univ.erase j,D i k)+
      (∑ k,∑ l,centralQuadActual X D Z true (i,j,k,l))+
      (∑ k,∑ l,centralQuadActual X D Z false (i,j,k,l)) := by
    by_cases hij : i=j
    · subst j
      simp [hXii,centralQuadActual,centralDistinct]
    · have h := mul_le_mul_of_nonneg_left (central_rare_pair_algebra D Z hD hDii hZ hZii i j hij κ L hκ (hL i) (hL j)
        (near i j) (hnear i j)) (hX i j)
      refine h.trans_eq ?_
      have he₁ : X i j*((κ+if near i j then 3 else 0)*(∑ k∈univ.erase j,D i k))=
          κ*(X i j*∑ k∈univ.erase j,D i k)+3*((if near i j then X i j else 0)*∑ k∈univ.erase j,D i k) := by
        by_cases hn : near i j <;> simp only [hn,ite_true,ite_false] <;> ring
      have he₂ : X i j*(∑ k,∑ l,if centralDistinct (i,j,k,l) then D i k*(Z j l+Z i l) else 0)=
          (∑ k,∑ l,centralQuadActual X D Z true (i,j,k,l))+(∑ k,∑ l,centralQuadActual X D Z false (i,j,k,l)) := by
        rw [←sum_add_distrib,Finset.mul_sum]
        apply sum_congr rfl
        intro k _
        rw [←sum_add_distrib,Finset.mul_sum]
        apply sum_congr rfl
        intro l _
        unfold centralQuadActual
        by_cases hd : centralDistinct (i,j,k,l) <;> simp [hd] <;> ring
      rw [mul_add,mul_add,he₁,he₂]
      ring
  have hh := sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun j _=>hpair i j))
  refine hh.trans_eq ?_
  simp only [sum_add_distrib,Fintype.sum_prod_type]
  simp_rw [←mul_sum]

/-- The visit matrix restricted to ordered distinct retained labels. -/
noncomputable def centralVisitMask {N : ℕ} (W : Fin N→Fin N→ℝ) (S : Finset (Fin N)) (i j : Fin N) : ℝ :=
  if i∈S ∧ j∈S.erase i then W i j else 0

theorem central_visit_mask_sum {N : ℕ} (W F : Fin N→Fin N→ℝ) (S : Finset (Fin N)) :
    (∑ i,∑ j,centralVisitMask W S i j*F i j)=∑ i∈S,∑ j∈S.erase i,W i j*F i j := by
  have he (i : Fin N) : (∑ j,centralVisitMask W S i j*F i j)=if i∈S then ∑ j∈S.erase i,W i j*F i j else 0 := by
    by_cases hi : i∈S
    · rw [if_pos hi]
      calc
        _ = ∑ j,if j∈S.erase i then W i j*F i j else 0 := by
          apply sum_congr rfl
          intro j _
          by_cases hj : j∈S.erase i <;> simp [centralVisitMask,hi,hj]
        _ = _ := by rw [←sum_filter]; congr 1; ext j; simp
    · simp [centralVisitMask,hi]
  simp_rw [he]
  rw [←sum_filter]
  congr 1
  ext i
  simp

/-- Row and symmetry facts for the adaptive visit matrix. -/
theorem central_visit_mask_facts {N : ℕ} (W : Fin N→Fin N→ℝ)
    (hW : ∀ i j,0≤W i j) (hWs : ∀ i j,W i j=W j i) (S : Finset (Fin N))
    {J : ℝ} (hJ : 0≤J) (hrow : ∀ i,∑ j∈S.erase i,W i j≤J) :
    (∀ i j,0≤centralVisitMask W S i j ∧ centralVisitMask W S i j≤W i j) ∧
    (∀ i,centralVisitMask W S i i=0) ∧ (∀ i j,centralVisitMask W S i j=centralVisitMask W S j i) ∧
    ∀ i,∑ j,centralVisitMask W S i j≤J := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    unfold centralVisitMask
    split
    · exact ⟨hW _ _,le_rfl⟩
    · exact ⟨le_rfl,hW _ _⟩
  · intro i; simp [centralVisitMask]
  · intro i j
    unfold centralVisitMask
    by_cases hi : i∈S <;> by_cases hj : j∈S <;> by_cases hij : i=j <;> simp [hi,hj,hij,mem_erase,eq_comm,hWs]
  · intro i
    by_cases hi : i∈S
    · have he : (∑ j,centralVisitMask W S i j)=∑ j∈S.erase i,W i j := by
        unfold centralVisitMask
        simp only [hi,true_and]
        rw [←sum_filter]
        congr 1
        ext j; simp
      rw [he]
      exact hrow i
    · simp [centralVisitMask,hi,hJ]

end ChaosF.Proofs
