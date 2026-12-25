module
public import ChaosF.Section5.Proofs.BallVisitTripleTest

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical Finset

/-- A three-label star has three incidence prices. Every price is
bounded by one visit row and one coefficient row/column. -/
theorem ball_triple_incidence {N : ℕ} (X Y : Fin N→Fin N→ℝ)
    (hX : ∀ i j,0≤X i j) (hY : ∀ i j,0≤Y i j)
    {J L : ℝ} (hJ : 0≤J) (hL : 0≤L)
    (hXrow : ∀ i,∑ j,X i j≤J) (hXcol : ∀ j,∑ i,X i j≤J)
    (hYrow : ∀ i,∑ k,Y i k≤L) (hYcol : ∀ k,∑ i,Y i k≤L)
    (F : BallTriple N→ℝ) (hF : ∀ p,0≤F p ∧ F p≤X p.1 p.2.1*Y p.1 p.2.2) (k : Fin N) :
    ∑ p∈univ.filter (fun p=>k∈ballTripleSupport p),F p≤3*J*L := by
  have h₁ : (∑ p : BallTriple N,if p.1=k then X p.1 p.2.1*Y p.1 p.2.2 else 0)≤J*L := by
    rw [Fintype.sum_prod_type]
    have he (i : Fin N) : (∑ jk : Fin N×Fin N,if i=k then X i jk.1*Y i jk.2 else 0)=
      if i=k then (∑ j,X i j)*(∑ j,Y i j) else 0 := by
      by_cases h : i=k
      · simp only [h,if_true,Fintype.sum_prod_type]
        simp_rw [←Finset.mul_sum]
        rw [←Finset.sum_mul]
      · simp [h]
    simp_rw [he]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
    exact mul_le_mul (hXrow k) (hYrow k) (Finset.sum_nonneg fun j _=>hY k j) hJ
  have h₂ : (∑ p : BallTriple N,if p.2.1=k then X p.1 p.2.1*Y p.1 p.2.2 else 0)≤J*L := by
    rw [Fintype.sum_prod_type]
    have he (i : Fin N) : (∑ jk : Fin N×Fin N,if jk.1=k then X i jk.1*Y i jk.2 else 0)=
      X i k*(∑ j,Y i j) := by
      rw [Fintype.sum_prod_type]
      have hi (j : Fin N) : (∑ l : Fin N,if j=k then X i j*Y i l else 0)=
        if j=k then X i j*(∑ l,Y i l) else 0 := by
        by_cases h : j=k <;> simp [h,Finset.mul_sum]
      simp_rw [hi]
      simp
    simp_rw [he]
    calc
      _ ≤ ∑ i,X i k*L := Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (hYrow i) (hX i k)
      _ = (∑ i,X i k)*L := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hXcol k) hL
  have h₃ : (∑ p : BallTriple N,if p.2.2=k then X p.1 p.2.1*Y p.1 p.2.2 else 0)≤J*L := by
    rw [Fintype.sum_prod_type]
    have he (i : Fin N) : (∑ jk : Fin N×Fin N,if jk.2=k then X i jk.1*Y i jk.2 else 0)=
      (∑ j,X i j)*Y i k := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_mul]
    simp_rw [he]
    calc
      _ ≤ ∑ i,J*Y i k := Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_right (hXrow i) (hY i k)
      _ = J*(∑ i,Y i k) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hYcol k) hJ
  rw [Finset.sum_filter]
  calc
    _ ≤ ∑ p : BallTriple N,
        ((if p.1=k then X p.1 p.2.1*Y p.1 p.2.2 else 0)+
          (if p.2.1=k then X p.1 p.2.1*Y p.1 p.2.2 else 0)+
          (if p.2.2=k then X p.1 p.2.1*Y p.1 p.2.2 else 0)) := by
      apply Finset.sum_le_sum
      intro p _
      let v := X p.1 p.2.1*Y p.1 p.2.2
      have hp : 0≤v := mul_nonneg (hX _ _) (hY _ _)
      have hh : F p≤v := (hF p).2
      change (if k∈ballTripleSupport p then F p else 0)≤
        ((if p.1=k then v else 0)+(if p.2.1=k then v else 0)+(if p.2.2=k then v else 0))
      have he : k∈ballTripleSupport p ↔ p.1=k ∨ p.2.1=k ∨ p.2.2=k := by simp [ballTripleSupport,eq_comm (a:=k)]
      simp only [he]
      by_cases h₁ : p.1=k <;> by_cases h₂ : p.2.1=k <;> by_cases h₃ : p.2.2=k <;>
        simp only [h₁,h₂,h₃,true_or,false_or,or_true,or_false,if_true,if_false,add_zero,zero_add] <;> linarith only [hh,hp]
    _ ≤ _ := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib]; linarith only [h₁,h₂,h₃]

/-- Adaptively substitute the actual edge weight under a nonnegative
deterministic tuple envelope. No independence of the selected graph
is assumed. -/
theorem ball_triple_adaptive {N : ℕ} (V F : BallTriple N→ℝ)
    (hv : ∀ p,0≤F p ∧ F p≤V p)
    {m J : ℝ} (n : ℕ) (hJ : 0≤J)
    (hInc : ∀ j,∑ p∈univ.filter (fun p=>j∈ballTripleSupport p),F p≤J)
    (hTest : ∀ w : BallTriple N→ℝ,(∀ p,0≤w p ∧ w p≤1)→∀ J' : ℝ,0≤J'→
      (∀ j,∑ p∈univ.filter (fun p=>j∈ballTripleSupport p),w p*V p≤J')→
        ∑ p,w p*V p≤m+6*(n:ℝ)*J') : ∑ p,F p≤m+6*(n:ℝ)*J := by
  let w := fun p=>if 0<V p then F p/V p else 0
  have hw (p : BallTriple N) : 0≤w p ∧ w p≤1 := by
    unfold w
    split
    · exact ⟨div_nonneg (hv p).1 (by linarith), (div_le_one (by assumption)).mpr (hv p).2⟩
    · norm_num
  have he (p : BallTriple N) : w p*V p=F p := by
    unfold w
    split
    · exact div_mul_cancel₀ _ (by linarith)
    · have hh := hv p
      linarith
  have h := hTest w hw J hJ (fun j=>by simp_rw [he]; exact hInc j)
  simpa only [he] using h

end ChaosF.Proofs
