module
public import ChaosF.Section5.Proofs.FutureMatrixExpect

@[expose] public section
namespace ChaosF.Proofs
open Finset

def futureQuadSupport {N : ℕ} (p : FutureQuad N) : Finset (Fin N) :=
  {p.1,p.2.1,p.2.2.1,p.2.2.2}

theorem future_quad_support_card {N : ℕ} (p : FutureQuad N) : (futureQuadSupport p).card≤4 := by
  unfold futureQuadSupport
  exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))

/-- Incidence of a nonnegative tuple array is bounded by the sum of
the four coordinate marginals (repeated labels are harmless). -/
theorem future_quad_incidence_le {N : ℕ} (F : FutureQuad N→ℝ) (hF : ∀ p,0≤F p) (x : Fin N) :
    (∑ p∈univ.filter (fun p=>x∈futureQuadSupport p),F p)≤
      (∑ j : Fin N,∑ k : Fin N,∑ l : Fin N,F (x,j,k,l))+
      (∑ i : Fin N,∑ k : Fin N,∑ l : Fin N,F (i,x,k,l))+
      (∑ i : Fin N,∑ j : Fin N,∑ l : Fin N,F (i,j,x,l))+
      (∑ i : Fin N,∑ j : Fin N,∑ k : Fin N,F (i,j,k,x)) := by
  classical
  rw [sum_filter]
  have h (p : FutureQuad N) :
      (if x∈futureQuadSupport p then F p else 0)≤
        (if x=p.1 then F p else 0)+(if x=p.2.1 then F p else 0)+
        (if x=p.2.2.1 then F p else 0)+(if x=p.2.2.2 then F p else 0) := by
    simp only [futureQuadSupport,Finset.mem_insert,Finset.mem_singleton]
    split_ifs <;> first | contradiction | tauto | linarith [hF p]
  refine (sum_le_sum fun p _=>h p).trans_eq ?_
  simp only [Fintype.sum_prod_type,sum_add_distrib]
  have h₁ : (∑ i : Fin N,∑ j : Fin N,∑ k : Fin N,∑ l : Fin N,if x=i then F (i,j,k,l) else 0)=
      ∑ j : Fin N,∑ k : Fin N,∑ l : Fin N,F (x,j,k,l) := by
    calc
      _ = ∑ i : Fin N,if x=i then (∑ j : Fin N,∑ k : Fin N,∑ l : Fin N,F (i,j,k,l)) else 0 := by
        apply sum_congr rfl; intro i hi; by_cases he : x=i <;> simp [he]
      _ = _ := by simp
  have h₂ : (∑ i : Fin N,∑ j : Fin N,∑ k : Fin N,∑ l : Fin N,if x=j then F (i,j,k,l) else 0)=
      ∑ i : Fin N,∑ k : Fin N,∑ l : Fin N,F (i,x,k,l) := by
    apply sum_congr rfl; intro i _
    calc
      _ = ∑ j : Fin N,if x=j then (∑ k : Fin N,∑ l : Fin N,F (i,j,k,l)) else 0 := by
        apply sum_congr rfl; intro j hj; by_cases he : x=j <;> simp [he]
      _ = _ := by simp
  have h₃ : (∑ i : Fin N,∑ j : Fin N,∑ k : Fin N,∑ l : Fin N,if x=k then F (i,j,k,l) else 0)=
      ∑ i : Fin N,∑ j : Fin N,∑ l : Fin N,F (i,j,x,l) := by
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    calc
      _ = ∑ k : Fin N,if x=k then (∑ l : Fin N,F (i,j,k,l)) else 0 := by
        apply sum_congr rfl; intro k hk; by_cases he : x=k <;> simp [he]
      _ = _ := by simp
  rw [h₁,h₂,h₃]
  simp

/-- Row/column sum controls all weighted-star incidences, even with
repeated labels. -/
theorem future_star_incidence {N : ℕ} (J B : Fin N→Fin N→ℝ) (L M : ℝ)
    (hL : 0≤L) (hM : 0≤M) (hJ : ∀ i j,0≤J i j) (hB : ∀ i j,0≤B i j)
    (hJs : ∀ i j,J i j=J j i) (hBs : ∀ i j,B i j=B j i)
    (hJr : ∀ i,∑ j,J i j≤L) (hBr : ∀ i,∑ j,B i j≤M)
    (x : Fin N) :
    (∑ p∈univ.filter (fun p=>x∈futureQuadSupport p),
      J p.1 p.2.1*B p.1 p.2.2.1*B p.1 p.2.2.2)≤4*L*M^2 := by
  let F := fun p : FutureQuad N=>J p.1 p.2.1*B p.1 p.2.2.1*B p.1 p.2.2.2
  let b := fun i=>∑ j,B i j
  let a := fun i=>∑ j,J i j
  have hb (i : Fin N) : 0≤b i := sum_nonneg fun j _=>hB i j
  have ha (i : Fin N) : 0≤a i := sum_nonneg fun j _=>hJ i j
  have h₁ : (∑ j : Fin N,∑ k : Fin N,∑ l : Fin N,F (x,j,k,l))≤L*M^2 := by
    calc
      _ = a x*b x^2 := by unfold F a b; simp_rw [mul_assoc,← mul_sum,← sum_mul]; ring
      _ ≤ _ := mul_le_mul (hJr x) (pow_le_pow_left₀ (hb x) (hBr x) _) (sq_nonneg _) hL
  have h₂ : (∑ i : Fin N,∑ k : Fin N,∑ l : Fin N,F (i,x,k,l))≤L*M^2 := by
    calc
      _ = ∑ i : Fin N,J x i*(b i)^2 := by
        apply sum_congr rfl; intro i _
        unfold F b
        simp_rw [mul_assoc,← mul_sum,← sum_mul]
        rw [hJs i x]; ring
      _ ≤ ∑ i : Fin N,J x i*M^2 := sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hb i) (hBr i) 2) (hJ x i)
      _ = a x*M^2 := by unfold a; rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hJr x) (sq_nonneg _)
  have h₃ : (∑ i : Fin N,∑ j : Fin N,∑ l : Fin N,F (i,j,x,l))≤L*M^2 := by
    calc
      _ = ∑ i : Fin N,a i*B x i*b i := by
        apply sum_congr rfl; intro i _
        unfold F a b
        simp_rw [← mul_sum,← sum_mul]
        rw [hBs i x]
      _ ≤ ∑ i : Fin N,L*B x i*M := sum_le_sum fun i _=>mul_le_mul (mul_le_mul_of_nonneg_right (hJr i) (hB x i)) (hBr i) (hb i) (by positivity [hB x i])
      _ = L*b x*M := by unfold b; rw [← sum_mul,← mul_sum]
      _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hBr x) hL) hM).trans_eq (by ring)
  have h₄ : (∑ i : Fin N,∑ j : Fin N,∑ k : Fin N,F (i,j,k,x))≤L*M^2 := by
    have he : (∑ i : Fin N,∑ j : Fin N,∑ k : Fin N,F (i,j,k,x))=
        ∑ i : Fin N,∑ j : Fin N,∑ l : Fin N,F (i,j,x,l) := by
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _
      apply sum_congr rfl; intro k _
      unfold F; ring
    rw [he]; exact h₃
  exact (future_quad_incidence_le F (fun p=>mul_nonneg (mul_nonneg (hJ _ _) (hB _ _)) (hB _ _)) x).trans (by linarith)

end ChaosF.Proofs
