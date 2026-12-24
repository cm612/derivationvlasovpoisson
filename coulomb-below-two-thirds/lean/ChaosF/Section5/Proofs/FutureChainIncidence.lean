module
public import ChaosF.Section5.Proofs.FutureMatrixIncidence

@[expose] public section
namespace ChaosF.Proofs
open Finset

/-- Row/column control of the weighted chain expansion. -/
theorem future_chain_incidence {N : ℕ} (J B : Fin N→Fin N→ℝ) (L M : ℝ)
    (hL : 0≤L) (hM : 0≤M) (hJ : ∀ i j,0≤J i j) (hB : ∀ i j,0≤B i j)
    (hJs : ∀ i j,J i j=J j i) (hBs : ∀ i j,B i j=B j i)
    (hJr : ∀ i,∑ j,J i j≤L) (hBr : ∀ i,∑ j,B i j≤M)
    (x : Fin N) :
    (∑ p∈univ.filter (fun p=>x∈futureQuadSupport p),
      J p.1 p.2.1*B p.1 p.2.2.1*B p.2.2.1 p.2.2.2)≤4*L*M^2 := by
  let F := fun p : FutureQuad N=>J p.1 p.2.1*B p.1 p.2.2.1*B p.2.2.1 p.2.2.2
  let b := fun i=>∑ j,B i j
  let a := fun i=>∑ j,J i j
  let c := fun i=>∑ k,B i k*b k
  have hb (i : Fin N) : 0≤b i := sum_nonneg fun j _=>hB i j
  have ha (i : Fin N) : 0≤a i := sum_nonneg fun j _=>hJ i j
  have hc (i : Fin N) : 0≤c i ∧ c i≤M^2 := by
    unfold c
    refine ⟨sum_nonneg fun k _=>mul_nonneg (hB i k) (hb k),?_⟩
    calc
      _ ≤ ∑ k,B i k*M := sum_le_sum fun k _=>mul_le_mul_of_nonneg_left (hBr k) (hB i k)
      _ = b i*M := by unfold b; rw [sum_mul]
      _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right (hBr i) hM
  have h₁ : (∑ j : Fin N,∑ k : Fin N,∑ l : Fin N,F (x,j,k,l))≤L*M^2 := by
    calc
      _ = a x*c x := by unfold F a c b; simp_rw [mul_assoc,← mul_sum,← sum_mul]
      _ ≤ _ := mul_le_mul (hJr x) (hc x).2 (hc x).1 hL
  have h₂ : (∑ i : Fin N,∑ k : Fin N,∑ l : Fin N,F (i,x,k,l))≤L*M^2 := by
    calc
      _ = ∑ i,J x i*c i := by
        apply sum_congr rfl; intro i _
        unfold F c b
        simp_rw [mul_assoc,← mul_sum]
        rw [hJs i x]
      _ ≤ ∑ i,J x i*M^2 := sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (hc i).2 (hJ x i)
      _ = a x*M^2 := by unfold a; rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hJr x) (sq_nonneg _)
  have h₃ : (∑ i : Fin N,∑ j : Fin N,∑ l : Fin N,F (i,j,x,l))≤L*M^2 := by
    calc
      _ = ∑ i,a i*B x i*b x := by
        apply sum_congr rfl; intro i _
        unfold F a b
        simp_rw [← mul_sum,← sum_mul]
        rw [hBs i x]
      _ ≤ ∑ i,L*B x i*M := sum_le_sum fun i _=>mul_le_mul (mul_le_mul_of_nonneg_right (hJr i) (hB x i)) (hBr x) (hb x) (by positivity [hB x i])
      _ = L*b x*M := by unfold b; rw [← sum_mul,← mul_sum]
      _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hBr x) hL) hM).trans_eq (by ring)
  have h₄ : (∑ i : Fin N,∑ j : Fin N,∑ k : Fin N,F (i,j,k,x))≤L*M^2 := by
    calc
      _ = ∑ i,∑ k,a i*B i k*B k x := by
        apply sum_congr rfl; intro i _
        unfold F a
        rw [sum_comm]
        apply sum_congr rfl; intro k _
        simp_rw [← sum_mul]
      _ = ∑ k,∑ i,a i*B i k*B k x := sum_comm
      _ ≤ ∑ k,∑ i,L*B k i*B x k := sum_le_sum fun k _=>sum_le_sum fun i _=>by
        rw [hBs i k,hBs k x]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hJr i) (hB k i)) (hB x k)
      _ = ∑ k,L*b k*B x k := by
        apply sum_congr rfl; intro k _
        unfold b; rw [← sum_mul,← mul_sum]
      _ ≤ ∑ k,L*M*B x k := sum_le_sum fun k _=>mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hBr k) hL) (hB x k)
      _ = L*M*b x := by unfold b; rw [← mul_sum]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hBr x) (mul_nonneg hL hM)).trans_eq (by ring)
  exact (future_quad_incidence_le F (fun p=>mul_nonneg (mul_nonneg (hJ _ _) (hB _ _)) (hB _ _)) x).trans (by linarith)
end ChaosF.Proofs
