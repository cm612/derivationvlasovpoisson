module
public import ChaosF.Section5.Proofs.FutureMatrixIncidence

@[expose] public section
namespace ChaosF.Proofs
open Finset

/-- Incidences of the length-three path with visit weight on the
middle edge; each of the four coordinates costs J L². -/
theorem central_cross_incidence {N : ℕ} (X B : Fin N→Fin N→ℝ) (J L : ℝ)
    (hJ : 0≤J) (hL : 0≤L) (hX : ∀ i j,0≤X i j) (hB : ∀ i j,0≤B i j)
    (hXs : ∀ i j,X i j=X j i) (hBs : ∀ i j,B i j=B j i)
    (hXr : ∀ i,∑ j,X i j≤J) (hBr : ∀ i,∑ j,B i j≤L) (x : Fin N) :
    (∑ p∈univ.filter (fun p=>x∈futureQuadSupport p),
      X p.1 p.2.1*B p.1 p.2.2.1*B p.2.1 p.2.2.2)≤4*J*L^2 := by
  let F := fun p : FutureQuad N=>X p.1 p.2.1*B p.1 p.2.2.1*B p.2.1 p.2.2.2
  let b := fun i=>∑ k,B i k
  have hb (i : Fin N) : 0≤b i := sum_nonneg fun k _=>hB _ _
  have hf (i j k l : Fin N) : F (i,j,k,l)=F (j,i,l,k) := by unfold F; rw [hXs i j]; ring
  have h₁ : (∑ j : Fin N,∑ k : Fin N,∑ l : Fin N,F (x,j,k,l))≤J*L^2 := by
    calc
      _ = ∑ j,X x j*b x*b j := by
        apply sum_congr rfl
        intro j _
        unfold F b
        simp_rw [←mul_sum,←sum_mul]
        rw [←mul_sum]
      _ ≤ ∑ j,X x j*L*L := sum_le_sum fun j _=>mul_le_mul
        (mul_le_mul_of_nonneg_left (hBr x) (hX _ _)) (hBr j) (hb j) (mul_nonneg (hX _ _) hL)
      _ = (∑ j,X x j)*L^2 := by rw [←sum_mul,←sum_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hXr x) (sq_nonneg _)
  have h₂ : (∑ i : Fin N,∑ k : Fin N,∑ l : Fin N,F (i,x,k,l))≤J*L^2 := by
    calc
      _ = ∑ i : Fin N,∑ l : Fin N,∑ k : Fin N,F (x,i,l,k) := by
        apply sum_congr rfl
        intro i _
        simp_rw [hf i x]
        exact sum_comm
      _ ≤ _ := h₁
  have h₃ : (∑ i : Fin N,∑ j : Fin N,∑ l : Fin N,F (i,j,x,l))≤J*L^2 := by
    calc
      _ = ∑ i,∑ j,X i j*B i x*b j := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        dsimp only [F,b]
        rw [←mul_sum]
      _ ≤ ∑ i,∑ j,X i j*B i x*L := sum_le_sum fun i _=>sum_le_sum fun j _=>
        mul_le_mul_of_nonneg_left (hBr j) (mul_nonneg (hX _ _) (hB _ _))
      _ = ∑ i,(∑ j,X i j)*B i x*L := by
        apply sum_congr rfl
        intro i _
        rw [sum_mul,sum_mul]
      _ ≤ ∑ i,J*B x i*L := sum_le_sum fun i _=>by
        rw [hBs i x]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hXr i) (hB _ _)) hL
      _ = J*b x*L := by unfold b; rw [←sum_mul,←mul_sum]
      _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hBr x) hJ) hL).trans_eq (by ring)
  have h₄ : (∑ i : Fin N,∑ j : Fin N,∑ k : Fin N,F (i,j,k,x))≤J*L^2 := by
    calc
      _ = ∑ j : Fin N,∑ i : Fin N,∑ k : Fin N,F (i,j,k,x) := sum_comm
      _ = ∑ j : Fin N,∑ i : Fin N,∑ k : Fin N,F (j,i,x,k) := by
        apply sum_congr rfl
        intro j _
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro k _
        exact hf i j k x
      _ ≤ _ := h₃
  exact (future_quad_incidence_le F (fun p=>mul_nonneg (mul_nonneg (hX _ _) (hB _ _)) (hB _ _)) x).trans (by linarith)

end ChaosF.Proofs
