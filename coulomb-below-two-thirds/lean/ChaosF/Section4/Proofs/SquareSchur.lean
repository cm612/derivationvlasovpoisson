module
public import ChaosF.Section4.FrameDefs
public import ChaosF.MathlibImports

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

/-- Weighted Cauchy--Schwarz on the retained list. No omitted source
enters the matrix or its column sums. -/
theorem square_schur {ι : Type*} [DecidableEq ι] (S : Finset ι) (B : ι → ι → ℝ)
    (hB : ∀ i j,0≤B i j) (K : ℝ) (hK : 0≤K)
    (hr : ∀ i∈S,∑ j∈S,B i j≤K) (hc : ∀ j∈S,∑ i∈S,B i j≤K)
    (s : ι → ℝ) :
    ∑ i∈S,(∑ j∈S,B i j*(s i+s j))^2≤4*K^2*(∑ i∈S,s i^2) := by
  have hcs (i : ι) : (∑ j∈S,B i j*(s i+s j))^2≤
      (∑ j∈S,B i j)*(∑ j∈S,B i j*(s i+s j)^2) := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq S (fun j=>Real.sqrt (B i j)) (fun j=>Real.sqrt (B i j)*(s i+s j))
    have h1 (j : ι) : Real.sqrt (B i j)*(Real.sqrt (B i j)*(s i+s j))=B i j*(s i+s j) := by
      rw [←mul_assoc,Real.mul_self_sqrt (hB i j)]
    have h2 (j : ι) : (Real.sqrt (B i j)*(s i+s j))^2=B i j*(s i+s j)^2 := by rw [mul_pow,Real.sq_sqrt (hB i j)]
    simpa only [h1,h2,Real.sq_sqrt (hB i _)] using hh
  have hrow (i : ι) (hi : i∈S) : (∑ j∈S,B i j*(s i+s j))^2≤K*(∑ j∈S,2*B i j*(s i^2+s j^2)) := by
    calc
      _ ≤ K*(∑ j∈S,B i j*(s i+s j)^2) := (hcs i).trans (mul_le_mul_of_nonneg_right (hr i hi) (sum_nonneg fun j _=>mul_nonneg (hB i j) (sq_nonneg _)))
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hK
        apply sum_le_sum
        intro j _
        have hh : (s i+s j)^2≤2*(s i^2+s j^2) := by nlinarith [sq_nonneg (s i-s j)]
        nlinarith [mul_le_mul_of_nonneg_left hh (hB i j)]
  have hsplit (i j : ι) : 2*B i j*(s i^2+s j^2)=2*(B i j*s i^2+B i j*s j^2) := by ring
  calc
    _ ≤ ∑ i∈S,K*(∑ j∈S,2*B i j*(s i^2+s j^2)) := sum_le_sum fun i hi=>hrow i hi
    _ = K*(2*((∑ i∈S,(∑ j∈S,B i j)*s i^2)+(∑ j∈S,(∑ i∈S,B i j)*s j^2))) := by
      simp_rw [hsplit,←mul_sum,sum_add_distrib,←sum_mul]
      rw [sum_comm (s:=S) (t:=S) (f:=fun i j => B i j*s j^2)]
      simp_rw [←sum_mul]
    _ ≤ _ := by
      have h1 : (∑ i∈S,(∑ j∈S,B i j)*s i^2)≤K*∑ i∈S,s i^2 := by
        rw [mul_sum]
        exact sum_le_sum fun i hi=>mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)
      have h2 : (∑ j∈S,(∑ i∈S,B i j)*s j^2)≤K*∑ j∈S,s j^2 := by
        rw [mul_sum]
        exact sum_le_sum fun j hj=>mul_le_mul_of_nonneg_right (hc j hj) (sq_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hK]
end ChaosF.Proofs
