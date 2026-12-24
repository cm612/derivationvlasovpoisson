module
public import ChaosF.Section5.Proofs.FutureJointHit

@[expose] public section
namespace ChaosF.Proofs

open Finset

/-- Cauchy--Schwarz converts the joint visit/matrix energy into the
weighted exterior comparison estimate. The column term costs the
mixed Gram sum, not an extra factor of N. -/
theorem future_matrix_cs {ι : Type*} (S : Finset ι) (J b s : ι→ℝ) (B : ι→ι→ℝ)
    (L X H : ℝ) (hL : 0≤L) (hX : 0≤X) (hH : 0≤H)
    (hJ : ∀ i∈S,0≤J i ∧ J i≤L)
    (hB : ∀ i∈S,∀ j∈S,0≤B i j)
    (hb : ∀ j∈S,b j=∑ i∈S,B i j)
    (hS : ∑ i∈S,s i^2≤H)
    (henergy : ∑ i∈S,J i*((b i)^2+∑ j∈S,B i j*b j)≤X) :
    (∑ i∈S,J i*b i*s i)+(∑ i∈S,∑ j∈S,J i*B i j*s j)≤2*Real.sqrt (L*X)*Real.sqrt H := by
  have hbn (i : ι) (hi : i∈S) : 0≤b i := by rw [hb i hi]; exact sum_nonneg fun j hj=>hB j hj i hi
  have hE₁ : ∑ i∈S,J i*(b i)^2≤X := by
    refine (sum_le_sum fun i hi=>?_).trans henergy
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sum_nonneg fun j hj=>mul_nonneg (hB i hi j hj) (hbn j hj))) (hJ i hi).1
  have hE₂ : ∑ i∈S,J i*(∑ j∈S,B i j*b j)≤X := by
    refine (sum_le_sum fun i hi=>?_).trans henergy
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (hJ i hi).1
  have hA₁ : ∑ i∈S,(J i*b i)^2≤L*X := by
    calc
      _ ≤ ∑ i∈S,L*(J i*b i^2) := sum_le_sum fun i hi=>by
        have hh := mul_le_mul_of_nonneg_right (hJ i hi).2 (mul_nonneg (hJ i hi).1 (sq_nonneg (b i)))
        nlinarith
      _ = L*(∑ i∈S,J i*b i^2) := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hE₁ hL
  let c := fun j=>∑ i∈S,J i*B i j
  have hc (j : ι) (hj : j∈S) : 0≤c j ∧ c j≤L*b j := by
    unfold c
    refine ⟨sum_nonneg fun i hi=>mul_nonneg (hJ i hi).1 (hB i hi j hj),?_⟩
    rw [hb j hj,mul_sum]
    exact sum_le_sum fun i hi=>mul_le_mul_of_nonneg_right (hJ i hi).2 (hB i hi j hj)
  have hA₂ : ∑ j∈S,(c j)^2≤L*X := by
    calc
      _ ≤ ∑ j∈S,L*(c j*b j) := sum_le_sum fun j hj=>by
        have hh := mul_le_mul_of_nonneg_left (hc j hj).2 (hc j hj).1
        nlinarith
      _ = L*(∑ j∈S,c j*b j) := (mul_sum ..).symm
      _ = L*(∑ i∈S,J i*(∑ j∈S,B i j*b j)) := by
        congr 1
        unfold c
        simp_rw [sum_mul,mul_sum,mul_assoc]
        exact sum_comm
      _ ≤ _ := mul_le_mul_of_nonneg_left hE₂ hL
  have hCS (a : ι→ℝ) (ha : ∑ i∈S,a i^2≤L*X) :
      ∑ i∈S,a i*s i≤Real.sqrt (L*X)*Real.sqrt H := by
    have hh := Real.sum_mul_le_sqrt_mul_sqrt S a s
    exact hh.trans (mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hS) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hsum : (∑ i∈S,∑ j∈S,J i*B i j*s j)=∑ j∈S,c j*s j := by
    simp_rw [c,sum_mul]
    exact sum_comm
  rw [hsum]
  have h₁ := hCS (fun i=>J i*b i) hA₁
  have h₂ := hCS c hA₂
  linarith

end ChaosF.Proofs
