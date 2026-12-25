module
public import ChaosF.Section4.Proofs.SquareSchur

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

theorem square_positive_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i∈S,0≤f i) : ∑ i∈S,f i^2≤(∑ i∈S,f i)^2 := by
  have h0 : 0≤∑ i∈S,f i := sum_nonneg hf
  rw [pow_two,Finset.sum_mul]
  apply sum_le_sum
  intro i hi
  have h1 : f i≤∑ j∈S,f j := single_le_sum hf hi
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left h1 (hf i hi)

theorem square_absorb {ι : Type*} (S : Finset ι) (s A B M R : ι → ℝ)
    (hs : ∀ i∈S,0 ≤ s i)
    (hA : ∀ i∈S,0≤A i) (hB : ∀ i∈S,0≤B i) (hM : ∀ i∈S,0≤M i) (hR : ∀ i∈S,0≤R i)
    (hpoint : ∀ i∈S,s i≤A i+B i+M i+R i)
    (hfeedback : ∑ i∈S,R i^2≤(1/8:ℝ)*(∑ i∈S,s i^2)) :
    ∑ i∈S,s i^2≤8*((∑ i∈S,A i^2)+(∑ i∈S,B i^2)+(∑ i∈S,M i^2)) := by
  have hi (i : ι) (hi : i∈S) : s i^2≤4*(A i^2+B i^2+M i^2+R i^2) := by
    refine (pow_le_pow_left₀ (hs i hi) (hpoint i hi) 2).trans ?_
    nlinarith [sq_nonneg (A i-B i),sq_nonneg (A i-M i),sq_nonneg (A i-R i),
      sq_nonneg (B i-M i),sq_nonneg (B i-R i),sq_nonneg (M i-R i)]
  have hh := sum_le_sum hi
  rw [←mul_sum] at hh
  simp only [sum_add_distrib] at hh
  linarith
end ChaosF.Proofs
