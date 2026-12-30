module

public import RieszChaos.ProofsB.Cut.CutMicroRows

@[expose] public section
namespace RieszChaos.ProofsB
open Finset

/-- A one-mark projection is counted N−1 times, including the two
orientations of an unordered pair. This identity includes N=0 and N=1. -/
theorem cut_projection_sum {N : ℕ} (J : Phase → ℝ) (Z : Config N) :
    pairKernelAverage (fun x y => J x + J y) Z =
      (N : ℝ)⁻¹ * ((N : ℝ) - 1) * ∑ i, J (Z i) := by
  let a : Fin N → ℝ := fun i => J (Z i)
  have h (i j : Fin N) :
      (if i < j then a i + a j else 0) =
        (if i < j then a i else 0) + (if i < j then a j else 0) := by split <;> simp
  have hrow (i : Fin N) :
      (∑ j, if i < j then a i else 0) + (∑ j, if j < i then a i else 0) =
        ((N : ℝ) - 1) * a i := by
    rw [← sum_add_distrib]
    have he (j : Fin N) : (if i < j then a i else 0) + (if j < i then a i else 0) =
        a i - (if i = j then a i else 0) := by
      rcases lt_trichotomy i j with hij | hij | hij
      · simp [hij,not_lt_of_ge hij.le,hij.ne]
      · simp [hij]
      · simp [hij,not_lt_of_ge hij.le,hij.ne']
    simp_rw [he]
    simp [sum_sub_distrib,sub_mul]
  change (N : ℝ)⁻¹ * (∑ i, ∑ j, if i < j then a i + a j else 0) =
    (N : ℝ)⁻¹ * ((N : ℝ) - 1) * ∑ i, a i
  simp_rw [h, sum_add_distrib]
  rw [sum_comm (f := fun i j => if i < j then a j else 0), ← sum_add_distrib]
  simp_rw [hrow, ← mul_sum, mul_assoc]

end RieszChaos.ProofsB
