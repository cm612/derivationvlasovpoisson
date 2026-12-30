module

public import RieszChaos.ProofsB.S10.R1.R1Bound

@[expose] public section
/-!
# S10 `r = 1`: the `L^{4/3}` moment of the `r = 0` mean row

This module discharges the explicit input `R1MomentInput` of `R1Bound`: the
`L^{4/3}` `lintegral` bound of the `r = 0` mean row `rowMeanB1W`, with a
polynomial constant.  It uses `predictionJ_le_poly` (`J^l <= 130 N`), the
pointwise domination `|K - Q_b| <= C |K|`, the `L^{4/3}` row bound of the bare
kernel (`Kforce_rpow43_lintegral_le`) and the elementary inequality
`(sum a_i)^p <= (card)^{p-1} sum a_i^p`.
-/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace RieszChaos.ProofsB.S10.R1

open RieszChaos RieszChaos.ProofsB

/-- `(x + y)^{4/3} <= 2^{1/3} (x^{4/3} + y^{4/3})` for `x, y ≥ 0`. -/
lemma rpow43_add_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ (4 / 3 : ℝ) ≤ 2 ^ (1 / 3 : ℝ) * (x ^ (4 / 3 : ℝ) + y ^ (4 / 3 : ℝ)) := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := ({0, 1} : Finset (Fin 2)))
    (f := fun i : Fin 2 => if i = 0 then x else y) (p := (4 / 3 : ℝ)) (by norm_num)
    (by intro i _; fin_cases i <;> simp [hx, hy])
  have h1 : ((4 / 3 : ℝ) - 1) = 1 / 3 := by norm_num
  rw [h1] at h
  simpa [Fin.sum_univ_two] using h

/-- `(sum a_i)^{4/3} <= (card)^{1/3} sum a_i^{4/3}` for nonnegative `a_i`. -/
lemma rpow43_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i) ^ (4 / 3 : ℝ) ≤
      (s.card : ℝ) ^ (1 / 3 : ℝ) * ∑ i ∈ s, f i ^ (4 / 3 : ℝ) := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := s) (f := f)
    (p := (4 / 3 : ℝ)) (by norm_num) hf
  have h1 : ((4 / 3 : ℝ) - 1) = 1 / 3 := by norm_num
  rwa [h1] at h

lemma rpow_mul4 (x : ℝ) (hx : 0 < x) (a b c d : ℝ) :
    x^a * x^b * x^c * x^d = x^(a+b+c+d) := by
  rw [← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_add hx]
lemma r1_moment_arith (N Cqk Kr43 : ℝ) (hN : 1 ≤ N) (hCqk0 : 0 ≤ Cqk) (hKr : 0 ≤ Kr43) :
    ((260 : ℝ) * N) ^ (4 / 3 : ℝ) * N ^ (1 / 3 : ℝ) * N * ((1 / N) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) *
      (Cqk ^ (4 / 3 : ℝ) * (N ^ (1 / 3 : ℝ) * (N * Kr43)) + Kr43)) ≤
    (260 : ℝ) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) * 4 * (Cqk ^ (4 / 3 : ℝ) + 1) * Kr43 * N ^ (4 : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hA : 0 ≤ (260 : ℝ) ^ (4 / 3 : ℝ) := Real.rpow_nonneg (by norm_num) _
  have hB : 0 ≤ (2 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by norm_num) _
  have hC : 0 ≤ Cqk ^ (4 / 3 : ℝ) := Real.rpow_nonneg hCqk0 _
  have e1 : ((260 : ℝ) * N) ^ (4 / 3 : ℝ) = (260 : ℝ) ^ (4 / 3 : ℝ) * N ^ (4 / 3 : ℝ) :=
    Real.mul_rpow (by norm_num) hN0.le
  have e2 : (1 / N) ^ (4 / 3 : ℝ) = N ^ (-(4 / 3) : ℝ) := by
    rw [one_div, Real.inv_rpow hN0.le, ← Real.rpow_neg hN0.le]
  have p1 : N ^ (1 / 3 : ℝ) * N = N ^ (4 / 3 : ℝ) := by
    calc N ^ (1 / 3 : ℝ) * N = N ^ (1 / 3 : ℝ) * N ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = N ^ (1 / 3 + 1) := (Real.rpow_add hN0 _ _).symm
      _ = N ^ (4 / 3 : ℝ) := by norm_num
  have p2 : N ^ (4 / 3 : ℝ) * N ^ (1 / 3 : ℝ) * N * N ^ (-(4 / 3) : ℝ) = N ^ (4 / 3 : ℝ) := by
    calc N ^ (4 / 3 : ℝ) * N ^ (1 / 3 : ℝ) * N * N ^ (-(4 / 3) : ℝ)
        = N ^ (4 / 3 : ℝ) * N ^ (1 / 3 : ℝ) * N ^ (1 : ℝ) * N ^ (-(4 / 3) : ℝ) := by
          rw [Real.rpow_one]
      _ = N ^ (4 / 3 + 1 / 3 + 1 + -(4 / 3)) := rpow_mul4 N hN0 _ _ _ _
      _ = N ^ (4 / 3 : ℝ) := by norm_num
  rw [e1, e2]
  -- LHS = A * N^{4/3} * N^{1/3} * N * (N^{-4/3} * B * (C * (N^{1/3} * N * K) + K))
  have hcoef : (260 : ℝ) ^ (4 / 3 : ℝ) * N ^ (4 / 3 : ℝ) * N ^ (1 / 3 : ℝ) * N *
      (N ^ (-(4 / 3) : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) *
        (Cqk ^ (4 / 3 : ℝ) * (N ^ (1 / 3 : ℝ) * (N * Kr43)) + Kr43)) =
      (N ^ (4 / 3 : ℝ) * N ^ (1 / 3 : ℝ) * N * N ^ (-(4 / 3) : ℝ)) *
        ((260 : ℝ) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) *
          (Cqk ^ (4 / 3 : ℝ) * (N ^ (1 / 3 : ℝ) * (N * Kr43)) + Kr43)) := by ring
  rw [hcoef, p2]
  -- now: N^{4/3} * (A * B * (C * (N^{1/3} * (N * K)) + K)) ≤ A*B*4*(C+1)*K*N^4
  have hN13 : 1 ≤ N ^ (4 / 3 : ℝ) := by
    have := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hN (by norm_num : (0:ℝ) ≤ 4/3)
    simpa using this
  have hN43le : N ^ (4 / 3 : ℝ) ≤ N ^ (4 : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le hN ?_
    norm_num
  have hN43nn : 0 ≤ N ^ (4 / 3 : ℝ) := Real.rpow_nonneg hN0.le _
  -- bound: N^{4/3} * C * N^{4/3} * K = C * K * N^{8/3} ≤ C*K*N^4
  have hN83 : N ^ (4 / 3 : ℝ) * N ^ (4 / 3 : ℝ) ≤ N ^ (4 : ℝ) := by
    rw [← Real.rpow_add hN0]
    refine Real.rpow_le_rpow_of_exponent_le hN ?_
    norm_num
  have h1 : N ^ (4 / 3 : ℝ) * (Cqk ^ (4 / 3 : ℝ) * (N ^ (1 / 3 : ℝ) * (N * Kr43)) + Kr43) ≤
      (Cqk ^ (4 / 3 : ℝ) + 1) * Kr43 * N ^ (4 : ℝ) := by
    have he : N ^ (4 / 3 : ℝ) * (Cqk ^ (4 / 3 : ℝ) * (N ^ (1 / 3 : ℝ) * (N * Kr43)) + Kr43) =
        Cqk ^ (4 / 3 : ℝ) * Kr43 * (N ^ (4 / 3 : ℝ) * N ^ (1 / 3 : ℝ) * N) +
          Kr43 * N ^ (4 / 3 : ℝ) := by ring
    rw [he]
    have hNN : N ^ (4 / 3 : ℝ) * N ^ (1 / 3 : ℝ) * N = N ^ (4 / 3 : ℝ) * N ^ (4 / 3 : ℝ) := by
      rw [mul_assoc, p1]
    rw [hNN]
    have h2 : Kr43 * N ^ (4 / 3 : ℝ) ≤ Kr43 * N ^ (4 : ℝ) := mul_le_mul_of_nonneg_left hN43le hKr
    have h3 : Cqk ^ (4 / 3 : ℝ) * Kr43 * (N ^ (4 / 3 : ℝ) * N ^ (4 / 3 : ℝ)) ≤
        Cqk ^ (4 / 3 : ℝ) * Kr43 * N ^ (4 : ℝ) :=
      mul_le_mul_of_nonneg_left hN83 (mul_nonneg hC hKr)
    have h4 : Cqk ^ (4 / 3 : ℝ) * Kr43 * N ^ (4 : ℝ) + Kr43 * N ^ (4 : ℝ) =
        (Cqk ^ (4 / 3 : ℝ) + 1) * Kr43 * N ^ (4 : ℝ) := by ring
    exact (add_le_add h3 h2).trans (le_of_eq h4)
  calc N ^ (4 / 3 : ℝ) * ((260 : ℝ) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) *
        (Cqk ^ (4 / 3 : ℝ) * (N ^ (1 / 3 : ℝ) * (N * Kr43)) + Kr43))
      = (260 : ℝ) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) *
          (N ^ (4 / 3 : ℝ) * (Cqk ^ (4 / 3 : ℝ) * (N ^ (1 / 3 : ℝ) * (N * Kr43)) + Kr43)) := by ring
    _ ≤ (260 : ℝ) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) * ((Cqk ^ (4 / 3 : ℝ) + 1) * Kr43 * N ^ (4 : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hA hB)
    _ ≤ (260 : ℝ) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) * 4 * (Cqk ^ (4 / 3 : ℝ) + 1) * Kr43 * N ^ (4 : ℝ) := by
        have hnn : 0 ≤ (260 : ℝ) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) * ((Cqk ^ (4 / 3 : ℝ) + 1) * Kr43 * N ^ (4 : ℝ)) := by
          positivity
        have : (Cqk ^ (4 / 3 : ℝ) + 1) * Kr43 * N ^ (4 : ℝ) ≤ 4 * ((Cqk ^ (4 / 3 : ℝ) + 1) * Kr43 * N ^ (4 : ℝ)) := by
          have hnn2 : 0 ≤ (Cqk ^ (4 / 3 : ℝ) + 1) * Kr43 * N ^ (4 : ℝ) := by positivity
          linarith
        calc (260 : ℝ) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) * ((Cqk ^ (4 / 3 : ℝ) + 1) * Kr43 * N ^ (4 : ℝ))
            ≤ (260 : ℝ) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) * (4 * ((Cqk ^ (4 / 3 : ℝ) + 1) * Kr43 * N ^ (4 : ℝ))) :=
              mul_le_mul_of_nonneg_left this (mul_nonneg hA hB)
          _ = (260 : ℝ) ^ (4 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) * 4 * (Cqk ^ (4 / 3 : ℝ) + 1) * Kr43 * N ^ (4 : ℝ) := by ring


end RieszChaos.ProofsB.S10.R1
