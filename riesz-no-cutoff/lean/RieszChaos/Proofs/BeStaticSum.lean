module

public import RieszChaos.Proofs.BeTriple

/-!
# Index identities and second-moment helpers for the static error (FILE 3)

* `bs_sum_distinct_fix`: summing a function of `(j,k)` over the distinct triples `(i,j,k)`
  gives `(N-2)` times the sum over ordered pairs `j ≠ k`.
* `bs_sq_integral_le`, `bs_abs_integral_le_sqrt`: Jensen-type bounds on a probability space.
-/

@[expose] public section

open MeasureTheory Finset

namespace RieszChaos.Proofs

variable {N : ℕ}

theorem bs_card_pair_compl {j k : Fin N} (hjk : j ≠ k) :
    (Finset.univ.filter (fun i : Fin N => i ≠ j ∧ i ≠ k)).card = N - 2 := by
  have hset : Finset.univ.filter (fun i : Fin N => i ≠ j ∧ i ≠ k) = Finset.univ \ {j, k} := by
    ext i
    simp [and_comm]
  rw [hset, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, Finset.card_pair hjk]

theorem bs_two_le_of_ne {j k : Fin N} (hjk : j ≠ k) : 2 ≤ N := by
  have h := Finset.card_le_univ ({j, k} : Finset (Fin N))
  rw [Finset.card_pair hjk, Fintype.card_fin] at h
  exact h

theorem bs_sum_inner_distinct (F : Fin N → Fin N → ℝ) (j k : Fin N) :
    ∑ i : Fin N, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then F j k else 0) =
      if j ≠ k then ((N : ℝ) - 2) * F j k else 0 := by
  by_cases hjk : j = k
  · simp [hjk]
  · have hN := bs_two_le_of_ne hjk
    have hc := bs_card_pair_compl (N := N) hjk
    have hcast : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
      rw [Nat.cast_sub hN]
      norm_num
    simp only [hjk, ne_eq, not_false_eq_true, and_true, ite_true]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hc,
      hcast]

theorem bs_sum_distinct_fix (F : Fin N → Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        (if i ≠ j ∧ i ≠ k ∧ j ≠ k then F j k else 0) =
      ((N : ℝ) - 2) * ∑ j : Fin N, ∑ k : Fin N, if j ≠ k then F j k else 0 := by
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [bs_sum_inner_distinct F j k]
  split_ifs <;> ring


/-- Jensen on a probability space: `(∫ f)^2 ≤ ∫ f^2`. -/
theorem bs_sq_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : Integrable f P) (hf2 : Integrable (fun ω => f ω ^ 2) P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  have h0 : 0 ≤ ∫ ω, (f ω - ∫ ν, f ν ∂P) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have h1 : ∫ ω, (f ω - ∫ ν, f ν ∂P) ^ 2 ∂P = ∫ ω, f ω ^ 2 ∂P - (∫ ν, f ν ∂P) ^ 2 := by
    have e : (fun ω => (f ω - ∫ ν, f ν ∂P) ^ 2) =
        fun ω => (f ω ^ 2 - (2 * ∫ ν, f ν ∂P) * f ω) + (∫ ν, f ν ∂P) ^ 2 := by
      funext ω; ring
    have hi1 : Integrable (fun ω => f ω ^ 2 - (2 * ∫ ν, f ν ∂P) * f ω) P :=
      hf2.sub (hf.const_mul _)
    rw [e, integral_add hi1 (integrable_const _), integral_sub hf2 (hf.const_mul _),
      integral_const_mul, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    ring
  linarith

/-- `E|F| ≤ √(E F²)` on a probability space. -/
theorem bs_integral_abs_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P)
    (hf2 : Integrable (fun ω => f ω ^ 2) P) :
    ∫ ω, |f ω| ∂P ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) := by
  have hab : Integrable (fun ω => |f ω|) P := hf.abs
  have hab2 : Integrable (fun ω => |f ω| ^ 2) P := by simpa [sq_abs] using hf2
  have h := bs_sq_integral_le hab hab2
  have hnn : 0 ≤ ∫ ω, |f ω| ∂P := integral_nonneg fun ω => abs_nonneg _
  have e : ∫ ω, |f ω| ^ 2 ∂P = ∫ ω, f ω ^ 2 ∂P := by simp [sq_abs]
  rw [e] at h
  have h' := Real.abs_le_sqrt h
  rwa [abs_of_nonneg hnn] at h'

/-- Expansion of the real inner product on `Pos = EuclideanSpace ℝ (Fin 3)` in coordinates. -/
theorem bs_inner_eq_sum (x y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ x y = ∑ c : Fin 3, x c * y c := by
  simp [PiLp.inner_apply, mul_comm]

end RieszChaos.Proofs
