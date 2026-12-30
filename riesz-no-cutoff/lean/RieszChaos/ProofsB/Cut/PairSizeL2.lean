module

public import RieszChaos.ProofsB.Cut.PairSizeCount
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

namespace RieszChaos.ProofsB

open Finset MeasureTheory
open scoped BigOperators

/-- Squared (L^2) norm of a normalized strict-pair sum, from the repeated,
intersecting, and disjoint pair contributions. The disjoint contribution
uses a bound on the signed integral, so cancellation can be preserved. -/
theorem cut_pair_L2_sq_conditional {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (hN : 0 < N) (p : Fin N → Fin N → Ω → ℝ)
    {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hint : ∀ i j k l, i < j → k < l →
      Integrable (fun z => p i j z * p k l z) μ)
    (hrep : ∀ i j, i < j → (∫ z, (p i j z)^2 ∂μ) ≤ A)
    (htree : ∀ i j k l, i < j → k < l → (i,j) ≠ (k,l) →
      ¬cut_pair_disjoint (i,j) (k,l) → (∫ z, p i j z * p k l z ∂μ) ≤ B)
    (hdis : ∀ i j k l, i < j → k < l →
      cut_pair_disjoint (i,j) (k,l) → (∫ z, p i j z * p k l z ∂μ) ≤ D) :
    (∫ z, ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ univ.filter (i < ·), p i j z)^2 ∂μ) ≤
      A + 4 * (N : ℝ) * B + (N : ℝ)^2 * D := by
  classical
  let Q := Fin N × Fin N
  let g (a : Q) (z : Ω) := if a.1 < a.2 then p a.1 a.2 z else 0
  let F (q : Q × Q) := ∫ z, g q.1 z * g q.2 z ∂μ
  have hgin (q : Q × Q) : Integrable (fun z => g q.1 z * g q.2 z) μ := by
    by_cases h₁ : q.1.1 < q.1.2 <;> by_cases h₂ : q.2.1 < q.2.2
    · simpa [g, h₁, h₂] using hint _ _ _ _ h₁ h₂
    all_goals simp [g, h₁, h₂]
  have H := cut_pair_partition_bound F hA hB hD ?_ ?_ ?_
  · have hsum (z : Ω) : (∑ i : Fin N, ∑ j ∈ univ.filter (i < ·), p i j z) =
        (∑ a : Q, g a z) := by
      simp [sum_filter, Fintype.sum_prod_type, g, Q]
    have hsq (z : Ω) : (∑ a : Q, g a z)^2 =
        ∑ q : Q × Q, g q.1 z * g q.2 z := by
      calc
        _ = ∑ a : Q, ∑ b : Q, g a z * g b z := by
          rw [pow_two, sum_mul]
          simp only [mul_sum]
        _ = _ := (Fintype.sum_prod_type (fun q : Q × Q => g q.1 z * g q.2 z)).symm
    simp_rw [hsum, mul_pow, hsq]
    rw [integral_const_mul, integral_finsetSum _ (fun a _ => hgin a)]
    have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
    have hbound := mul_le_mul_of_nonneg_left H (sq_nonneg (N : ℝ)⁻¹)
    rw [Fintype.card_fin] at hbound
    convert hbound using 1
    field_simp
  · intro a
    by_cases ha : a.1 < a.2
    · simpa [F, g, ha, pow_two] using hrep _ _ ha
    · simpa [F, g, ha] using hA
  · intro a b hab hd
    by_cases ha : a.1 < a.2 <;> by_cases hb : b.1 < b.2
    · simpa [F, g, ha, hb] using htree _ _ _ _ ha hb hab hd
    all_goals simpa [F, g, ha, hb] using hB
  · intro a b hd
    by_cases ha : a.1 < a.2 <;> by_cases hb : b.1 < b.2
    · simpa [F, g, ha, hb] using hdis _ _ _ _ ha hb hd
    all_goals simpa [F, g, ha, hb] using hD

end RieszChaos.ProofsB
