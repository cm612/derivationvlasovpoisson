module

public import RieszChaos.ProofsB.IndEAbs
public import RieszChaos.Setting.Measures

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory

/-- Absolute first moment of the distinct-triple statistic in terms of its
two-coordinate projection and the full three-coordinate kernel. -/
theorem varSup_outer_abs {N : ℕ} (hN : 2 ≤ N) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (m₀ : Phase → Phase → Phase → ℝ) (M : ℝ)
    (hm : Measurable (fun p : Phase × Phase × Phase => m₀ p.1 p.2.1 p.2.2))
    (hM : ∀ x y z, |m₀ x y z| ≤ M)
    (hc1 : ∀ x z, ∫ y, m₀ x y z ∂μ = 0) (hc2 : ∀ x y, ∫ z, m₀ x y z ∂μ = 0)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hq : (∫ p : Phase × Phase, inde_q μ m₀ p.1 p.2 ^ 2 ∂(μ.prod μ)) ≤ A ^ 2)
    (ht : (∫ x : Fin 3 → Phase, m₀ (x 0) (x 1) (x 2) ^ 2
      ∂(Measure.pi fun _ : Fin 3 => μ)) ≤ B ^ 2) :
    Integrable (fun W : Config N => ((N : ℝ)⁻¹) ^ 2 *
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        if i ≠ j ∧ j ≠ k ∧ i ≠ k then m₀ (W i) (W j) (W k) else 0) (productMeasure μ N) ∧
    (∫ W : Config N, |((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        if i ≠ j ∧ j ≠ k ∧ i ≠ k then m₀ (W i) (W j) (W k) else 0|
      ∂productMeasure μ N) ≤ 2 * A + 3 * (N : ℝ) ^ (-(1/2 : ℝ)) * B := by
  let : IsProbabilityMeasure (productMeasure μ N) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin N => μ)))
  refine ⟨inde_int_bdd _ _ (inde_meas_indeA hm)
      (((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) ^ 3 * |M|)) ?_, ?_⟩
  · intro W
    change |indeA m₀ N W| ≤ _
    rw [indeA, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (inde_triple_bdd (fun i j k => m₀ (W i) (W j) (W k)) M (fun i j k => hM _ _ _))
      (sq_nonneg _)
  · have hq' := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 2))
    have ht' := Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 6 * (N : ℝ)⁻¹))
    have hq'' : Real.sqrt (2 * A ^ 2) ≤ 2 * A := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hA]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 (by norm_num)) hA
    have ht'' : Real.sqrt ((6 * (N : ℝ)⁻¹) * B ^ 2) ≤ 3 * (N : ℝ) ^ (-(1/2 : ℝ)) * B := by
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 6 * (N : ℝ)⁻¹), Real.sqrt_sq hB,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_inv, Real.sqrt_eq_rpow (N : ℝ),
        ← Real.rpow_neg (Nat.cast_nonneg N)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 (by norm_num)) (by positivity)) hB
    exact (inde_abs hN μ m₀ M hm hM hc1 hc2).trans
      (add_le_add (hq'.trans hq'') (ht'.trans ht''))

end RieszChaos.ProofsB
