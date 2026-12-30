module

public import RieszChaos.ProofsB.Lead.CltVar4

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB

universe u

variable {X : Type u} [MeasurableSpace X]

section Sigma

variable {μ : Measure X} [IsProbabilityMeasure μ] {H : X → X → ℝ}

/-- The second moment of the centred quadratic form is at most `R²/N + 2 ∬G²`. -/
lemma clt_sigma_sq {n : ℕ} (hm : Measurable (Function.uncurry H)) {L : ℝ} (hL0 : 0 ≤ L)
    (hb : ∀ x y, |H x y| ≤ L) (hc2 : ∀ w, ∫ x, H x w ∂μ = 0) {R : ℝ}
    (hrow : ∀ x, ∫ y, H x y ^ 2 ∂μ ≤ R) :
    ∫ Z, cltSig μ H Z ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      ≤ R ^ 2 / ((n : ℝ) + 1) + 2 * cltG2 μ H := by
  have hN0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let f : Fin (n + 1) × Fin (n + 1) → (Fin (n + 1) → X) → ℝ :=
    fun p Z => cltW p.1 p.2 * cltF μ H p.1 p.2 Z
  have hfm : ∀ p, Measurable (f p) := fun p => measurable_const.mul (clt_F_meas hm p.1 p.2)
  have hfb : ∀ p Z, |f p Z| ≤ ((n : ℝ) + 1) * (2 * L ^ 2) := fun p Z => by
    simp only [f]
    rw [abs_mul, abs_of_nonneg (cltW_nonneg _ _)]
    exact mul_le_mul (cltW_le _ _) (clt_F_abs hm hL0 hb _ _ Z) (abs_nonneg _)
      (by positivity)
  have hS : ∀ Z, cltSig μ H Z = ((n : ℝ) + 1)⁻¹ ^ 2 * ∑ p, f p Z := by
    intro Z
    unfold cltSig
    rw [Fintype.sum_prod_type]
  have hsq : ∫ Z, cltSig μ H Z ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
      (((n : ℝ) + 1)⁻¹ ^ 2) ^ 2 *
        ∑ p, ∑ q, ∫ Z, f p Z * f q Z ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
    simp_rw [hS, mul_pow]
    rw [integral_const_mul, clt_int_sq_sum f hfm hfb]
  have hpq : ∀ p q : Fin (n + 1) × Fin (n + 1),
      ∫ Z, f p Z * f q Z ∂(Measure.pi fun _ : Fin (n + 1) => μ) ≤
        ((n : ℝ) + 1) ^ 2 * cltBeta R (cltG2 μ H) p.1 p.2 q.1 q.2 := by
    intro p q
    have hid : ∀ Z, f p Z * f q Z =
        (cltW p.1 p.2 * cltW q.1 q.2) * (cltF μ H p.1 p.2 Z * cltF μ H q.1 q.2 Z) :=
      fun Z => by simp only [f]; ring
    simp_rw [hid]
    rw [integral_const_mul]
    have hI := clt_orth_abs_le hm hL0 hb hc2 hrow p.1 p.2 q.1 q.2
    have hW0 : 0 ≤ cltW p.1 p.2 * cltW q.1 q.2 :=
      mul_nonneg (cltW_nonneg _ _) (cltW_nonneg _ _)
    have hW1 : cltW p.1 p.2 * cltW q.1 q.2 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) :=
      mul_le_mul (cltW_le _ _) (cltW_le _ _) (cltW_nonneg _ _) hN0.le
    calc cltW p.1 p.2 * cltW q.1 q.2 *
          ∫ Z, cltF μ H p.1 p.2 Z * cltF μ H q.1 q.2 Z ∂(Measure.pi fun _ : Fin (n + 1) => μ)
        ≤ cltW p.1 p.2 * cltW q.1 q.2 *
          |∫ Z, cltF μ H p.1 p.2 Z * cltF μ H q.1 q.2 Z ∂(Measure.pi fun _ : Fin (n + 1) => μ)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hW0
      _ ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) * cltBeta R (cltG2 μ H) p.1 p.2 q.1 q.2 :=
          mul_le_mul hW1 hI (abs_nonneg _) (by
            have := (abs_nonneg _).trans hI
            positivity)
      _ = ((n : ℝ) + 1) ^ 2 * cltBeta R (cltG2 μ H) p.1 p.2 q.1 q.2 := by ring
  have hsum0 : ∑ p : Fin (n + 1) × Fin (n + 1), ∑ q : Fin (n + 1) × Fin (n + 1), ∫ Z, f p Z * f q Z ∂(Measure.pi fun _ : Fin (n + 1) => μ) ≤
      ((n : ℝ) + 1) ^ 2 * ∑ p : Fin (n + 1) × Fin (n + 1), ∑ q : Fin (n + 1) × Fin (n + 1),
        cltBeta R (cltG2 μ H) p.1 p.2 q.1 q.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun p _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun q _ => hpq p q)
  have hβ4 : ∑ p : Fin (n + 1) × Fin (n + 1), ∑ q : Fin (n + 1) × Fin (n + 1),
      cltBeta R (cltG2 μ H) p.1 p.2 q.1 q.2 = ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        ∑ c : Fin (n + 1), ∑ d : Fin (n + 1), cltBeta R (cltG2 μ H) a b c d := by
    simp only [Fintype.sum_prod_type]
  have hsum : ∑ p : Fin (n + 1) × Fin (n + 1), ∑ q : Fin (n + 1) × Fin (n + 1), ∫ Z, f p Z * f q Z ∂(Measure.pi fun _ : Fin (n + 1) => μ) ≤
      ((n : ℝ) + 1) ^ 2 * ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ c : Fin (n + 1),
        ∑ d : Fin (n + 1), cltBeta R (cltG2 μ H) a b c d := by
    rw [← hβ4]
    exact hsum0
  have hβb := clt_beta_sum (n := n) R (cltG2 μ H) clt_G2_nonneg
  have hfinal : (((n : ℝ) + 1)⁻¹ ^ 2) ^ 2 *
      (((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) * R ^ 2 + 2 * ((n : ℝ) + 1) ^ 2 * cltG2 μ H))
      = R ^ 2 / ((n : ℝ) + 1) + 2 * cltG2 μ H := by
    field_simp
  rw [hsq]
  calc (((n : ℝ) + 1)⁻¹ ^ 2) ^ 2 *
        ∑ p, ∑ q, ∫ Z, f p Z * f q Z ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      ≤ (((n : ℝ) + 1)⁻¹ ^ 2) ^ 2 * (((n : ℝ) + 1) ^ 2 *
          ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ c : Fin (n + 1), ∑ d : Fin (n + 1),
            cltBeta R (cltG2 μ H) a b c d) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (((n : ℝ) + 1)⁻¹ ^ 2) ^ 2 *
        (((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1) * R ^ 2 + 2 * ((n : ℝ) + 1) ^ 2 * cltG2 μ H)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hβb (by positivity)) (by positivity)
    _ = R ^ 2 / ((n : ℝ) + 1) + 2 * cltG2 μ H := hfinal

end Sigma

end RieszChaos.ProofsB
