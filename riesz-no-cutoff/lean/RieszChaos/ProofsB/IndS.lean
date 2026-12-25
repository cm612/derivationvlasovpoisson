module

public import RieszChaos.ProofsB.IndAPi

@[expose] public section

/-!
# IND-S: Schur test for a non-negative kernel (lower integrals)

For a measurable kernel `k : X → X → ℝ≥0∞` with all row integrals `∫ k(x,·) dμ ≤ A` and all column
integrals `∫ k(·,y) dμ ≤ A`, and a measurable weight `a`,
`∫ (∫ a(x) k(x,y) dμ(x))² dμ(y) ≤ A² ∫ a² dμ`.

The proof uses the Cauchy–Schwarz inequality for lower integrals `(∫ a k)² ≤ (∫ a² k)(∫ k)`
(Hölder with exponents `2, 2` applied to `a k^{1/2}` and `k^{1/2}`), then Tonelli.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace RieszChaos.ProofsB

variable {X : Type*} [MeasurableSpace X]

/-- Square root of a lower integrand: `(z^{1/2})² = z`. -/
lemma inda_ennreal_sqrt_sq (z : ℝ≥0∞) : (z ^ (1 / 2 : ℝ)) ^ 2 = z := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- Cauchy–Schwarz for lower integrals: `(∫ a k)² ≤ (∫ a² k)(∫ k)`. -/
lemma inda_cs_lintegral (μ : Measure X) (a k : X → ℝ≥0∞) (ha : Measurable a)
    (hk : Measurable k) :
    (∫⁻ x, a x * k x ∂μ) ^ 2 ≤ (∫⁻ x, a x ^ 2 * k x ∂μ) * (∫⁻ x, k x ∂μ) := by
  have hpq : Real.HolderConjugate 2 2 := Real.HolderConjugate.two_two
  set s : X → ℝ≥0∞ := fun x => k x ^ (1 / 2 : ℝ) with hs_def
  have hs : Measurable s := hk.pow_const _
  have hsq : ∀ x, s x * s x = k x := by
    intro x
    simp only [hs_def]
    rw [← ENNReal.rpow_add_of_nonneg (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)]
    norm_num
  have hsq2 : ∀ x, s x ^ (2 : ℝ) = k x := by
    intro x
    rw [ENNReal.rpow_two, sq, hsq x]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (f := fun x => a x * s x) (g := s)
    (ha.mul hs).aemeasurable hs.aemeasurable
  have e1 : ∫⁻ x, ((fun x => a x * s x) * s) x ∂μ = ∫⁻ x, a x * k x ∂μ := by
    congr 1; ext x; simp only [Pi.mul_apply]; rw [mul_assoc, hsq x]
  have e2 : ∫⁻ x, (a x * s x) ^ (2 : ℝ) ∂μ = ∫⁻ x, a x ^ 2 * k x ∂μ := by
    congr 1; ext x
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hsq2 x, ENNReal.rpow_two]
  have e3 : ∫⁻ x, s x ^ (2 : ℝ) ∂μ = ∫⁻ x, k x ∂μ := by
    congr 1; ext x; exact hsq2 x
  rw [e1, e2, e3] at hH
  have hL := pow_le_pow_left₀ (by positivity) hH 2
  calc _ ≤ _ := hL
    _ = (∫⁻ x, a x ^ 2 * k x ∂μ) * (∫⁻ x, k x ∂μ) := by
      rw [mul_pow, inda_ennreal_sqrt_sq, inda_ennreal_sqrt_sq]

/-- **IND-S (Schur test).** -/
theorem inda_schur (μ : Measure X) [SFinite μ] (k : X → X → ℝ≥0∞)
    (hk : Measurable (Function.uncurry k)) (A : ℝ≥0∞)
    (hrow : ∀ x, ∫⁻ y, k x y ∂μ ≤ A) (hcol : ∀ y, ∫⁻ x, k x y ∂μ ≤ A)
    (a : X → ℝ≥0∞) (ha : Measurable a) :
    ∫⁻ y, (∫⁻ x, a x * k x y ∂μ) ^ 2 ∂μ ≤ A ^ 2 * ∫⁻ x, a x ^ 2 ∂μ := by
  have hk1 : ∀ y, Measurable (fun x => k x y) := fun y =>
    hk.comp (measurable_id.prodMk measurable_const)
  have hk2 : ∀ x, Measurable (fun y => k x y) := fun x =>
    hk.comp (measurable_const.prodMk measurable_id)
  have hF : Measurable (fun p : X × X => a p.1 ^ 2 * k p.1 p.2) :=
    ((ha.comp measurable_fst).pow_const 2).mul hk
  have hstep : ∀ y, (∫⁻ x, a x * k x y ∂μ) ^ 2 ≤ A * ∫⁻ x, a x ^ 2 * k x y ∂μ := by
    intro y
    calc _ ≤ (∫⁻ x, a x ^ 2 * k x y ∂μ) * (∫⁻ x, k x y ∂μ) :=
          inda_cs_lintegral μ a (fun x => k x y) ha (hk1 y)
      _ ≤ (∫⁻ x, a x ^ 2 * k x y ∂μ) * A := by gcongr; exact hcol y
      _ = A * ∫⁻ x, a x ^ 2 * k x y ∂μ := mul_comm _ _
  have hmeasI : Measurable (fun y => ∫⁻ x, a x ^ 2 * k x y ∂μ) :=
    Measurable.lintegral_prod_left' hF
  calc ∫⁻ y, (∫⁻ x, a x * k x y ∂μ) ^ 2 ∂μ
      ≤ ∫⁻ y, A * ∫⁻ x, a x ^ 2 * k x y ∂μ ∂μ := lintegral_mono hstep
    _ = A * ∫⁻ y, ∫⁻ x, a x ^ 2 * k x y ∂μ ∂μ := lintegral_const_mul _ hmeasI
    _ = A * ∫⁻ x, ∫⁻ y, a x ^ 2 * k x y ∂μ ∂μ := by
      congr 1
      exact (lintegral_lintegral_swap hF.aemeasurable).symm
    _ = A * ∫⁻ x, a x ^ 2 * ∫⁻ y, k x y ∂μ ∂μ := by
      congr 1
      apply lintegral_congr
      intro x
      rw [lintegral_const_mul _ (hk2 x)]
    _ ≤ A * ∫⁻ x, a x ^ 2 * A ∂μ :=
      by gcongr with x; exact hrow x
    _ = A ^ 2 * ∫⁻ x, a x ^ 2 ∂μ := by
      rw [lintegral_mul_const _ (ha.pow_const 2)]
      ring

end RieszChaos.ProofsB
