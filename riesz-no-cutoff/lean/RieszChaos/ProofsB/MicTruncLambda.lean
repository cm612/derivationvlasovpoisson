module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# A smooth bounded truncation function (M7, part 1)

We construct `Λ : ℝ → ℝ` of class `C¹` with `Λ' = φ`, where
`φ(x) = smoothTransition(2 - x) · smoothTransition(2 + x)` is a smooth cut-off with values in
`[0,1]`, equal to `1` on `[-1,1]` and to `0` outside `(-2,2)`.  Hence `Λ(x) = x` is not needed:
the properties used later are `Λ' = 1` on `[-1,1]`, `0 ≤ Λ' ≤ 1`, `|Λ| ≤ 2`, and constancy
outside `[-2,2]`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace RieszChaos.ProofsB

/-- The smooth cut-off `φ = smoothTransition(2 - x) · smoothTransition(2 + x)`. -/
noncomputable def micPhi (x : ℝ) : ℝ :=
  Real.smoothTransition (2 - x) * Real.smoothTransition (2 + x)

lemma micPhi_contDiff : ContDiff ℝ (⊤ : ℕ∞) micPhi := by
  unfold micPhi
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => Real.smoothTransition (2 - x)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => Real.smoothTransition (2 + x)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)
  exact h1.mul h2

lemma micPhi_nonneg (x : ℝ) : 0 ≤ micPhi x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma micPhi_le_one (x : ℝ) : micPhi x ≤ 1 := by
  unfold micPhi
  exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

lemma micPhi_eq_one {x : ℝ} (hx : |x| ≤ 1) : micPhi x = 1 := by
  unfold micPhi
  have h1 : Real.smoothTransition (2 - x) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith [(abs_le.mp hx).2])
  have h2 : Real.smoothTransition (2 + x) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith [(abs_le.mp hx).1])
  rw [h1, h2, one_mul]

lemma micPhi_eq_zero_of_two_le {x : ℝ} (hx : 2 ≤ x) : micPhi x = 0 := by
  unfold micPhi
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2 - x ≤ 0), zero_mul]

lemma micPhi_eq_zero_of_le_neg_two {x : ℝ} (hx : x ≤ -2) : micPhi x = 0 := by
  unfold micPhi
  rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2 + x ≤ 0), mul_zero]

/-- The primitive `Λ(x) = ∫_0^x φ`. -/
noncomputable def micLambda (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, micPhi t

lemma micLambda_hasDerivAt (x : ℝ) : HasDerivAt micLambda (micPhi x) x :=
  (micPhi_contDiff.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma micLambda_deriv : deriv micLambda = micPhi :=
  funext fun x => (micLambda_hasDerivAt x).deriv

lemma micLambda_contDiff : ContDiff ℝ (⊤ : ℕ∞) micLambda :=
  contDiff_infty_iff_deriv.mpr ⟨fun x => (micLambda_hasDerivAt x).differentiableAt,
    by rw [micLambda_deriv]; exact micPhi_contDiff⟩

lemma micLambda_const_of_two_le {x : ℝ} (hx : 2 ≤ x) : micLambda x = micLambda 2 := by
  unfold micLambda
  have hint : ∀ a b : ℝ, IntervalIntegrable micPhi volume a b := fun a b =>
    micPhi_contDiff.continuous.intervalIntegrable a b
  have h := intervalIntegral.integral_interval_sub_left (hint 0 x) (hint 0 2)
  have h0 : ∫ t in (2 : ℝ)..x, micPhi t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro t ht
      rw [Set.uIcc_of_le hx] at ht
      exact micPhi_eq_zero_of_two_le ht.1
  linarith

lemma micLambda_const_of_le_neg_two {x : ℝ} (hx : x ≤ -2) : micLambda x = micLambda (-2) := by
  unfold micLambda
  have hint : ∀ a b : ℝ, IntervalIntegrable micPhi volume a b := fun a b =>
    micPhi_contDiff.continuous.intervalIntegrable a b
  have h := intervalIntegral.integral_interval_sub_left (hint 0 (-2)) (hint 0 x)
  have h0 : ∫ t in x..(-2 : ℝ), micPhi t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro t ht
      rw [Set.uIcc_of_le hx] at ht
      exact micPhi_eq_zero_of_le_neg_two ht.2
  linarith

lemma micLambda_abs_le_two_of_abs_le {x : ℝ} (hx : |x| ≤ 2) : |micLambda x| ≤ 2 := by
  unfold micLambda
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (C := 1)
    (f := micPhi) (fun t _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (micPhi_nonneg t)]
      exact micPhi_le_one t)
  rw [Real.norm_eq_abs] at h
  have h2 : |x - 0| ≤ 2 := by simpa using hx
  have h3 : |∫ t in (0 : ℝ)..x, micPhi t| ≤ 1 * |x - 0| := h
  linarith

lemma micLambda_abs_le_two (x : ℝ) : |micLambda x| ≤ 2 := by
  rcases le_or_gt x 2 with h2 | h2
  · rcases le_or_gt x (-2) with h3 | h3
    · rw [micLambda_const_of_le_neg_two h3]
      exact micLambda_abs_le_two_of_abs_le (by simp [abs_of_neg (by norm_num : (-2 : ℝ) < 0)])
    · exact micLambda_abs_le_two_of_abs_le (abs_le.mpr ⟨h3.le, h2⟩)
  · rw [micLambda_const_of_two_le h2.le]
    exact micLambda_abs_le_two_of_abs_le (by norm_num)

/-- Existence of a `C¹` truncation function with the properties used in `mic_trunc`:
`Λ' = 1` on `[-1,1]`, `0 ≤ Λ' ≤ 1`, `|Λ| ≤ 2`, and `Λ` is constant outside `[-2,2]`. -/
theorem mic_exists_lambda :
    ∃ Λ : ℝ → ℝ, ContDiff ℝ 1 Λ ∧ (∀ x, |x| ≤ 1 → deriv Λ x = 1) ∧
      (∀ x, |Λ x| ≤ 2) ∧ (∀ x, 0 ≤ deriv Λ x ∧ deriv Λ x ≤ 1) ∧
      (∀ x, 2 ≤ x → Λ x = Λ 2) ∧ (∀ x, x ≤ -2 → Λ x = Λ (-2)) := by
  refine ⟨micLambda, micLambda_contDiff.of_le (by exact_mod_cast le_top), fun x hx => ?_, micLambda_abs_le_two,
    fun x => ⟨?_, ?_⟩, fun x hx => micLambda_const_of_two_le hx,
    fun x hx => micLambda_const_of_le_neg_two hx⟩
  · rw [micLambda_deriv]; exact micPhi_eq_one hx
  · rw [micLambda_deriv]; exact micPhi_nonneg x
  · rw [micLambda_deriv]; exact micPhi_le_one x

end RieszChaos.ProofsB
