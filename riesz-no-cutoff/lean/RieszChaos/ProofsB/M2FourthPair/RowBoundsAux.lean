module

public import RieszChaos.ProofsB.M2FourthPair.RowBoundsCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped Topology ENNReal NNReal BigOperators

namespace RieszChaos.ProofsB.M2PairFourth

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3 RieszChaos.ProofsB.E4Inc RieszChaos.ProofsB.SoftGrad

lemma rowL2_le_of_abs_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Q : Phase → Phase → ℝ} (hQm : Measurable (Function.uncurry Q))
    {C : ℝ} (hC0 : 0 ≤ C) (hQb : ∀ z z', |Q z z'| ≤ C) (z : Phase) :
    rowL2 μ Q z ≤ C := by
  have hslice : Measurable (fun z' : Phase => (Q z z') ^ 2) :=
    ((hQm.comp ((measurable_const : Measurable fun _ : Phase => z).prodMk measurable_id)).pow_const 2)
  have hint : Integrable (fun z' : Phase => (Q z z') ^ 2) μ := by
    refine integrable_of_bounded_prob (C := C ^ 2) hslice (by positivity) (fun z' => ?_)
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hQb z z') 2
  have hsq : ∫ z' : Phase, (Q z z') ^ 2 ∂μ ≤ C ^ 2 := by
    calc ∫ z' : Phase, (Q z z') ^ 2 ∂μ
        ≤ ∫ _z' : Phase, C ^ 2 ∂μ := by
          refine integral_mono hint (integrable_const (C ^ 2)) (fun z' => ?_)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hQb z z') 2
      _ = C ^ 2 := by simp [integral_const, probReal_univ]
  calc rowL2 μ Q z = Real.sqrt (∫ z' : Phase, (Q z z') ^ 2 ∂μ) := rfl
    _ ≤ Real.sqrt (C ^ 2) := Real.sqrt_le_sqrt hsq
    _ = C := Real.sqrt_sq hC0

/-- Real column-`L¹` bound from an `ENNReal`-valued lintegral bound. -/
lemma real_integral_abs_col_le_of_lintegral {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Q : Phase → Phase → ℝ} (hQm : Measurable (Function.uncurry Q)) {C : ℝ} (hC0 : 0 ≤ C)
    (hcol : ∀ z' : Phase,
      (∫⁻ w : Phase, ENNReal.ofReal |Q w z'| ∂μ) ≤ ENNReal.ofReal C) :
    ∀ z' : Phase, ∫ w : Phase, |Q w z'| ∂μ ≤ C := by
  intro z'
  have hslice : Measurable (fun w : Phase => Q w z') :=
    hQm.comp (measurable_id.prodMk
      ((measurable_const : Measurable fun _ : Phase => z')))
  have hintQ : Integrable (fun w : Phase => Q w z') μ :=
    integrable_of_lintegral_ofReal_le hslice hC0 (hcol z')
  have hint : Integrable (fun w : Phase => |Q w z'|) μ := hintQ.abs
  have hof : ENNReal.ofReal (∫ w : Phase, |Q w z'| ∂μ) =
      ∫⁻ w : Phase, ENNReal.ofReal |Q w z'| ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun w => abs_nonneg _)
  have h := hcol z'
  rw [← hof] at h
  exact (ENNReal.ofReal_le_ofReal_iff hC0).mp h

/-- Real row-`L¹` bound from an `ENNReal`-valued lintegral bound. -/
lemma real_integral_abs_row_le_of_lintegral {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Q : Phase → Phase → ℝ} (hQm : Measurable (Function.uncurry Q)) {C : ℝ} (hC0 : 0 ≤ C)
    (hrow : ∀ z : Phase,
      (∫⁻ z' : Phase, ENNReal.ofReal |Q z z'| ∂μ) ≤ ENNReal.ofReal C) :
    ∀ z : Phase, ∫ z' : Phase, |Q z z'| ∂μ ≤ C := by
  intro z
  have hslice : Measurable (fun z' : Phase => Q z z') :=
    hQm.comp ((measurable_const : Measurable fun _ : Phase => z).prodMk measurable_id)
  have hintQ : Integrable (fun z' : Phase => Q z z') μ :=
    integrable_of_lintegral_ofReal_le hslice hC0 (hrow z)
  have hint : Integrable (fun z' : Phase => |Q z z'|) μ := hintQ.abs
  have hof : ENNReal.ofReal (∫ z' : Phase, |Q z z'| ∂μ) =
      ∫⁻ z' : Phase, ENNReal.ofReal |Q z z'| ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun w => abs_nonneg _)
  have h := hrow z
  rw [← hof] at h
  exact (ENNReal.ofReal_le_ofReal_iff hC0).mp h

/-- `L²` Minkowski inequality for the square root of the integral of a sum of
two bounded measurable functions on a probability space. -/
lemma sqrt_integral_add_sq_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {f g : Phase → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    {MF MG : ℝ} (hMF0 : 0 ≤ MF) (hMG0 : 0 ≤ MG)
    (hfb : ∀ x, |f x| ≤ MF) (hgb : ∀ x, |g x| ≤ MG) :
    Real.sqrt (∫ x : Phase, (f x + g x) ^ 2 ∂μ) ≤
      Real.sqrt (∫ x : Phase, (f x) ^ 2 ∂μ) + Real.sqrt (∫ x : Phase, (g x) ^ 2 ∂μ) := by
  have hf2_int : Integrable (fun x : Phase => (f x) ^ 2) μ := by
    refine integrable_of_bounded_prob (C := MF ^ 2) (hfm.pow_const 2) (by positivity)
      (fun x => ?_)
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hfb x) 2
  have hg2_int : Integrable (fun x : Phase => (g x) ^ 2) μ := by
    refine integrable_of_bounded_prob (C := MG ^ 2) (hgm.pow_const 2) (by positivity)
      (fun x => ?_)
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hgb x) 2
  have hfg_int : Integrable (fun x : Phase => f x * g x) μ := by
    refine integrable_of_bounded_prob (C := MF * MG) (hfm.mul hgm) (by positivity)
      (fun x => ?_)
    rw [abs_mul]
    exact mul_le_mul (hfb x) (hgb x) (abs_nonneg _) hMF0
  have hsum_int : Integrable (fun x : Phase => (f x + g x) ^ 2) μ := by
    refine integrable_of_bounded_prob (C := (MF + MG) ^ 2)
      ((hfm.add hgm).pow_const 2) (by positivity) (fun x => ?_)
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have hb : |f x + g x| ≤ MF + MG := by
      calc |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
        _ ≤ MF + MG := add_le_add (hfb x) (hgb x)
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hCS := real_abs_integral_mul_le_gen (μ := μ) (f := f) (g := g)
    hfm.aemeasurable hgm.aemeasurable hf2_int hg2_int
  set A : ℝ := ∫ x : Phase, (f x) ^ 2 ∂μ
  set B : ℝ := ∫ x : Phase, (g x) ^ 2 ∂μ
  have hA0 : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun x => sq_nonneg _
  have hfg_le : ∫ x : Phase, f x * g x ∂μ ≤ Real.sqrt A * Real.sqrt B := by
    calc ∫ x : Phase, f x * g x ∂μ ≤ |∫ x : Phase, f x * g x ∂μ| := le_abs_self _
      _ ≤ Real.sqrt A * Real.sqrt B := hCS
  have hsqeq : ∫ x : Phase, (f x + g x) ^ 2 ∂μ =
      A + 2 * (∫ x : Phase, f x * g x ∂μ) + B := by
    let F1 : Phase → ℝ := fun x => (f x) ^ 2
    let F2 : Phase → ℝ := fun x => 2 * (f x * g x)
    let F3 : Phase → ℝ := fun x => (g x) ^ 2
    have hF1 : Integrable F1 μ := hf2_int
    have hF2 : Integrable F2 μ := by
      simpa [F2] using (hfg_int.const_mul (2 : ℝ))
    have hF3 : Integrable F3 μ := hg2_int
    have hcongr : (fun x : Phase => (f x + g x) ^ 2) =
        fun x => F1 x + F2 x + F3 x := by
      funext x; dsimp [F1, F2, F3]; ring
    rw [hcongr]
    change ∫ x : Phase, (F1 + F2) x + F3 x ∂μ =
      (∫ x : Phase, F1 x ∂μ) + 2 * (∫ x : Phase, f x * g x ∂μ) +
        (∫ x : Phase, F3 x ∂μ)
    rw [integral_add (hF1.add hF2) hF3]
    change (∫ x : Phase, (F1 + F2) x ∂μ) + ∫ x : Phase, F3 x ∂μ =
      (∫ x : Phase, F1 x ∂μ) + 2 * (∫ x : Phase, f x * g x ∂μ) +
        (∫ x : Phase, F3 x ∂μ)
    simp only [Pi.add_apply]
    rw [integral_add hF1 hF2]
    have hF2int : ∫ x : Phase, F2 x ∂μ = 2 * ∫ x : Phase, f x * g x ∂μ := by
      simpa [F2] using (integral_const_mul (2 : ℝ) (fun x : Phase => f x * g x))
    rw [hF2int]
  have hsq_le : ∫ x : Phase, (f x + g x) ^ 2 ∂μ ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
    rw [hsqeq]
    have hsqrtA : (Real.sqrt A) ^ 2 = A := Real.sq_sqrt hA0
    have hsqrtB : (Real.sqrt B) ^ 2 = B := Real.sq_sqrt hB0
    nlinarith [hfg_le, hA0, hB0, hsqrtA, hsqrtB, Real.sqrt_nonneg A, Real.sqrt_nonneg B,
      sq_nonneg (Real.sqrt A - Real.sqrt B)]
  calc Real.sqrt (∫ x : Phase, (f x + g x) ^ 2 ∂μ)
      ≤ Real.sqrt ((Real.sqrt A + Real.sqrt B) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt A + Real.sqrt B := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end RieszChaos.ProofsB.M2PairFourth
