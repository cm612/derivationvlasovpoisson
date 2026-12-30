module

public import RieszChaos.ProofsB.SoftReverse.Sde7M4a
public import RieszChaos.ProofsB.SoftReverse.SdxL2

/-! # M4b: symmetry, centring and generic iterated-integral helpers for `sdeTQ` (prefix `sde7_`) -/

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped InnerProductSpace RealInnerProductSpace ENNReal

namespace RieszChaos.ProofsB

/-- A bounded integrand has integral bounded by the same constant (probability measure). -/
lemma sde7_abs_int_le {μ : Measure Phase} [IsProbabilityMeasure μ] {f : Phase → ℝ} {M : ℝ}
    (hf : ∀ w, |f w| ≤ M) : |∫ w, f w ∂μ| ≤ M :=
  abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg (ae_of_all _ fun w => abs_nonneg _)
    (integrable_const M) (ae_of_all _ hf)).trans (by simp))

/-- Measurability of a parametric integral in the outer pair variable. -/
lemma sde7_pm {μ : Measure Phase} [SFinite μ] {G : (Phase × Phase) × Phase → ℝ}
    (hG : Measurable G) : Measurable (fun p : Phase × Phase => ∫ w, G (p, w) ∂μ) :=
  (hG.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

/-- Integrability of a bounded measurable slice `z' ↦ X z z'`. -/
lemma sde7_slice_int {μ : Measure Phase} [IsProbabilityMeasure μ] {X : Phase → Phase → ℝ}
    (hXm : Measurable (fun p : Phase × Phase => X p.1 p.2)) {M : ℝ}
    (hXb : ∀ z z', |X z z'| ≤ M) (z : Phase) : Integrable (fun z' => X z z') μ :=
  sde5_integrable_of_bdd (hXm.comp (measurable_const.prodMk measurable_id)) (hXb z)

/-- Integrability of the iterated integral `z ↦ ∫ X z z'`. -/
lemma sde7_outer_int {μ : Measure Phase} [IsProbabilityMeasure μ] {X : Phase → Phase → ℝ}
    (hXm : Measurable (fun p : Phase × Phase => X p.1 p.2)) {M : ℝ}
    (hXb : ∀ z z', |X z z'| ≤ M) : Integrable (fun z => ∫ z', X z z' ∂μ) μ :=
  Integrable.mono' (integrable_const M) (sde7_meas_int hXm).aestronglyMeasurable
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      exact sde7_abs_int_le (fun z' => hXb z z'))

/-- Additivity of iterated integrals of bounded measurable kernels. -/
lemma sde7_dbl_add {μ : Measure Phase} [IsProbabilityMeasure μ] {X Y : Phase → Phase → ℝ}
    (hXm : Measurable (fun p : Phase × Phase => X p.1 p.2))
    (hYm : Measurable (fun p : Phase × Phase => Y p.1 p.2)) {MX MY : ℝ}
    (hXb : ∀ z z', |X z z'| ≤ MX) (hYb : ∀ z z', |Y z z'| ≤ MY) :
    ∫ z, ∫ z', (X z z' + Y z z') ∂μ ∂μ = ∫ z, ∫ z', X z z' ∂μ ∂μ + ∫ z, ∫ z', Y z z' ∂μ ∂μ := by
  have h1 : ∀ z, ∫ z', (X z z' + Y z z') ∂μ = ∫ z', X z z' ∂μ + ∫ z', Y z z' ∂μ :=
    fun z => integral_add (sde7_slice_int hXm hXb z) (sde7_slice_int hYm hYb z)
  simp only [h1]
  exact integral_add (sde7_outer_int hXm hXb) (sde7_outer_int hYm hYb)

/-- Fubini swap for the transposed iterated integral of a bounded measurable kernel. -/
lemma sde7_swap {μ : Measure Phase} [IsProbabilityMeasure μ] {f : Phase → Phase → ℝ}
    (hfm : Measurable (fun p : Phase × Phase => f p.1 p.2)) {M : ℝ}
    (hfb : ∀ z z', |f z z'| ≤ M) :
    ∫ z, ∫ z', f z' z ∂μ ∂μ = ∫ z, ∫ z', f z z' ∂μ ∂μ := by
  have hint : Integrable (Function.uncurry fun x y => f y x) (μ.prod μ) :=
    sde5_integrable_of_bdd (hfm.comp measurable_swap) (fun p => hfb p.2 p.1)
  exact integral_integral_swap hint

/-- Symmetry of the pair kernel `T(z,z') = ∫ (W(w,z) Q(w,z') + Q(z,w) W(w,z')) dμ(w)`
under a symmetric `Q`. -/
lemma sde7_tq_symm {μ : Measure Phase} {W Q : Phase → Phase → ℝ}
    (hQs : ∀ a b, Q a b = Q b a) (z z' : Phase) :
    ∫ w, (W w z * Q w z' + Q z w * W w z') ∂μ = ∫ w, (W w z' * Q w z + Q z' w * W w z) ∂μ := by
  apply integral_congr_ae
  exact ae_of_all _ fun w => by
    dsimp only
    rw [hQs w z, hQs z' w]
    ring

/-- Centring of the pair kernel in its second mark, from the centring of `Q` and `W`. -/
lemma sde7_tq_centre {μ : Measure Phase} [IsProbabilityMeasure μ] {W Q : Phase → Phase → ℝ}
    (hWm : Measurable (fun p : Phase × Phase => W p.1 p.2)) {MW : ℝ}
    (hWb : ∀ a b, |W a b| ≤ MW)
    (hQm : Measurable (fun p : Phase × Phase => Q p.1 p.2)) {MQ : ℝ}
    (hQb : ∀ a b, |Q a b| ≤ MQ)
    (hWc : ∀ a, ∫ b, W a b ∂μ = 0) (hQc : ∀ a, ∫ b, Q a b ∂μ = 0) (z : Phase) :
    ∫ z', ∫ w, (W w z * Q w z' + Q z w * W w z') ∂μ ∂μ = 0 := by
  have hA : Measurable (fun p : Phase × Phase => W p.2 z) :=
    hWm.comp (measurable_snd.prodMk measurable_const)
  have hB : Measurable (fun p : Phase × Phase => Q p.2 p.1) :=
    hQm.comp (measurable_snd.prodMk measurable_fst)
  have hC : Measurable (fun p : Phase × Phase => Q z p.2) :=
    hQm.comp (measurable_const.prodMk measurable_snd)
  have hD : Measurable (fun p : Phase × Phase => W p.2 p.1) :=
    hWm.comp (measurable_snd.prodMk measurable_fst)
  have hmeas : Measurable (Function.uncurry fun z' w => W w z * Q w z' + Q z w * W w z') :=
    (hA.mul hB).add (hC.mul hD)
  have hint : Integrable (Function.uncurry fun z' w => W w z * Q w z' + Q z w * W w z')
      (μ.prod μ) := by
    refine sde5_integrable_of_bdd hmeas (M := MW * MQ + MQ * MW) (fun p => ?_)
    have h1 : |W p.2 z * Q p.2 p.1| ≤ MW * MQ := by
      rw [abs_mul]
      exact mul_le_mul (hWb p.2 z) (hQb p.2 p.1) (abs_nonneg _) ((abs_nonneg _).trans (hWb p.2 z))
    have h2 : |Q z p.2 * W p.2 p.1| ≤ MQ * MW := by
      rw [abs_mul]
      exact mul_le_mul (hQb z p.2) (hWb p.2 p.1) (abs_nonneg _) ((abs_nonneg _).trans (hQb z p.2))
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  refine (integral_integral_swap hint).trans ?_
  have iA : ∀ w, Integrable (fun z' => W w z * Q w z') μ := fun w =>
    sde5_integrable_of_bdd ((hQm.comp (measurable_const.prodMk measurable_id)).const_mul (W w z))
      (M := MW * MQ) (fun z' => by
        rw [abs_mul]
        exact mul_le_mul (hWb w z) (hQb w z') (abs_nonneg _) ((abs_nonneg _).trans (hWb w z)))
  have iB : ∀ w, Integrable (fun z' => Q z w * W w z') μ := fun w =>
    sde5_integrable_of_bdd ((hWm.comp (measurable_const.prodMk measurable_id)).const_mul (Q z w))
      (M := MQ * MW) (fun z' => by
        rw [abs_mul]
        exact mul_le_mul (hQb z w) (hWb w z') (abs_nonneg _) ((abs_nonneg _).trans (hQb z w)))
  have hin : ∀ w, ∫ z', (W w z * Q w z' + Q z w * W w z') ∂μ
      = W w z * ∫ z', Q w z' ∂μ + Q z w * ∫ z', W w z' ∂μ := by
    intro w
    rw [integral_add (iA w) (iB w), integral_const_mul, integral_const_mul]
  simp only [hin, hQc, hWc, mul_zero, zero_mul, add_zero, integral_zero]

end RieszChaos.ProofsB
