module
public import ChaosF.Section4.Proofs.TrpCen

/-! # `triple_sum_test`, deterministic column and variance bounds: helpers for `ctr_det` (prefix `ctrB_`) -/

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

section Helpers

variable {N : ℕ}
variable {μ : Measure Phase} [IsProbabilityMeasure μ] {ν : Measure ℝ} [IsFiniteMeasure ν]
  {M : ℝ → Phase → Phase → (Pos →L[ℝ] ℝ)} {MB : ℝ}

theorem ctrB_int_bdd {f : Phase → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ w, |f w| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hC w)

theorem ctrB_norm_meas (hM : Measurable fun x : ℝ × Phase × Phase => M x.1 x.2.1 x.2.2) (z : Phase) :
    Measurable fun x : ℝ × Phase => ‖M x.1 z x.2‖ :=
  hM.norm.comp (show Measurable fun x : ℝ × Phase => (x.1, z, x.2) by fun_prop)

theorem ctrB_norm_int (hM : Measurable fun x : ℝ × Phase × Phase => M x.1 x.2.1 x.2.2)
    (hb : ∀ t z w, ‖M t z w‖ ≤ MB) (z w : Phase) : Integrable (fun t => ‖M t z w‖) ν := by
  have h1 : Measurable fun t : ℝ => ‖M t z w‖ :=
    hM.norm.comp (show Measurable fun t : ℝ => (t, z, w) by fun_prop)
  exact Integrable.of_bound h1.aestronglyMeasurable MB
    (ae_of_all _ fun t => by rw [norm_norm]; exact hb t z w)

theorem ctrB_G_meas (hM : Measurable fun x : ℝ × Phase × Phase => M x.1 x.2.1 x.2.2) (z : Phase) :
    Measurable fun t => ∫ w, ‖M t z w‖ ∂μ :=
  ((ctrB_norm_meas hM z).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

theorem ctrB_G_int (hM : Measurable fun x : ℝ × Phase × Phase => M x.1 x.2.1 x.2.2)
    (hb : ∀ t z w, ‖M t z w‖ ≤ MB) (z : Phase) : Integrable (fun t => ∫ w, ‖M t z w‖ ∂μ) ν := by
  refine Integrable.of_bound (ctrB_G_meas hM z).aestronglyMeasurable MB (ae_of_all _ fun t => ?_)
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun w => ‖M t z w‖) (C := MB)
    (ae_of_all _ fun w => by rw [norm_norm]; exact hb t z w)
  rw [Real.norm_of_nonneg (integral_nonneg fun w => norm_nonneg _), probReal_univ, mul_one] at h
  rw [Real.norm_of_nonneg (integral_nonneg fun w => norm_nonneg _)]
  exact h

theorem ctrB_V_meas (hM : Measurable fun x : ℝ × Phase × Phase => M x.1 x.2.1 x.2.2) (h : ℝ) (z : Phase) :
    Measurable fun w => h * ∫ t, ‖M t z w‖ ∂ν := by
  have h1 : Measurable fun y : Phase × ℝ => ‖M y.2 z y.1‖ :=
    (ctrB_norm_meas hM z).comp measurable_swap
  exact measurable_const.mul (h1.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

theorem ctrB_abs_int_le (f : ℝ → ℝ) {C : ℝ} (hf : ∀ t, |f t| ≤ C) :
    |∫ t, f t ∂ν| ≤ C * ν.real Set.univ := by
  have h := norm_integral_le_of_norm_le_const (μ := ν) (f := f) (C := C)
    (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact hf t)
  rwa [Real.norm_eq_abs] at h

theorem ctrB_V_bound (hb : ∀ t z w, ‖M t z w‖ ≤ MB) (h : ℝ) (z w : Phase) :
    |h * ∫ t, ‖M t z w‖ ∂ν| ≤ |h| * (MB * ν.real Set.univ) := by
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left (ctrB_abs_int_le _ fun t => ?_) (abs_nonneg _)
  rw [abs_norm]; exact hb t z w

theorem ctrB_V_nonneg (h : ℝ) (hh : 0 ≤ h) (z w : Phase) :
    0 ≤ h * ∫ t, ‖M t z w‖ ∂ν :=
  mul_nonneg hh (integral_nonneg fun t => norm_nonneg _)

theorem ctrB_Vp_meas (hM : Measurable fun x : ℝ × Phase × Phase => M x.1 x.2.1 x.2.2) (h : ℝ) (z : Phase) :
    Measurable fun w => h * ∫ t, ‖M t z w - trpD μ M t z‖ ∂ν := by
  have hnm : Measurable fun y : Phase × ℝ => ‖M y.2 z y.1 - trpD μ M y.2 z‖ := by
    have h1 : Measurable fun y : Phase × ℝ => M y.2 z y.1 :=
      hM.comp (show Measurable fun y : Phase × ℝ => (y.2, z, y.1) by fun_prop)
    have h2 : Measurable fun y : Phase × ℝ => trpD μ M y.2 z :=
      (trpD_meas hM).comp (show Measurable fun y : Phase × ℝ => (y.2, z) by fun_prop)
    exact (h1.sub h2).norm
  exact measurable_const.mul (hnm.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable

theorem ctrB_Vp_bound (hb : ∀ t z w, ‖M t z w‖ ≤ MB) (h : ℝ) (z w : Phase) :
    |h * ∫ t, ‖M t z w - trpD μ M t z‖ ∂ν| ≤ |h| * (2 * MB * ν.real Set.univ) := by
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left (ctrB_abs_int_le _ fun t => ?_) (abs_nonneg _)
  rw [abs_norm]
  exact (norm_sub_le _ _).trans (by linarith [hb t z w, trpD_bound (μ := μ) hb t z])

theorem ctrB_Vp_nonneg (h : ℝ) (hh : 0 ≤ h) (z w : Phase) :
    0 ≤ h * ∫ t, ‖M t z w - trpD μ M t z‖ ∂ν :=
  mul_nonneg hh (integral_nonneg fun t => norm_nonneg _)

/-- The centred kernel is bounded by the uncentred one plus the mean `D₁`. -/
theorem ctrB_cen_le (hM : Measurable fun x : ℝ × Phase × Phase => M x.1 x.2.1 x.2.2)
    (hb : ∀ t z w, ‖M t z w‖ ≤ MB) (h : ℝ) (hh : 0 ≤ h) (D₁ : ℝ)
    (hD : ∀ z, h * ∫ t, (∫ w, ‖M t z w‖ ∂μ) ∂ν ≤ D₁) (z w : Phase) :
    h * ∫ t, ‖M t z w - trpD μ M t z‖ ∂ν ≤ h * ∫ t, ‖M t z w‖ ∂ν + D₁ := by
  have hpt : ∀ t, ‖M t z w - trpD μ M t z‖ ≤ ‖M t z w‖ + ∫ w', ‖M t z w'‖ ∂μ := fun t => by
    have h1 : ‖trpD μ M t z‖ ≤ ∫ w', ‖M t z w'‖ ∂μ := norm_integral_le_integral_norm (μ := μ) (fun w' => M t z w')
    linarith [norm_sub_le (M t z w) (trpD μ M t z)]
  have hI : Integrable (fun t => ‖M t z w‖ + ∫ w', ‖M t z w'‖ ∂μ) ν :=
    (ctrB_norm_int hM hb z w).add (ctrB_G_int hM hb z)
  have hle := integral_mono_of_nonneg (ae_of_all _ fun t => norm_nonneg _) hI (ae_of_all _ hpt)
  rw [integral_add (ctrB_norm_int hM hb z w) (ctrB_G_int hM hb z)] at hle
  have h2 := mul_le_mul_of_nonneg_left hle hh
  rw [mul_add] at h2
  linarith [hD z]

/-- The mean of the uncentred column is bounded by `D₁` (Tonelli). -/
theorem ctrB_int_V_le (hM : Measurable fun x : ℝ × Phase × Phase => M x.1 x.2.1 x.2.2)
    (hb : ∀ t z w, ‖M t z w‖ ≤ MB) (h : ℝ) (D₁ : ℝ)
    (hD : ∀ z, h * ∫ t, (∫ w, ‖M t z w‖ ∂μ) ∂ν ≤ D₁) (z : Phase) :
    ∫ u, h * ∫ t, ‖M t z u‖ ∂ν ∂μ ≤ D₁ := by
  have hF : Integrable (Function.uncurry fun (u : Phase) (t : ℝ) => ‖M t z u‖) (μ.prod ν) :=
    Integrable.of_bound ((ctrB_norm_meas hM z).comp measurable_swap).aestronglyMeasurable MB
      (ae_of_all _ fun p => by show ‖‖M p.2 z p.1‖‖ ≤ MB; rw [norm_norm]; exact hb p.2 z p.1)
  have hswap : ∫ u, ∫ t, ‖M t z u‖ ∂ν ∂μ = ∫ t, ∫ u, ‖M t z u‖ ∂μ ∂ν := integral_integral_swap hF
  rw [integral_const_mul, hswap]
  exact hD z

/-- Gram bound: the product of two centred columns, integrated, is at most the product of the
uncentred ones plus `3 D²`. -/
theorem ctrB_gram (a b V1 V2 : Phase → ℝ) (D : ℝ) (hD0 : 0 ≤ D)
    (ha : ∀ w, 0 ≤ a w) (hb : ∀ w, 0 ≤ b w) (hav : ∀ w, a w ≤ V1 w + D) (hbv : ∀ w, b w ≤ V2 w + D)
    (hV1 : Integrable V1 μ) (hV2 : Integrable V2 μ) (hV12 : Integrable (fun w => V1 w * V2 w) μ)
    (hV1D : ∫ w, V1 w ∂μ ≤ D) (hV2D : ∫ w, V2 w ∂μ ≤ D) :
    ∫ w, a w * b w ∂μ ≤ ∫ w, V1 w * V2 w ∂μ + 3 * D ^ 2 := by
  have j1 : Integrable (fun w => V1 w * V2 w + D * V1 w) μ := hV12.add (hV1.const_mul D)
  have j2 : Integrable (fun w => V1 w * V2 w + D * V1 w + D * V2 w) μ := j1.add (hV2.const_mul D)
  have hR : Integrable (fun w => V1 w * V2 w + D * V1 w + D * V2 w + D ^ 2) μ :=
    j2.add (integrable_const _)
  have h1 : ∫ w, a w * b w ∂μ ≤ ∫ w, (V1 w * V2 w + D * V1 w + D * V2 w + D ^ 2) ∂μ := by
    refine integral_mono_of_nonneg (ae_of_all _ fun w => mul_nonneg (ha w) (hb w)) hR
      (ae_of_all _ fun w => ?_)
    have := mul_le_mul (hav w) (hbv w) (hb w) ((ha w).trans (hav w))
    nlinarith [this]
  have h2 : ∫ w, (V1 w * V2 w + D * V1 w + D * V2 w + D ^ 2) ∂μ
      = ∫ w, V1 w * V2 w ∂μ + D * ∫ w, V1 w ∂μ + D * ∫ w, V2 w ∂μ + D ^ 2 := by
    rw [integral_add j2 (integrable_const _), integral_add j1 (hV2.const_mul D),
      integral_add hV12 (hV1.const_mul D), integral_const_mul, integral_const_mul, integral_const]
    simp
  rw [h2] at h1
  nlinarith [mul_le_mul_of_nonneg_left hV1D hD0, mul_le_mul_of_nonneg_left hV2D hD0]

/-- Expansion of the square of a weighted sum of nonnegative functions. -/
theorem ctrB_quad (A : Finset (Fin N)) (a : Fin N → Phase → ℝ) (s : Fin N → ℝ)
    (ha0 : ∀ i w, 0 ≤ a i w) (hint : ∀ i l, Integrable (fun w => a i w * a l w) μ) :
    ∫ w, (∑ i ∈ A, a i w * s i) ^ 2 ∂μ
      ≤ ∑ i ∈ A, ∑ l ∈ A, (s i ^ 2 + s l ^ 2) / 2 * ∫ w, a i w * a l w ∂μ := by
  have hI : Integrable (fun w => ∑ i ∈ A, ∑ l ∈ A, (s i ^ 2 + s l ^ 2) / 2 * (a i w * a l w)) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => (hint i l).const_mul _
  have hpt : ∀ w, (∑ i ∈ A, a i w * s i) ^ 2
      ≤ ∑ i ∈ A, ∑ l ∈ A, (s i ^ 2 + s l ^ 2) / 2 * (a i w * a l w) := by
    intro w
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => ?_
    have hp := mul_nonneg (ha0 i w) (ha0 l w)
    have hs : s i * s l ≤ (s i ^ 2 + s l ^ 2) / 2 := by nlinarith [sq_nonneg (s i - s l)]
    calc a i w * s i * (a l w * s l) = (a i w * a l w) * (s i * s l) := by ring
      _ ≤ (a i w * a l w) * ((s i ^ 2 + s l ^ 2) / 2) := mul_le_mul_of_nonneg_left hs hp
      _ = (s i ^ 2 + s l ^ 2) / 2 * (a i w * a l w) := by ring
  refine (integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _) hI (ae_of_all _ hpt)).trans_eq ?_
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => (hint i l).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun l _ => (hint i l).const_mul _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul]

/-- Symmetric double sums: the weights `(s_i² + s_l²)/2` turn into the row sums `Σ_i s_i² Σ_l G_il`. -/
theorem ctrB_sym (A : Finset (Fin N)) (G : Fin N → Fin N → ℝ) (hG : ∀ i l, G i l = G l i) (s : Fin N → ℝ) :
    ∑ i ∈ A, ∑ l ∈ A, (s i ^ 2 + s l ^ 2) / 2 * G i l = ∑ i ∈ A, ∑ l ∈ A, s i ^ 2 * G i l := by
  have hY : ∑ i ∈ A, ∑ l ∈ A, s l ^ 2 * G i l = ∑ i ∈ A, ∑ l ∈ A, s i ^ 2 * G i l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hG]
  have e : ∀ i l, (s i ^ 2 + s l ^ 2) / 2 * G i l = (1 / 2) * (s i ^ 2 * G i l) + (1 / 2) * (s l ^ 2 * G i l) :=
    fun i l => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hY]
  ring

end Helpers

end ChaosF.Proofs
