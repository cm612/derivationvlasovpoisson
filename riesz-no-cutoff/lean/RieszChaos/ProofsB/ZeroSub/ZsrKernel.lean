module

public import RieszChaos.Proofs.KernelP11

/-! # Weighted estimates for the Dyson kernel -/

@[expose] public section

open MeasureTheory Set Filter
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {K : ℝ → Phase → Phase → ℝ}

/-- Apply a pointwise product weight to the row and column sections
used to construct the Dyson kernel. -/
theorem zsr_sections_le (hK : GlobalKernel μ K) {w : Phase → ℝ}
    (hw : MemLp w 2 μ) (hw0 : ∀ z, 0 ≤ w z) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ r z y, |K r z y| ≤ A * w z * w y) (r : ℝ) (z : Phase) :
    ‖kpSec hK r z‖ ≤ A * ‖hw.toLp w‖ * w z ∧
      ‖kpSecL hK r z‖ ≤ A * ‖hw.toLp w‖ * w z := by
  have hcoef : 0 ≤ A * w z := mul_nonneg hA (hw0 z)
  have hdom : ∀ᵐ y ∂μ, ((A * w z) • hw.toLp w : Lp ℝ 2 μ) y =
      (A * w z) * w y := by
    filter_upwards [Lp.coeFn_smul (A * w z) (hw.toLp w), hw.coeFn_toLp] with y h1 h2
    rw [h1]
    change (A * w z) * (hw.toLp w) y = _
    rw [h2]
  have hnorm : ‖(A * w z) • hw.toLp w‖ = A * ‖hw.toLp w‖ * w z := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoef]
    ring
  constructor
  · rw [← hnorm]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [kpSec_ae hK r z, hdom] with y hy hd
    rw [hy, hd, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hcoef (hw0 y))]
    exact h r z y
  · rw [← hnorm]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [kpSecL_ae hK r z, hdom] with y hy hd
    rw [hy, hd, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hcoef (hw0 y))]
    exact (h r y z).trans_eq (by ring)

/-- Bound the kernel of the integral correction (U_{t,s}-I) with one
weight at each endpoint. The section bounds and the operator bound may
come from different estimates. -/
theorem zsr_kpC_le (hK : GlobalKernel μ K)
    {G : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {w : Phase → ℝ}
    {A B D L : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hw : ∀ z, 0 ≤ w z)
    (hKval : ∀ r z y, |K r z y| ≤ A * w z * w y)
    (hsec : ∀ r z, ‖kpSec hK r z‖ ≤ B * w z ∧ ‖kpSecL hK r z‖ ≤ B * w z)
    (hU : ∀ r r', |r - r'| ≤ L → ‖pr_U G r r'‖ ≤ D)
    {s t : ℝ} (hst : |t - s| ≤ L) (z y : Phase) :
    |kpC hK G t s z y| ≤ (A * L + B * (D * B) * L ^ 2) * w z * w y := by
  have hz := hw z
  have hy := hw y
  have hfirst : |∫ r in s..t, K r z y| ≤ (A * w z * w y) * L := by
    rw [← Real.norm_eq_abs]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun r _ => by simpa [Real.norm_eq_abs] using hKval r z y)).trans
      (mul_le_mul_of_nonneg_left hst (by positivity))
  let M := B * (D * B) * w z * w y
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hsecond : |∫ r in s..t, ∫ r' in s..r, kpB hK G r r' z y| ≤ M * L * L := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * L) ?_).trans
      (mul_le_mul_of_nonneg_left hst (mul_nonneg hM hL))
    intro r hr
    have hr' := uIoc_subset_uIcc hr
    have hrs : |r - s| ≤ L :=
      (kp9_abs_sub_uIcc hr' left_mem_uIcc).trans hst
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) ?_).trans
      (mul_le_mul_of_nonneg_left hrs hM)
    intro v hv
    have hv' := uIcc_subset_uIcc left_mem_uIcc hr' (uIoc_subset_uIcc hv)
    have hrv := (kp9_abs_sub_uIcc hr' hv').trans hst
    rw [Real.norm_eq_abs]
    unfold kpB
    calc
      _ ≤ ‖kpSec hK r z‖ * ‖pr_U G r v (kpSecL hK v y)‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ (B * w z) * (D * (B * w y)) := by
        apply mul_le_mul (hsec r z).1 _ (norm_nonneg _) (mul_nonneg hB (hw z))
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hU r v hrv) (hsec v y).2 (norm_nonneg _) hD)
      _ = M := by dsimp [M]; ring
  unfold kpC
  calc
    _ ≤ |-(∫ r in s..t, K r z y)| + |∫ r in s..t, ∫ r' in s..r, kpB hK G r r' z y| :=
      abs_add_le _ _
    _ ≤ A * w z * w y * L + M * L * L := by
      rw [abs_neg]
      exact add_le_add hfirst hsecond
    _ = _ := by dsimp [M]; ring

/-- Combine the symmetrised correction and its column composition in the
kernel for (I-U_{t,s}^*U_{t,s}). The column bounds can be uniform in
the cutoff even when the pointwise bound for the symmetrised correction grows. -/
theorem zsr_kp10P_le (hK : GlobalKernel μ K)
    {G : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {w : Phase → ℝ}
    {A B s t : ℝ}
    (hS : ∀ z y, |kpC hK G t s z y + kpC hK G t s y z| ≤ A * w z * w y)
    (hI : ∀ z y, |∫ v, kpC hK G t s v z * kpC hK G t s v y ∂μ| ≤ B * w z * w y)
    (z y : Phase) :
    |kp10P hK G s t z y| ≤ (A + B) * w z * w y := by
  unfold kp10P
  rw [abs_neg]
  calc
    _ ≤ |kpC hK G t s z y + kpC hK G t s y z| +
        |∫ v, kpC hK G t s v z * kpC hK G t s v y ∂μ| := abs_add_le _ _
    _ ≤ A * w z * w y + B * w z * w y := add_le_add (hS z y) (hI z y)
    _ = _ := by ring

/-- A square-integrable weight controls the column composition from a
pointwise bound on the correction kernel. -/
theorem zsr_kpC_columnPairing_le (hK : GlobalKernel μ K)
    {G : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {w : Phase → ℝ} {A s t : ℝ}
    (hw : Integrable (fun z => w z ^ 2) μ) (hw0 : ∀ z, 0 ≤ w z) (hA : 0 ≤ A)
    (h : ∀ z y, |kpC hK G t s z y| ≤ A * w z * w y) (z y : Phase) :
    |∫ v, kpC hK G t s v z * kpC hK G t s v y ∂μ| ≤
      (A ^ 2 * ∫ v, w v ^ 2 ∂μ) * w z * w y := by
  let c := A ^ 2 * w z * w y
  have hdom : ∀ᵐ v ∂μ, ‖kpC hK G t s v z * kpC hK G t s v y‖ ≤ c * w v ^ 2 := by
    refine ae_of_all _ fun v => ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ (A * w v * w z) * (A * w v * w y) :=
        mul_le_mul (h v z) (h v y) (abs_nonneg _) (by
          exact mul_nonneg (mul_nonneg hA (hw0 v)) (hw0 z))
      _ = _ := by dsimp [c]; ring
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ v, c * w v ^ 2 ∂μ := norm_integral_le_of_norm_le (hw.const_mul c) hdom
    _ = _ := by rw [integral_const_mul]; dsimp [c]; ring

#print axioms zsr_kp10P_le
#print axioms zsr_kpC_columnPairing_le
#print axioms zsr_sections_le
#print axioms zsr_kpC_le

end RieszChaos.ProofsB
