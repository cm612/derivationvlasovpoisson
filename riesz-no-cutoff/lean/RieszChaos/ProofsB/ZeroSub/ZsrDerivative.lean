module

public import RieszChaos.Proofs.KernelP11

/-! # Weighted first derivatives of the backward kernel -/
@[expose] public section

open MeasureTheory Filter Set
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

/-- The first phase derivative uses one weight per endpoint. The uniform
bounds needed to justify differentiation may be supplied separately. -/
theorem zsr_fderiv_composed_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {h : Phase × Phase → ℝ} (hh : ContDiff ℝ 1 h) {w : Phase → ℝ}
    (hw : Integrable (fun z => w z ^ 2) μ) (hw0 : ∀ z, 0 ≤ w z)
    {B C B₀ C₀ : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hB₀ : 0 ≤ B₀) (hC₀ : 0 ≤ C₀)
    (hv₀ : ∀ x, |h x| ≤ B₀) (hd₀ : ∀ x, ‖fderiv ℝ h x‖ ≤ C₀)
    (hv : ∀ x, |h x| ≤ B * w x.1 * w x.2)
    (hd : ∀ x, ‖fderiv ℝ h x‖ ≤ C * w x.1 * w x.2)
    (x : Phase × Phase) :
    ‖fderiv ℝ (fun p : Phase × Phase => -(h p + h (p.2, p.1)
      + ∫ z, h (z, p.1) * h (z, p.2) ∂μ)) x‖ ≤
        (2 * C + 2 * B * C * ∫ z, w z ^ 2 ∂μ) * w x.1 * w x.2 := by
  have hA : HasFDerivAt h (fderiv ℝ h x) x := ((hh.differentiable one_ne_zero) x).hasFDerivAt
  have hS : HasFDerivAt (fun p : Phase × Phase => h (p.2, p.1))
      ((fderiv ℝ h (x.2, x.1)).comp kp11Sw) x :=
    ((hh.differentiable one_ne_zero (x.2, x.1)).hasFDerivAt).comp x
      (hasFDerivAt_snd.prodMk hasFDerivAt_fst)
  have hJ := kp11_J_hasFDerivAt (μ := μ) hh hB₀ hC₀ hv₀ hd₀ x
  have H : HasFDerivAt (fun p : Phase × Phase => -(h p + h (p.2, p.1)
      + ∫ z, h (z, p.1) * h (z, p.2) ∂μ))
      (-(fderiv ℝ h x + (fderiv ℝ h (x.2, x.1)).comp kp11Sw + ∫ z, kp11D h z x ∂μ)) x :=
    ((hA.add hS).add hJ).neg
  rw [H.fderiv, norm_neg]
  have hSd := kp11_comp_le kp11_Sw_norm _ (mul_nonneg (mul_nonneg hC (hw0 x.2)) (hw0 x.1))
    (hd (x.2, x.1))
  let c := 2 * B * C * w x.1 * w x.2
  have hdom : ∀ᵐ z ∂μ, ‖kp11D h z x‖ ≤ c * w z ^ 2 := by
    refine ae_of_all _ fun z => ?_
    unfold kp11D
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := kp11_comp_le kp11_A2_norm _
      (mul_nonneg (mul_nonneg hC (hw0 z)) (hw0 x.2)) (hd (z, x.2))
    have h2 := kp11_comp_le kp11_A1_norm _
      (mul_nonneg (mul_nonneg hC (hw0 z)) (hw0 x.1)) (hd (z, x.1))
    calc
      _ ≤ (B * w z * w x.1) * (C * w z * w x.2) +
          (B * w z * w x.2) * (C * w z * w x.1) :=
        add_le_add
          (mul_le_mul (hv (z, x.1)) h1 (norm_nonneg _)
            (mul_nonneg (mul_nonneg hB (hw0 z)) (hw0 x.1)))
          (mul_le_mul (hv (z, x.2)) h2 (norm_nonneg _)
            (mul_nonneg (mul_nonneg hB (hw0 z)) (hw0 x.2)))
      _ = _ := by dsimp [c]; ring
  have hI := norm_integral_le_of_norm_le (hw.const_mul c) hdom
  rw [integral_const_mul] at hI
  calc
    _ ≤ (‖fderiv ℝ h x‖ + ‖(fderiv ℝ h (x.2, x.1)).comp kp11Sw‖) +
        ‖∫ z, kp11D h z x ∂μ‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (C * w x.1 * w x.2 + C * w x.2 * w x.1) + c * ∫ z, w z ^ 2 ∂μ :=
      add_le_add (add_le_add (hd x) hSd) hI
    _ = _ := by dsimp [c]; ring

/-- Bound the first derivative of the Dyson correction using the
pointwise weighted kernel jet and the corresponding Duhamel term. -/
theorem zsr_fderiv_kpC_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : ℝ → Phase → Phase → ℝ} (hK : GlobalKernel μ K)
    {G : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hGc : Continuous G) {M : ℝ} (hM : ∀ r, ‖G r‖ ≤ M)
    {w : Phase → ℝ} (hw : ∀ z, 0 ≤ w z) {A B L : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hD : ∀ r (x : Phase × Phase),
      ‖fderiv ℝ (fun y : Phase × Phase => K r y.1 y.2) x‖ ≤ A * w x.1 * w x.2)
    (hBv : ∀ r r' (x : Phase × Phase), |r - r'| ≤ L →
      ‖kpBd hK G r r' x‖ ≤ B * w x.1 * w x.2)
    {s t : ℝ} (hst : |t - s| ≤ L) (x : Phase × Phase) :
    ‖fderiv ℝ (fun y : Phase × Phase => kpC hK G t s y.1 y.2) x‖ ≤
      (A * L + B * L ^ 2) * w x.1 * w x.2 := by
  have hFK : Continuous (fun q : (Phase × Phase) × ℝ => K q.2 q.1.1 q.1.2) :=
    hK.cont.comp (f := fun q : (Phase × Phase) × ℝ => (q.2, q.1)) (by fun_prop)
  have hdiffK (r : ℝ) (y : Phase × Phase) :
      DifferentiableAt ℝ (fun z : Phase × Phase => K r z.1 z.2) y :=
    (hK.diff r).differentiable one_ne_zero y
  have hDK : Continuous (fun q : (Phase × Phase) × ℝ =>
      fderiv ℝ (fun y : Phase × Phase => K q.2 y.1 y.2) q.1) :=
    hK.dcont.comp (f := fun q : (Phase × Phase) × ℝ => (q.2, q.1)) (by fun_prop)
  have hder : HasFDerivAt (fun y => kpC hK G t s y.1 y.2)
      (-(∫ r in s..t, fderiv ℝ (fun y : Phase × Phase => K r y.1 y.2) x)
        + ∫ r in s..t, ∫ r' in s..r, kpBd hK G r r' x) x := by
    have h1 := (kp8_fderiv_intv hFK hdiffK hDK s t x).neg
    have h2 := kp8_fderiv_intv (F := fun (y : Phase × Phase) (r : ℝ) => kpG hK G s r y)
      (kpG_cont hK hGc hM s) (fun r x => (kpG_fderiv hK hGc hM s r x).differentiableAt)
      (kpG_hD hK hGc hM s) s t x
    have e : (∫ r in s..t, fderiv ℝ (fun y => kpG hK G s r y) x)
        = ∫ r in s..t, ∫ r' in s..r, kpBd hK G r r' x :=
      intervalIntegral.integral_congr fun r _ => (kpG_fderiv hK hGc hM s r x).fderiv
    rw [e] at h2
    exact h1.add h2
  let a := A * w x.1 * w x.2
  let b := B * w x.1 * w x.2
  have ha : 0 ≤ a := mul_nonneg (mul_nonneg hA (hw x.1)) (hw x.2)
  have hb : 0 ≤ b := mul_nonneg (mul_nonneg hB (hw x.1)) (hw x.2)
  have h1 : ‖∫ r in s..t, fderiv ℝ (fun y : Phase × Phase => K r y.1 y.2) x‖ ≤ a * L :=
    (intervalIntegral.norm_integral_le_of_norm_le_const (fun r _ => hD r x)).trans
      (mul_le_mul_of_nonneg_left hst ha)
  have h2 : ‖∫ r in s..t, ∫ r' in s..r, kpBd hK G r r' x‖ ≤ b * L * L := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := b * L) ?_).trans
      (mul_le_mul_of_nonneg_left hst (mul_nonneg hb hL))
    intro r hr
    have hr' := uIoc_subset_uIcc hr
    have hrs := (kp9_abs_sub_uIcc hr' left_mem_uIcc).trans hst
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := b) ?_).trans
      (mul_le_mul_of_nonneg_left hrs hb)
    intro q hq
    have hq' := uIcc_subset_uIcc left_mem_uIcc hr' (uIoc_subset_uIcc hq)
    exact hBv r q x ((kp9_abs_sub_uIcc hr' hq').trans hst)
  rw [hder.fderiv]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  calc
    _ ≤ a * L + b * L * L := add_le_add h1 h2
    _ = _ := by dsimp [a, b]; ring

#print axioms zsr_fderiv_composed_le
#print axioms zsr_fderiv_kpC_le

end RieszChaos.ProofsB
