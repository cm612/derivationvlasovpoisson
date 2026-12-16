module

public import CoulombCutoff.Short.S2Log.Bounds
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Field versus cutoff field (R4.2.5)

Realises the unnumbered claim R4.2.5 of rev4 §2.1 (node A.S2.5):
`‖E_t - K_ε * ρ_t‖_∞ ≲ ε²`, "by oddness and the Lipschitz bound on `ρ_t`" (the latter from
`eq:bounds`).

Lean form (the bound `ε²`, not `ε`, needs the Lipschitz bound on `ρ_t`, derived here from
`|∇ log f_t| ≤ C` and `f_t ≤ C e^{-c'|v|}`; oddness of `K - K_ε` kills the constant term): for the bundle `VPBounds ω f t c' C` and every `ε ∈ (0, 1]`; the constant depends
only on `ω, c', C`.  The paper's consequence `N ε² ≤ 1` is `exponent`-level arithmetic with
`ε = N^{-51/100}` (A.S2.17), used in `Centred.lean`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set

/-- `v ↦ e^{-c |v|}` is integrable on `ℝ³`. -/
lemma integrable_exp_neg_norm {c : ℝ} (hc : 0 < c) :
    Integrable (fun v : Pos => Real.exp (-(c * ‖v‖))) (volume : Measure Pos) := by
  rw [integrable_fun_norm_addHaar (volume : Measure Pos) (f := fun r => Real.exp (-(c * r)))]
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2) (b := c) (by norm_num) one_pos hc
  simp only [finrank_euclideanSpace_fin]
  refine (this.congr_fun (fun x hx => ?_) measurableSet_Ioi)
  simp [mul_comm]

section
variable {ω c' C : ℝ} {f : ℝ → Phase → ℝ} {t : ℝ}

/-- The constant of `VPBounds` is positive (from `0 < f_t(0) ≤ C`). -/
lemma VPBounds.C_pos (hb : VPBounds ω f t c' C) : 0 < C := by
  have h := hb.decay 0
  have h0 := hb.pos 0
  simp at h
  linarith

/-- `f_t = exp (log f_t)`. -/
lemma VPBounds.f_eq_exp (hb : VPBounds ω f t c' C) (z : Phase) :
    f t z = Real.exp (Real.log (f t z)) := (Real.exp_log (hb.pos z)).symm

/-- `D f_t = f_t D log f_t`. -/
lemma VPBounds.hasFDerivAt_f (hb : VPBounds ω f t c' C) (z : Phase) :
    HasFDerivAt (f t) (f t z • fderiv ℝ (fun z => Real.log (f t z)) z) z := by
  have hd : DifferentiableAt ℝ (fun z => Real.log (f t z)) z :=
    (hb.logContDiff.differentiable (by norm_num)) z
  have := hd.hasFDerivAt.exp
  have e : (fun z => Real.exp (Real.log (f t z))) = f t := by
    funext z; exact (hb.f_eq_exp z).symm
  rw [e, ← hb.f_eq_exp z] at this
  exact this

/-- Lipschitz bound in `x` for fixed `v`: `|f_t(x,v) - f_t(x',v)| ≤ C² e^{-c'|v|} |x - x'|`. -/
lemma VPBounds.f_lipschitz_x (hb : VPBounds ω f t c' C) (v : Pos) (x x' : Pos) :
    |f t (x, v) - f t (x', v)| ≤ C * C * Real.exp (-(c' * ‖v‖)) * ‖x - x'‖ := by
  set g : Pos → ℝ := fun x => f t (x, v) with hg
  have hgd : ∀ y, HasFDerivAt g ((f t (y, v) • fderiv ℝ (fun z => Real.log (f t z)) (y, v)).comp
      (ContinuousLinearMap.inl ℝ Pos Pos)) y := fun y =>
    (hb.hasFDerivAt_f (y, v)).comp y ((hasFDerivAt_id y).prodMk (hasFDerivAt_const v y))
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g) (s := Set.univ)
    (C := C * Real.exp (-(c' * ‖v‖)) * C) (x := x') (y := x)
    (fun y _ => (hgd y).differentiableAt) (fun y _ => by
      rw [(hgd y).fderiv]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have h1 : ‖(f t (y, v) • fderiv ℝ (fun z => Real.log (f t z)) (y, v))‖ ≤
          C * Real.exp (-(c' * ‖v‖)) * C := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hb.pos _)]
        refine mul_le_mul ((hb.decay _).trans (by simp)) (hb.grad_log_le _) (norm_nonneg _) (by
          have := hb.C_pos; positivity)
        |>.trans_eq' rfl
      have h2 : ‖ContinuousLinearMap.inl ℝ Pos Pos‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
        simp
      calc _ ≤ (C * Real.exp (-(c' * ‖v‖)) * C) * 1 := mul_le_mul h1 h2 (norm_nonneg _) (by
            have := hb.C_pos; positivity)
        _ = _ := mul_one _)
    convex_univ (mem_univ _) (mem_univ _)
  rw [← Real.norm_eq_abs]
  calc _ ≤ _ := this
    _ = _ := by ring

/-- `f_t` is continuous. -/
lemma VPBounds.continuous_f (hb : VPBounds ω f t c' C) : Continuous (f t) :=
  continuous_iff_continuousAt.2 fun z => (hb.hasFDerivAt_f z).continuousAt

/-- `f_t` is integrable (as `∫ f_t = 1`). -/
lemma VPBounds.integrable_f (hb : VPBounds ω f t c' C) : Integrable (f t) := by
  by_contra h
  have := hb.integral_eq_one
  rw [integral_undef h] at this
  exact zero_ne_one this

/-- The `v`-slices of `f_t` are integrable. -/
lemma VPBounds.integrable_f_slice (hb : VPBounds ω f t c' C) (hc : 0 < c') (x : Pos) :
    Integrable (fun v : Pos => f t (x, v)) := by
  refine Integrable.mono' ((integrable_exp_neg_norm hc).const_mul C) ?_ ?_
  · exact (hb.continuous_f.comp (Continuous.prodMk_right x)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_pos (hb.pos _)]; exact hb.decay _

/-- `ρ_t` is integrable. -/
lemma VPBounds.integrable_rho (hb : VPBounds ω f t c' C) : Integrable (spatialDensity f t) :=
  hb.integrable_f.integral_prod_left

/-- `ρ_t ≥ 0`. -/
lemma VPBounds.rho_nonneg (hb : VPBounds ω f t c' C) (x : Pos) : 0 ≤ spatialDensity f t x :=
  integral_nonneg fun v => (hb.pos _).le

/-- `ρ_t ≤ C ∫ e^{-c'|v|} dv`. -/
lemma VPBounds.rho_le (hb : VPBounds ω f t c' C) (hc : 0 < c') (x : Pos) :
    spatialDensity f t x ≤ C * ∫ v : Pos, Real.exp (-(c' * ‖v‖)) := by
  rw [← integral_const_mul]
  exact integral_mono (hb.integrable_f_slice hc x) ((integrable_exp_neg_norm hc).const_mul C)
    fun v => hb.decay _

/-- `ρ_t` is Lipschitz with constant `C² ∫ e^{-c'|v|} dv` (from `|∇ log f_t| ≤ C`, `f_t ≤ C e^{-c'|v|}`). -/
lemma VPBounds.rho_lipschitz (hb : VPBounds ω f t c' C) (hc : 0 < c') (x x' : Pos) :
    |spatialDensity f t x - spatialDensity f t x'| ≤
      (C * C * ∫ v : Pos, Real.exp (-(c' * ‖v‖))) * ‖x - x'‖ := by
  unfold spatialDensity
  rw [← integral_sub (hb.integrable_f_slice hc x) (hb.integrable_f_slice hc x'), ← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le
    (((integrable_exp_neg_norm hc).const_mul (C * C * ‖x - x'‖)))
    (Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs]
      have := hb.f_lipschitz_x v x x'
      linarith : ∀ᵐ v ∂(volume : Measure Pos), ‖f t (x, v) - f t (x', v)‖ ≤
        C * C * ‖x - x'‖ * Real.exp (-(c' * ‖v‖)))
  rw [integral_const_mul] at h
  linarith

/-- `ρ_t` is continuous. -/
lemma VPBounds.continuous_rho (hb : VPBounds ω f t c' C) (hc : 0 < c') :
    Continuous (spatialDensity f t) := by
  have : LipschitzWith (Real.toNNReal (C * C * ∫ v : Pos, Real.exp (-(c' * ‖v‖))))
      (spatialDensity f t) := by
    refine LipschitzWith.of_dist_le_mul fun x x' => ?_
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by
      have := hb.C_pos
      have : 0 ≤ ∫ v : Pos, Real.exp (-(c' * ‖v‖)) := integral_nonneg fun _ => (Real.exp_pos _).le
      positivity)]
    exact hb.rho_lipschitz hc x x'
  exact this.continuous
end

/-- `z ↦ |z|⁻¹ 1_{|z|<ε}` is integrable on `ℝ³`. -/
lemma radial_inv_integrable {ε : ℝ} :
    Integrable (fun z : Pos => (Iio ε).indicator (fun r : ℝ => r⁻¹) ‖z‖) (volume : Measure Pos) := by
  rw [integrable_fun_norm_addHaar (volume : Measure Pos)
    (f := (Iio ε).indicator (fun r : ℝ => r⁻¹))]
  simp only [finrank_euclideanSpace_fin]
  have h : IntegrableOn ((Ioo 0 ε).indicator (fun y : ℝ => y)) (Ioi 0) := by
    rw [integrableOn_iff_integrable_of_support_subset]
    · rw [integrable_indicator_iff measurableSet_Ioo]
      exact (continuous_id.integrableOn_Icc (a := 0) (b := ε)).mono_set Ioo_subset_Icc_self
    · intro x hx
      exact (mem_of_indicator_ne_zero hx).1
  refine h.congr_fun (fun y hy => ?_) measurableSet_Ioi
  have hy : 0 < y := hy
  by_cases hyε : y < ε
  · simp [hyε, hy, Set.indicator_of_mem, pow_two]
  · simp [hyε]

/-- `∫_{|z|<ε} |z|⁻¹ dz = 3 |B₁| ε²/2`. -/
lemma radial_inv_integral {ε : ℝ} (hε : 0 < ε) :
    ∫ z : Pos, (Iio ε).indicator (fun r : ℝ => r⁻¹) ‖z‖ =
      3 * (volume : Measure Pos).real (Metric.ball 0 1) * (ε ^ 2 / 2) := by
  rw [integral_fun_norm_addHaar (volume : Measure Pos)]
  simp only [finrank_euclideanSpace_fin]
  have : ∫ y in Ioi (0 : ℝ), y ^ (3 - 1) • (Iio ε).indicator (fun r : ℝ => r⁻¹) y =
      ∫ y in Ioi (0 : ℝ), (Ioo 0 ε).indicator (fun y : ℝ => y) y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy : 0 < y := hy
    by_cases hyε : y < ε
    · simp [hyε, hy, pow_two]
    · simp [hyε]
  rw [this, setIntegral_indicator measurableSet_Ioo]
  have h2 : Ioi (0:ℝ) ∩ Ioo 0 ε = Ioo 0 ε := Set.inter_eq_right.2 fun x hx => hx.1
  have h3 : ∫ x in Ioo (0:ℝ) ε, x = ε ^ 2 / 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hε.le]
    simp
  rw [h2, h3]
  simp [nsmul_eq_mul, smul_eq_mul]
  ring


/-- The defect `K - K_ε` of the cutoff kernel (supported in `B_ε`). -/
noncomputable def kernelDefect (ω ε : ℝ) (z : Pos) : Pos := coulombKernel ω z - maxCutoffKernel ω ε z

/-- The kernel defect vanishes outside `B_ε`. -/
lemma kernelDefect_eq_zero {ω ε : ℝ} {z : Pos} (h : ε ≤ ‖z‖) : kernelDefect ω ε z = 0 := by
  simp [kernelDefect, coulombKernel, maxCutoffKernel, max_eq_left h]

/-- The kernel defect is odd. -/
lemma kernelDefect_odd (ω ε : ℝ) (z : Pos) : kernelDefect ω ε (-z) = - kernelDefect ω ε z := by
  simp [kernelDefect, coulombKernel, maxCutoffKernel, smul_neg]
  abel

/-- `|K - K_ε|(z) ≤ 2 |z|⁻² 1_{|z|<ε}`. -/
lemma kernelDefect_norm_le {ω ε : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hε : 0 < ε) (z : Pos) :
    ‖kernelDefect ω ε z‖ ≤ (Iio ε).indicator (fun r : ℝ => 2 * r⁻¹ ^ 2) ‖z‖ := by
  have hω1 : |ω| = 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    rcases hω with rfl | rfl <;> simp
  by_cases hz : ‖z‖ < ε
  · rw [Set.indicator_of_mem (by exact hz)]
    by_cases h0 : z = 0
    · subst h0; simp [kernelDefect, coulombKernel, maxCutoffKernel]
    have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
    have h1 : ‖coulombKernel ω z‖ = ‖z‖⁻¹ ^ 2 := by
      simp only [coulombKernel, norm_smul, Real.norm_eq_abs, abs_mul, hω1, one_mul, abs_inv,
        abs_pow, abs_norm]
      field_simp
    have h2 : ‖maxCutoffKernel ω ε z‖ ≤ ‖z‖⁻¹ ^ 2 := by
      simp only [maxCutoffKernel, norm_smul, Real.norm_eq_abs, abs_mul, hω1, one_mul, abs_inv,
        abs_pow, max_eq_right hz.le]
      rw [abs_of_pos hε, mul_comm]
      have : ‖z‖ * (ε ^ 3)⁻¹ ≤ ‖z‖⁻¹ ^ 2 := by
        rw [inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : ‖z‖ ^ 3 ≤ ε ^ 3 := pow_le_pow_left₀ hn.le hz.le 3
        nlinarith [this]
      exact this
    calc ‖kernelDefect ω ε z‖ ≤ ‖coulombKernel ω z‖ + ‖maxCutoffKernel ω ε z‖ := norm_sub_le _ _
      _ ≤ _ := by rw [h1]; linarith
  · rw [Set.indicator_of_notMem (by exact hz), kernelDefect_eq_zero (not_lt.1 hz)]
    simp

/-- The kernel defect is measurable. -/
lemma measurable_kernelDefect (ω ε : ℝ) : Measurable (kernelDefect ω ε) := by
  unfold kernelDefect coulombKernel maxCutoffKernel
  fun_prop

/-- `|K_ε| ≤ ε⁻²`. -/
lemma norm_maxCutoffKernel_le {ω ε : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hε : 0 < ε) (z : Pos) :
    ‖maxCutoffKernel ω ε z‖ ≤ (ε ^ 2)⁻¹ := by
  have hω1 : |ω| = 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    rcases hω with rfl | rfl <;> simp
  simp only [maxCutoffKernel, norm_smul, Real.norm_eq_abs, abs_mul, hω1, one_mul, abs_inv, abs_pow]
  have hm : 0 < max ‖z‖ ε := lt_max_of_lt_right hε
  rw [abs_of_pos hm]
  have h1 : ‖z‖ ≤ max ‖z‖ ε := le_max_left _ _
  have h2 : ε ≤ max ‖z‖ ε := le_max_right _ _
  calc (max ‖z‖ ε ^ 3)⁻¹ * ‖z‖ ≤ (max ‖z‖ ε ^ 3)⁻¹ * max ‖z‖ ε :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (max ‖z‖ ε ^ 2)⁻¹ := by field_simp
    _ ≤ (ε ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hε.le h2 2)

/-- `K_ε` is continuous. -/
lemma continuous_maxCutoffKernel_of_pos (ω : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (maxCutoffKernel ω ε) := by
  unfold maxCutoffKernel
  have h : Continuous (fun x : Pos => ω * (max ‖x‖ ε ^ 3)⁻¹) := by
    refine continuous_const.mul (Continuous.inv₀ ?_ fun y => ?_)
    · exact (continuous_norm.max continuous_const).pow 3
    · exact (pow_pos (lt_max_of_lt_right hε) 3).ne'
  exact h.smul continuous_id

/-- The kernel defect is integrable. -/
lemma integrable_kernelDefect {ω ε : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hε : 0 < ε) :
    Integrable (kernelDefect ω ε) (volume : Measure Pos) := by
  have hg : Integrable (fun z : Pos => (Iio ε).indicator (fun r : ℝ => 2 * r⁻¹ ^ 2) ‖z‖)
      (volume : Measure Pos) := by
    rw [integrable_fun_norm_addHaar (volume : Measure Pos)
      (f := (Iio ε).indicator (fun r : ℝ => 2 * r⁻¹ ^ 2))]
    simp only [finrank_euclideanSpace_fin]
    have h : IntegrableOn ((Ioo 0 ε).indicator (fun _ : ℝ => (2 : ℝ))) (Ioi 0) := by
      rw [integrableOn_iff_integrable_of_support_subset]
      · rw [integrable_indicator_iff measurableSet_Ioo]
        exact (continuous_const.integrableOn_Icc (a := 0) (b := ε)).mono_set Ioo_subset_Icc_self
      · intro x hx
        exact (mem_of_indicator_ne_zero hx).1
    refine h.congr_fun (fun y hy => ?_) measurableSet_Ioi
    have hy : 0 < y := hy
    by_cases hyε : y < ε
    · simp [hyε, hy]
      field_simp
    · simp [hyε]
  exact hg.mono' (measurable_kernelDefect ω ε).aestronglyMeasurable
    (Filter.Eventually.of_forall (kernelDefect_norm_le hω hε))

/-- `∫ (K - K_ε) = 0` by oddness. -/
lemma integral_kernelDefect {ω ε : ℝ} : ∫ z, kernelDefect ω ε z = 0 := by
  have h := integral_neg_eq_self (kernelDefect ω ε) (volume : Measure Pos)
  simp only [kernelDefect_odd, integral_neg] at h
  have h2 : (2 : ℝ) • ∫ z, kernelDefect ω ε z = 0 := by
    rw [two_smul]; nth_rw 1 [← h]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- Core estimate (R4.2.5): for `ρ` integrable, continuous, bounded and `L`-Lipschitz,
`|K * ρ - K_ε * ρ| ≤ 3 L |B₁| ε²`, by oddness of `K - K_ε` and `∫_{B_ε} |z|⁻¹ = O(ε²)`. -/
lemma field_sub_cutoff_aux {ω ε : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hε : 0 < ε)
    {ρ : Pos → ℝ} (hρi : Integrable ρ) (hρc : Continuous ρ) {R L : ℝ} (hL0 : 0 ≤ L)
    (hR : ∀ y, |ρ y| ≤ R) (hL : ∀ a b, |ρ a - ρ b| ≤ L * ‖a - b‖) (x : Pos) :
    ‖(∫ y, ρ y • coulombKernel ω (x - y)) - ∫ y, ρ y • maxCutoffKernel ω ε (x - y)‖ ≤
      (3 * L * (volume : Measure Pos).real (Metric.ball 0 1)) * ε ^ 2 := by
  set G := kernelDefect ω ε with hG
  have hGi : Integrable G := integrable_kernelDefect hω hε
  have hGm : Measurable G := measurable_kernelDefect ω ε
  -- step 1: integrability of the two pieces
  have hKε : Integrable (fun y => ρ y • maxCutoffKernel ω ε (x - y)) := by
    refine Integrable.mono' (hρi.norm.mul_const (ε ^ 2)⁻¹) ?_ (Filter.Eventually.of_forall fun y => ?_)
    · refine (hρc.aestronglyMeasurable).smul ?_
      refine Continuous.aestronglyMeasurable ?_
      exact (continuous_maxCutoffKernel_of_pos ω hε).comp (continuous_const.sub continuous_id)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_maxCutoffKernel_le hω hε _) (norm_nonneg _)
  have hGρ : Integrable (fun y => ρ y • G (x - y)) := by
    have : Integrable (fun y => G (x - y)) := hGi.comp_sub_left x
    refine Integrable.mono' (this.norm.const_mul R) ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact hρc.aestronglyMeasurable.smul ((hGm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (by simpa using hR y) (norm_nonneg _)
  have h1 : ∀ y, ρ y • coulombKernel ω (x - y) =
      ρ y • maxCutoffKernel ω ε (x - y) + ρ y • G (x - y) := fun y => by
    rw [hG, kernelDefect, ← smul_add]; simp
  simp_rw [h1]
  rw [integral_add hKε hGρ, add_sub_cancel_left]
  have h2 : ∫ y, ρ y • G (x - y) = ∫ z, ρ (x - z) • G z := by
    rw [← integral_sub_left_eq_self (fun z => ρ (x - z) • G z) volume x]
    simp
  rw [h2]
  -- bound
  set h : Pos → ℝ := fun z => (Iio ε).indicator (fun r : ℝ => r⁻¹) ‖z‖ with hh
  have hhi : Integrable h := radial_inv_integrable
  have hbd : ∀ z, ‖(ρ (x - z) - ρ x) • G z‖ ≤ (2 * L) * h z := by
    intro z
    rw [norm_smul, Real.norm_eq_abs]
    have h1 := hL (x - z) x
    have h2 := kernelDefect_norm_le hω hε z
    simp only [sub_sub_cancel_left, norm_neg] at h1
    by_cases hz : ‖z‖ < ε
    · rw [Set.indicator_of_mem (by exact hz)] at h2
      simp only [hh, Set.indicator_of_mem (by exact hz : ‖z‖ ∈ Iio ε)]
      calc |ρ (x - z) - ρ x| * ‖G z‖ ≤ (L * ‖z‖) * (2 * ‖z‖⁻¹ ^ 2) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = 2 * L * ‖z‖⁻¹ := by
            rcases eq_or_ne ‖z‖ 0 with h0 | h0
            · simp [h0]
            · field_simp
    · have : G z = 0 := kernelDefect_eq_zero (not_lt.1 hz)
      simp [hh, this, Set.indicator_of_notMem (by exact hz : ‖z‖ ∉ Iio ε)]
  have hmeas : AEStronglyMeasurable (fun z => (ρ (x - z) - ρ x) • G z) volume :=
    (((hρc.comp (continuous_const.sub continuous_id)).sub continuous_const).aestronglyMeasurable).smul
      hGm.aestronglyMeasurable
  have hi1 : Integrable (fun z => (ρ (x - z) - ρ x) • G z) :=
    Integrable.mono' (g := fun z => 2 * L * h z) (hhi.const_mul (2 * L)) hmeas
      (Filter.Eventually.of_forall hbd)
  have hi2 : Integrable (fun z => ρ x • G z) := Integrable.smul (ρ x) hGi
  have h3 : ∫ z, ρ (x - z) • G z = ∫ z, (ρ (x - z) - ρ x) • G z := by
    have : ∀ z, ρ (x - z) • G z = (ρ (x - z) - ρ x) • G z + ρ x • G z := fun z => by
      rw [← add_smul]; simp
    simp_rw [this]
    rw [integral_add hi1 hi2, integral_smul, hG, integral_kernelDefect]
    simp
  rw [h3]
  refine (norm_integral_le_of_norm_le (hhi.const_mul (2 * L)) (Filter.Eventually.of_forall hbd)).trans ?_
  rw [integral_const_mul, hh, radial_inv_integral hε]
  nlinarith [hL0]

/-- rev4 R4.2.5 (A.S2.5): `‖E_t(x) - (K_ε * ρ_t)(x)‖ ≤ C₀ ε²` for `ε ∈ (0,1]`. -/
theorem selfField_sub_cutoff_le :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ c' > 0, ∀ C : ℝ, ∃ C₀ : ℝ, ∀ (f : ℝ → Phase → ℝ) (t : ℝ),
      VPBounds ω f t c' C → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x : Pos,
        ‖selfField ω f t x - ∫ y, spatialDensity f t y • maxCutoffKernel ω ε (x - y)‖ ≤
          C₀ * ε ^ 2 := by
  intro ω hω c' hc' C
  refine ⟨3 * (C * C * ∫ v : Pos, Real.exp (-(c' * ‖v‖))) *
    (volume : Measure Pos).real (Metric.ball 0 1), ?_⟩
  intro f t hb ε hε _ x
  have hC := hb.C_pos
  have hI : 0 ≤ ∫ v : Pos, Real.exp (-(c' * ‖v‖)) := integral_nonneg fun _ => (Real.exp_pos _).le
  exact field_sub_cutoff_aux hω hε hb.integrable_rho (hb.continuous_rho hc')
    (R := C * ∫ v : Pos, Real.exp (-(c' * ‖v‖)))
    (L := C * C * ∫ v : Pos, Real.exp (-(c' * ‖v‖))) (by positivity)
    (fun y => by rw [abs_of_nonneg (hb.rho_nonneg y)]; exact hb.rho_le hc' y)
    (hb.rho_lipschitz hc') x

end CoulombCutoff
