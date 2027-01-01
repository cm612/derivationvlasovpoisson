module

public import VPFPChaos.Tracking.A2.L2Kernel
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# A2: symmetry and evenness of the mollified second Riesz kernel

The mollified Coulomb field `K_a` is radial: `K_a(x) = θ(|x|) kC(x) = ψ(|x|) x`.
Its derivative therefore has the symmetric rank-one-plus-scalar form
`ψ(r) I + ψ'(r)/r (x ⊗ x)`.  From this we obtain symmetry and evenness of
`DK_a`, which makes the regularised second Riesz transform self-adjoint on
smooth compactly supported fields.
-/

@[expose] public section

noncomputable section

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise

namespace VPFPChaos.Tracking.A2

open VPFPChaos.Tracking.Interface

private lemma trkA2_theta_hasDerivAt {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {r : ℝ} :
    HasDerivAt (A1.trkA1_theta (trkA2_phiA φ a))
      (4 * Real.pi * (r ^ 2 * A1.trkA1_prof (trkA2_phiA φ a) r)) r := by
  have hρ : A1.trkA1_RadialDensity (trkA2_phiA φ a) (a / 2) :=
    trkA2_phiA_radialDensity hφ ha
  have hcont : Continuous (fun s : ℝ => s ^ 2 * A1.trkA1_prof (trkA2_phiA φ a) s) :=
    (continuous_pow 2).mul hρ.prof_continuous
  have hint : IntervalIntegrable (fun s : ℝ => s ^ 2 * A1.trkA1_prof (trkA2_phiA φ a) s)
      volume 0 r := hcont.intervalIntegrable _ _
  have hder := (intervalIntegral.integral_hasDerivAt_right hint
    (hcont.stronglyMeasurableAtFilter volume (𝓝 r)) hcont.continuousAt).const_mul
    (4 * Real.pi)
  unfold A1.trkA1_theta
  convert hder using 1

lemma trkA2_K_eq_radial_smul {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) (x : Pos) :
    trkA2_K φ a x =
      A1.trkA1_theta (trkA2_phiA φ a) ‖x‖ • ((‖x‖ ^ 3)⁻¹ • x) := by
  have hρ : A1.trkA1_RadialDensity (trkA2_phiA φ a) (a / 2) :=
    trkA2_phiA_radialDensity hφ ha
  by_cases hx : x = 0
  · subst hx
    rw [trkA2_K_zero hφ ha]
    have h0 : (‖(0 : Pos)‖ ^ 3)⁻¹ = 0 := by simp
    rw [h0, zero_smul, smul_zero]
  · rw [trkA2_K_eq_convK, A1.trkA1_convK_radial_eq hρ hx]
    rfl

lemma trkA2_K_eq_radial_psi {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) (x : Pos) :
    trkA2_K φ a x =
      (A1.trkA1_theta (trkA2_phiA φ a) ‖x‖ / ‖x‖ ^ 3) • x := by
  rw [trkA2_K_eq_radial_smul hφ ha x]
  by_cases hx : ‖x‖ = 0
  · have hx0 : x = 0 := norm_eq_zero.mp hx
    subst hx0
    simp
  · rw [smul_smul]
    rfl

/-- The derivative of `K_a` at a nonzero point, as an explicit symmetric linear map. -/
lemma trkA2_K_hasFDerivAt_of_ne {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {x : Pos} (hx : x ≠ 0) :
    HasFDerivAt (trkA2_K φ a)
      ((A1.trkA1_theta (trkA2_phiA φ a) ‖x‖ / ‖x‖ ^ 3) •
          ContinuousLinearMap.id ℝ Pos +
        ((((4 * Real.pi * (‖x‖ ^ 2 * A1.trkA1_prof (trkA2_phiA φ a) ‖x‖)) * ‖x‖ ^ 3 -
            A1.trkA1_theta (trkA2_phiA φ a) ‖x‖ * (3 * ‖x‖ ^ 2)) /
            (‖x‖ ^ 3) ^ 2) •
          innerSL ℝ (‖x‖⁻¹ • x)).smulRight x) x := by
  let θ : ℝ → ℝ := A1.trkA1_theta (trkA2_phiA φ a)
  let ψ : ℝ → ℝ := fun u => θ u / u ^ 3
  let r : ℝ := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hθ : HasDerivAt θ (4 * Real.pi * (r ^ 2 * A1.trkA1_prof (trkA2_phiA φ a) r)) r :=
    trkA2_theta_hasDerivAt hφ ha
  have hpow : HasDerivAt (fun u : ℝ => u ^ 3) (3 * r ^ 2) r := by
    simpa using hasDerivAt_pow 3 r
  have hψ : HasDerivAt ψ
      (((4 * Real.pi * (r ^ 2 * A1.trkA1_prof (trkA2_phiA φ a) r)) * r ^ 3 -
          θ r * (3 * r ^ 2)) / (r ^ 3) ^ 2) r := by
    exact hθ.div hpow (pow_ne_zero 3 hr.ne')
  have hnorm : HasFDerivAt (fun y : Pos => ‖y‖) (innerSL ℝ (r⁻¹ • x)) x :=
    A1.trkA1_hasFDerivAt_norm hx
  have hcomp : HasFDerivAt (fun y : Pos => ψ ‖y‖)
      ((((4 * Real.pi * (r ^ 2 * A1.trkA1_prof (trkA2_phiA φ a) r)) * r ^ 3 -
          θ r * (3 * r ^ 2)) / (r ^ 3) ^ 2) • innerSL ℝ (r⁻¹ • x)) x := by
    simpa [Function.comp_def] using hψ.comp_hasFDerivAt x hnorm
  have hprod := hcomp.fun_smul (hasFDerivAt_id x)
  simp only [id_eq] at hprod
  have hfun : (fun y : Pos => ψ ‖y‖ • y) = trkA2_K φ a := by
    funext y
    exact (trkA2_K_eq_radial_psi hφ ha y).symm
  rw [hfun] at hprod
  simpa only [r, ψ, θ, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    smul_smul] using hprod

private lemma trkA2_radial_clm_apply (c d a : ℝ) (x v : Pos) :
    ((c • ContinuousLinearMap.id ℝ Pos +
        (d • innerSL ℝ (a • x)).smulRight x) v) =
      c • v + (d * (a * inner ℝ x v)) • x := by
  rw [show (c • ContinuousLinearMap.id ℝ Pos +
        (d • innerSL ℝ (a • x)).smulRight x) v =
      (c • ContinuousLinearMap.id ℝ Pos) v +
        ((d • innerSL ℝ (a • x)).smulRight x) v from rfl]
  rw [ContinuousLinearMap.smulRight_apply]
  change c • v + ((d • innerSL ℝ (a • x)) v) • x =
    c • v + (d * (a * inner ℝ x v)) • x
  have hsm : (d • innerSL ℝ (a • x)) v = d • innerSL ℝ (a • x) v := rfl
  rw [hsm, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real]
  simp

private lemma trkA2_radial_clm_symm (c d a : ℝ) (x v w : Pos) :
    inner ℝ (((c • ContinuousLinearMap.id ℝ Pos +
        (d • innerSL ℝ (a • x)).smulRight x) v)) w =
      inner ℝ (((c • ContinuousLinearMap.id ℝ Pos +
        (d • innerSL ℝ (a • x)).smulRight x) w)) v := by
  rw [trkA2_radial_clm_apply c d a x v, trkA2_radial_clm_apply c d a x w]
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  rw [real_inner_comm w v]
  ring

lemma trkA2_fderiv_K_apply_of_ne {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {x : Pos} (hx : x ≠ 0) (v : Pos) :
    fderiv ℝ (trkA2_K φ a) x v =
      (A1.trkA1_theta (trkA2_phiA φ a) ‖x‖ / ‖x‖ ^ 3) • v +
        ((((4 * Real.pi * (‖x‖ ^ 2 * A1.trkA1_prof (trkA2_phiA φ a) ‖x‖)) * ‖x‖ ^ 3 -
            A1.trkA1_theta (trkA2_phiA φ a) ‖x‖ * (3 * ‖x‖ ^ 2)) /
            (‖x‖ ^ 3) ^ 2) * (‖x‖⁻¹ * inner ℝ x v)) • x := by
  rw [(trkA2_K_hasFDerivAt_of_ne hφ ha hx).fderiv]
  rw [trkA2_radial_clm_apply]

private lemma trkA2_DKernel_symm_of_ne {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {x : Pos} (hx : x ≠ 0) (v w : Pos) :
    inner ℝ (trkA2_DKernel φ a x v) w =
      inner ℝ (trkA2_DKernel φ a x w) v := by
  rw [trkA2_DKernel_eq_fderiv hφ ha x v, trkA2_DKernel_eq_fderiv hφ ha x w]
  rw [trkA2_fderiv_K_apply_of_ne hφ ha hx v, trkA2_fderiv_K_apply_of_ne hφ ha hx w]
  have h := trkA2_radial_clm_symm
    (A1.trkA1_theta (trkA2_phiA φ a) ‖x‖ / ‖x‖ ^ 3)
    (((4 * Real.pi * (‖x‖ ^ 2 * A1.trkA1_prof (trkA2_phiA φ a) ‖x‖)) * ‖x‖ ^ 3 -
        A1.trkA1_theta (trkA2_phiA φ a) ‖x‖ * (3 * ‖x‖ ^ 2)) / (‖x‖ ^ 3) ^ 2)
    ‖x‖⁻¹ x v w
  simpa using h

/-- Symmetry of the smoothed second Riesz kernel `DK_a(x)` at every point. -/
lemma trkA2_DKernel_symm {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) (x v w : Pos) :
    inner ℝ (trkA2_DKernel φ a x v) w =
      inner ℝ (trkA2_DKernel φ a x w) v := by
  by_cases hx : x = 0
  · subst hx
    let f : Pos → ℝ := fun y => inner ℝ (fderiv ℝ (trkA2_K φ a) y v) w
    let g : Pos → ℝ := fun y => inner ℝ (fderiv ℝ (trkA2_K φ a) y w) v
    have hcontK : Continuous (fderiv ℝ (trkA2_K φ a)) := trkA2_DKernelCLM_continuous hφ ha
    have hcont_f : Continuous f :=
      (hcontK.clm_apply continuous_const).inner continuous_const
    have hcont_g : Continuous g :=
      (hcontK.clm_apply continuous_const).inner continuous_const
    have hlim_f : Tendsto f (𝓝[≠] (0 : Pos)) (𝓝 (f 0)) :=
      (hcont_f.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim_g : Tendsto g (𝓝[≠] (0 : Pos)) (𝓝 (g 0)) :=
      (hcont_g.tendsto 0).mono_left nhdsWithin_le_nhds
    have hev : f =ᶠ[𝓝[≠] (0 : Pos)] g := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      change inner ℝ (fderiv ℝ (trkA2_K φ a) y v) w =
        inner ℝ (fderiv ℝ (trkA2_K φ a) y w) v
      rw [← trkA2_DKernel_eq_fderiv hφ ha y v,
        ← trkA2_DKernel_eq_fderiv hφ ha y w]
      exact trkA2_DKernel_symm_of_ne hφ ha hy v w
    have hlim_f' : Tendsto f (𝓝[≠] (0 : Pos)) (𝓝 (g 0)) :=
      Filter.Tendsto.congr' hev.symm hlim_g
    have hfg : f 0 = g 0 := tendsto_nhds_unique hlim_f hlim_f'
    rw [trkA2_DKernel_eq_fderiv hφ ha 0 v, trkA2_DKernel_eq_fderiv hφ ha 0 w]
    exact hfg
  · exact trkA2_DKernel_symm_of_ne hφ ha hx v w

/-- Evenness of the smoothed second Riesz kernel: `DK_a(-x) = DK_a(x)`. -/
lemma trkA2_DKernel_even {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) (x v : Pos) :
    trkA2_DKernel φ a (-x) v = trkA2_DKernel φ a x v := by
  by_cases hx : x = 0
  · subst hx
    simp
  have hx' : -x ≠ 0 := neg_ne_zero.mpr hx
  rw [trkA2_DKernel_eq_fderiv hφ ha (-x) v,
    trkA2_DKernel_eq_fderiv hφ ha x v]
  rw [trkA2_fderiv_K_apply_of_ne hφ ha hx' v,
    trkA2_fderiv_K_apply_of_ne hφ ha hx v]
  simp only [norm_neg, inner_neg_left, mul_neg, neg_smul, smul_neg, inv_neg]
  -- cancel signs
  simp

end VPFPChaos.Tracking.A2
