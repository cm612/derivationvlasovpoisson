module

public import RieszChaos.ProofsB.StrongProfile.SFKernel
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Convolution regularity of the Riesz field for Gaussian-decaying continuous densities

For `1 < α < 2` and a continuous density `ρ` with Gaussian bound
`‖ρ y‖ ≤ C exp(-c |y|²)`, the Riesz convolution
`x ↦ ∫ y, ρ y • K_α(x - y) dy` is `C¹`, with derivative obtained by
differentiating the kernel, and with a bound uniform in `x`.

The proof regularises the singularity of `K_α` with the scaled smooth
cutoff kernel `R ↦ R^{-α} rkFar_α (R⁻¹ ·)` and passes to the limit using
`hasFDerivAt_of_tendstoUniformly`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RieszChaos.I1

open RieszChaos

/-! ## The scaled smooth truncation of the Riesz kernel -/

/-- Homogeneity of the Riesz kernel: `K(c z) = c^{-α} K(z)`. -/
lemma sp_rieszKernel_smul {α : ℝ} {c : ℝ} (hc : 0 < c) (z : Pos) :
    rieszKernel α (c • z) = (c ^ (-α)) • rieszKernel α z := by
  by_cases hz : z = 0
  · subst z; simp [rieszKernel_zero]
  · have hcz : c • z ≠ 0 := smul_ne_zero hc.ne' hz
    rw [rieszKernel_of_ne_zero α hcz, rieszKernel_of_ne_zero α hz]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    rw [smul_smul, smul_smul]
    congr 1
    have hcadd : c ^ (-(1 + α)) * c = c ^ (-α) := by
      have h := (Real.rpow_add hc (-(1 + α)) 1).symm
      rw [show -(1 + α) + 1 = -α by ring] at h
      rw [← h, Real.rpow_one]
    have hcpow : (c * ‖z‖) ^ (-(1 + α)) * c = c ^ (-α) * ‖z‖ ^ (-(1 + α)) := by
      rw [Real.mul_rpow hc.le (norm_nonneg z)]
      calc c ^ (-(1 + α)) * ‖z‖ ^ (-(1 + α)) * c
          = (c ^ (-(1 + α)) * c) * ‖z‖ ^ (-(1 + α)) := by ring
        _ = c ^ (-α) * ‖z‖ ^ (-(1 + α)) := by rw [hcadd]
    exact hcpow
lemma sp_inv_rpow_neg_eq_rpow {x p : ℝ} (hx : 0 < x) :
    (x⁻¹) ^ (-p) = x ^ p := by
  rw [Real.inv_rpow hx.le (-p), Real.rpow_neg hx.le p]
  simp

/-- The Riesz kernel cut off below radius `R`, with the scaling of degree `-α`:
`spRegKernel α R z = R^{-α} rkFar_α (R⁻¹ z)`.  It is smooth, equals `K_α`
outside `|z| ≥ 2R`, and vanishes near `0`. -/
noncomputable def spRegKernel (α R : ℝ) (z : Pos) : Pos :=
  (R ^ (-α)) • RieszChaos.ProofsB.rkFar α (R⁻¹ • z)

/-- The chosen uniform derivative bound for `rkFar_α`. -/
noncomputable def spRkFarDerivC (α : ℝ) (hα : 1 < α) : ℝ :=
  Classical.choose (RieszChaos.ProofsB.exists_bound_fderiv_rkFar (α := α) hα)
lemma spRkFarDerivC_spec (α : ℝ) (hα : 1 < α) :
    0 ≤ spRkFarDerivC α hα ∧
      ∀ z : Pos, ‖fderiv ℝ (RieszChaos.ProofsB.rkFar α) z‖ ≤ spRkFarDerivC α hα :=
  Classical.choose_spec (RieszChaos.ProofsB.exists_bound_fderiv_rkFar (α := α) hα)

/-- The chosen uniform `L¹` bound for `fderiv K_α` against a Gaussian. -/
noncomputable def spConvDerivC (α c : ℝ) (hα : 1 < α) (hα2 : α < 2) (hc : 0 < c) : ℝ :=
  Classical.choose (spKernelDerivIntegralBound (α := α) (c := c) hα hα2 hc)
lemma spConvDerivC_spec (α c : ℝ) (hα : 1 < α) (hα2 : α < 2) (hc : 0 < c) :
    0 ≤ spConvDerivC α c hα hα2 hc ∧
      (∀ x : Pos, Integrable (fun y : Pos =>
        ‖fderiv ℝ (rieszKernel α) (x - y)‖ * Real.exp (-c * ‖y‖ ^ 2)) volume) ∧
      (∀ x : Pos, (∫ y : Pos, ‖fderiv ℝ (rieszKernel α) (x - y)‖ *
        Real.exp (-c * ‖y‖ ^ 2)) ≤ spConvDerivC α c hα hα2 hc) :=
  Classical.choose_spec (spKernelDerivIntegralBound (α := α) (c := c) hα hα2 hc)
lemma spRegKernel_eq_rieszKernel_of_two_mul_le {α R : ℝ} (hα : 1 < α) (hR : 0 < R)
    {z : Pos} (hz : 2 * R ≤ ‖z‖) :
    spRegKernel α R z = rieszKernel α z := by
  have hRinv : 0 < R⁻¹ := inv_pos.mpr hR
  have hz' : 2 ≤ ‖R⁻¹ • z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRinv]
    rw [inv_mul_eq_div, le_div_iff₀ hR]
    linarith
  unfold spRegKernel
  rw [RieszChaos.ProofsB.rkFar_eq_of_two_le hz']
  rw [sp_rieszKernel_smul hRinv z]
  rw [sp_inv_rpow_neg_eq_rpow hR, smul_smul]
  have hmul : R ^ (-α) * R ^ α = 1 := by
    rw [← Real.rpow_add hR]
    simp
  rw [hmul, one_smul]
lemma spRegKernel_eventuallyEq_rieszKernel {α R : ℝ} (hα : 1 < α) (hR : 0 < R)
    {z : Pos} (hz : 2 * R < ‖z‖) :
    spRegKernel α R =ᶠ[𝓝 z] rieszKernel α := by
  have hopen : IsOpen {w : Pos | 2 * R < ‖w‖} :=
    isOpen_lt continuous_const continuous_norm
  filter_upwards [hopen.mem_nhds hz] with w hw
  exact spRegKernel_eq_rieszKernel_of_two_mul_le hα hR (le_of_lt hw)
lemma spRegKernel_contDiff {α R : ℝ} (hα : 1 < α) :
    ContDiff ℝ 1 (spRegKernel α R) := by
  have h1 : ContDiff ℝ 1 (fun z : Pos => R⁻¹ • z) :=
    (contDiff_id.const_smul R⁻¹)
  exact (RieszChaos.ProofsB.contDiff_rkFar hα).comp h1 |>.const_smul _
lemma spRegKernel_norm_le {α R : ℝ} (hR : 0 < R) (z : Pos) :
    ‖spRegKernel α R z‖ ≤ ‖rieszKernel α z‖ := by
  by_cases hz : z = 0
  · subst z
    rw [spRegKernel, rieszKernel_zero]
    have h0 : RieszChaos.ProofsB.rkFar α (R⁻¹ • (0 : Pos)) = 0 := by
      simp [RieszChaos.ProofsB.rkFar, RieszChaos.ProofsB.rkcut, rieszKernel_zero]
    rw [h0, smul_zero, norm_zero]
  · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hRinv : 0 < R⁻¹ := inv_pos.mpr hR
    have hwpos : 0 < ‖R⁻¹ • z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRinv]
      positivity
    have hfar : ‖RieszChaos.ProofsB.rkFar α (R⁻¹ • z)‖ ≤
        ‖rieszKernel α (R⁻¹ • z)‖ := by
      have h := RieszChaos.ProofsB.rkFar α (R⁻¹ • z)
      -- rkFar = (1 - rkcut) • K, with 0 ≤ 1 - rkcut ≤ 1
      change ‖(1 - (RieszChaos.ProofsB.rkcut (R⁻¹ • z))) •
        rieszKernel α (R⁻¹ • z)‖ ≤ _
      have h0 : 0 ≤ RieszChaos.ProofsB.rkcut (R⁻¹ • z) :=
        RieszChaos.ProofsB.rkcut.nonneg
      have h1 : RieszChaos.ProofsB.rkcut (R⁻¹ • z) ≤ 1 :=
        RieszChaos.ProofsB.rkcut.le_one
      have hfab : |1 - RieszChaos.ProofsB.rkcut (R⁻¹ • z)| ≤ 1 := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) hfab
    have hscale : ‖spRegKernel α R z‖ =
        R ^ (-α) * ‖RieszChaos.ProofsB.rkFar α (R⁻¹ • z)‖ := by
      unfold spRegKernel
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hR _)]
    rw [hscale]
    calc R ^ (-α) * ‖RieszChaos.ProofsB.rkFar α (R⁻¹ • z)‖
        ≤ R ^ (-α) * ‖rieszKernel α (R⁻¹ • z)‖ :=
          mul_le_mul_of_nonneg_left hfar (Real.rpow_pos_of_pos hR _).le
      _ = ‖rieszKernel α z‖ := by
        rw [sp_rieszKernel_smul hRinv z, norm_smul, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos hRinv _)]
        rw [sp_inv_rpow_neg_eq_rpow hR, ← mul_assoc]
        have hmul : R ^ (-α) * R ^ α = 1 := by
          rw [← Real.rpow_add hR]
          simp
        rw [hmul, one_mul]
lemma spRegKernel_sub_le_two {α R : ℝ} (hR : 0 < R) (z : Pos) :
    ‖spRegKernel α R z - rieszKernel α z‖ ≤ 2 * ‖rieszKernel α z‖ := by
  calc ‖spRegKernel α R z - rieszKernel α z‖
      ≤ ‖spRegKernel α R z‖ + ‖rieszKernel α z‖ := norm_sub_le _ _
    _ ≤ ‖rieszKernel α z‖ + ‖rieszKernel α z‖ := by
        gcongr
        exact spRegKernel_norm_le hR z
    _ = 2 * ‖rieszKernel α z‖ := by ring
lemma spRegKernel_fderiv_eq {α R : ℝ} (hα : 1 < α) (hR : 0 < R) (z : Pos) :
    fderiv ℝ (spRegKernel α R) z =
      (R ^ (-α) * R⁻¹) •
        fderiv ℝ (RieszChaos.ProofsB.rkFar α) (R⁻¹ • z) := by
  have hscale : HasFDerivAt (fun z : Pos => R⁻¹ • z)
      (R⁻¹ • ContinuousLinearMap.id ℝ Pos) z :=
    (hasFDerivAt_id z).const_smul R⁻¹
  have hfar : DifferentiableAt ℝ (RieszChaos.ProofsB.rkFar α) (R⁻¹ • z) :=
    ((RieszChaos.ProofsB.contDiff_rkFar hα).differentiable one_ne_zero) _
  have hcomp := (hfar.hasFDerivAt.comp z hscale).const_smul (R ^ (-α))
  have hcomp' : HasFDerivAt (fun z : Pos =>
      R ^ (-α) • RieszChaos.ProofsB.rkFar α (R⁻¹ • z))
      ((R ^ (-α) * R⁻¹) •
        fderiv ℝ (RieszChaos.ProofsB.rkFar α) (R⁻¹ • z)) z := by
    convert hcomp using 1
    · ext v
      simp [ContinuousLinearMap.comp_apply, smul_smul, mul_assoc]
    · ext v
      simp [ContinuousLinearMap.comp_apply, smul_smul, mul_assoc]
  change fderiv ℝ (fun z : Pos => R ^ (-α) •
    RieszChaos.ProofsB.rkFar α (R⁻¹ • z)) z = _
  exact hcomp'.fderiv
lemma spRegKernel_fderiv_bound {α R : ℝ} (hα : 1 < α) (hR : 0 < R) (z : Pos) :
    ‖fderiv ℝ (spRegKernel α R) z‖ ≤ spRkFarDerivC α hα * R ^ (-(1 + α)) := by
  obtain ⟨hC0, hC⟩ := spRkFarDerivC_spec α hα
  rw [spRegKernel_fderiv_eq hα hR z]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 := hC (R⁻¹ • z)
  have hpow : R ^ (-α) * R⁻¹ = R ^ (-(1 + α)) := by
    rw [← Real.rpow_neg_one R]
    rw [← Real.rpow_add hR]
    congr 1
    ring
  calc R ^ (-α) * R⁻¹ * ‖fderiv ℝ (RieszChaos.ProofsB.rkFar α) (R⁻¹ • z)‖
      ≤ R ^ (-α) * R⁻¹ * spRkFarDerivC α hα := by
        gcongr
    _ = spRkFarDerivC α hα * R ^ (-(1 + α)) := by rw [hpow]; ring
lemma spRegKernel_fderiv_diff_le {α R : ℝ} (hα : 1 < α) (hα2 : α < 2) (hR : 0 < R)
    {z : Pos} (hz : z ≠ 0) :
    ‖fderiv ℝ (spRegKernel α R) z - fderiv ℝ (rieszKernel α) z‖ ≤
      (spRkFarDerivC α hα * (2 : ℝ) ^ (α + 1) + (2 + α)) * ‖z‖ ^ (-(1 + α)) := by
  obtain ⟨hC0, hC⟩ := spRkFarDerivC_spec α hα
  by_cases hbig : 2 * R < ‖z‖
  · have heq := spRegKernel_eventuallyEq_rieszKernel hα hR hbig
    rw [heq.fderiv_eq, sub_self, norm_zero]
    have hcoef : 0 ≤ spRkFarDerivC α hα * (2 : ℝ) ^ (α + 1) + (2 + α) := by
      have : 0 ≤ (2 : ℝ) ^ (α + 1) := Real.rpow_nonneg (by norm_num) _
      nlinarith [hα]
    exact mul_nonneg hcoef (Real.rpow_nonneg (norm_nonneg z) _)
  · push Not at hbig
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hpowpos : 0 < α + 1 := by linarith
    have hinv : R⁻¹ ≤ 2 * ‖z‖⁻¹ := by
      rw [inv_eq_one_div, show (2 : ℝ) * ‖z‖⁻¹ = 2 / ‖z‖ by ring]
      exact (div_le_div_iff₀ hR hzpos).mpr (by linarith)
    have hpow_le : R ^ (-(1 + α)) ≤ (2 : ℝ) ^ (α + 1) * ‖z‖ ^ (-(1 + α)) := by
      have h0 : 0 ≤ R⁻¹ := inv_nonneg.mpr hR.le
      have h1 : 0 ≤ ‖z‖⁻¹ := inv_nonneg.mpr hzpos.le
      have h := Real.rpow_le_rpow h0 hinv hpowpos.le
      have hrw : (R⁻¹) ^ (α + 1) = R ^ (-(1 + α)) := by
        rw [Real.inv_rpow hR.le (α + 1), show R ^ (α + 1) = R ^ (1 + α) by ring_nf]
        exact (Real.rpow_neg hR.le (1 + α)).symm
      have hzw : (‖z‖⁻¹) ^ (α + 1) = ‖z‖ ^ (-(1 + α)) := by
        rw [Real.inv_rpow hzpos.le (α + 1), show ‖z‖ ^ (α + 1) = ‖z‖ ^ (1 + α) by ring_nf]
        exact (Real.rpow_neg hzpos.le (1 + α)).symm
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) h1, hzw] at h
      rw [← hrw]
      exact h
    have h1 : ‖fderiv ℝ (spRegKernel α R) z‖ ≤
        spRkFarDerivC α hα * (2 : ℝ) ^ (α + 1) * ‖z‖ ^ (-(1 + α)) := by
      calc ‖fderiv ℝ (spRegKernel α R) z‖
          ≤ spRkFarDerivC α hα * R ^ (-(1 + α)) := spRegKernel_fderiv_bound hα hR z
        _ ≤ spRkFarDerivC α hα * ((2 : ℝ) ^ (α + 1) * ‖z‖ ^ (-(1 + α))) :=
            mul_le_mul_of_nonneg_left hpow_le hC0
        _ = spRkFarDerivC α hα * (2 : ℝ) ^ (α + 1) * ‖z‖ ^ (-(1 + α)) := by ring
    have h2 : ‖fderiv ℝ (rieszKernel α) z‖ ≤ (2 + α) * ‖z‖ ^ (-(1 + α)) :=
      RieszChaos.ProofsB.norm_fderiv_rieszKernel_le hα hz
    calc ‖fderiv ℝ (spRegKernel α R) z - fderiv ℝ (rieszKernel α) z‖
        ≤ ‖fderiv ℝ (spRegKernel α R) z‖ + ‖fderiv ℝ (rieszKernel α) z‖ := norm_sub_le _ _
      _ ≤ spRkFarDerivC α hα * (2 : ℝ) ^ (α + 1) * ‖z‖ ^ (-(1 + α)) +
            (2 + α) * ‖z‖ ^ (-(1 + α)) := add_le_add h1 h2
      _ = (spRkFarDerivC α hα * (2 : ℝ) ^ (α + 1) + (2 + α)) *
            ‖z‖ ^ (-(1 + α)) := by ring


/-! ## The regularised and limiting convolutions -/

/-- The Riesz convolution `x ↦ ∫ ρ(y) K_α(x - y) dy`. -/
noncomputable def spConv (α : ℝ) (ρ : Pos → ℝ) (x : Pos) : Pos :=
  ∫ y : Pos, ρ y • rieszKernel α (x - y)

/-- The regularised Riesz convolution with `spRegKernel α R`. -/
noncomputable def spRegConv (α R : ℝ) (ρ : Pos → ℝ) (x : Pos) : Pos :=
  ∫ y : Pos, ρ y • spRegKernel α R (x - y)

/-- The derivative of the regularised convolution. -/
noncomputable def spRegConvDeriv (α R : ℝ) (ρ : Pos → ℝ) (x : Pos) : Pos →L[ℝ] Pos :=
  ∫ y : Pos, ρ y • fderiv ℝ (spRegKernel α R) (x - y)

/-- The derivative candidate for the Riesz convolution. -/
noncomputable def spConvDeriv (α : ℝ) (ρ : Pos → ℝ) (x : Pos) : Pos →L[ℝ] Pos :=
  ∫ y : Pos, ρ y • fderiv ℝ (rieszKernel α) (x - y)
lemma sp_rho_integrable {C c : ℝ} (hC0 : 0 ≤ C) (hc : 0 < c)
    {ρ : Pos → ℝ} (hρc : Continuous ρ)
    (hρ : ∀ y : Pos, ‖ρ y‖ ≤ C * Real.exp (-c * ‖y‖ ^ 2)) :
    Integrable ρ (volume : Measure Pos) := by
  have hmajor : Integrable (fun y : Pos => C * Real.exp (-c * ‖y‖ ^ 2)) volume :=
    (spGaussIntegrable c hc).const_mul C
  refine hmajor.mono' hρc.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  exact hρ y
lemma sp_rho_le_const {C c : ℝ} (hC0 : 0 ≤ C) (hc : 0 < c)
    {ρ : Pos → ℝ} (hρ : ∀ y : Pos, ‖ρ y‖ ≤ C * Real.exp (-c * ‖y‖ ^ 2)) (y : Pos) :
    ‖ρ y‖ ≤ C := by
  have hexp : Real.exp (-c * ‖y‖ ^ 2) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    nlinarith [sq_nonneg ‖y‖, norm_nonneg y, hc]
  calc ‖ρ y‖ ≤ C * Real.exp (-c * ‖y‖ ^ 2) := hρ y
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hexp hC0
    _ = C := mul_one C
lemma spRegConv_hasFDerivAt {α R C c : ℝ} (hα : 1 < α) (hα2 : α < 2) (hR : 0 < R)
    (hC0 : 0 ≤ C) (hc : 0 < c)
    {ρ : Pos → ℝ} (hρc : Continuous ρ)
    (hρ : ∀ y : Pos, ‖ρ y‖ ≤ C * Real.exp (-c * ‖y‖ ^ 2)) (x : Pos) :
    HasFDerivAt (spRegConv α R ρ) (spRegConvDeriv α R ρ x) x := by
  obtain ⟨Ck, hCk0, hKint, hKbd⟩ :=
    spKernelIntegralBound (α := α) (c := c) hα hα2 hc
  have hρint : Integrable ρ (volume : Measure Pos) :=
    sp_rho_integrable hC0 hc hρc hρ
  let B : ℝ := spRkFarDerivC α hα * R ^ (-(1 + α))
  let F : Pos → Pos → Pos := fun x y => ρ y • spRegKernel α R (x - y)
  let F' : Pos → Pos → (Pos →L[ℝ] Pos) :=
    fun x y => ρ y • fderiv ℝ (spRegKernel α R) (x - y)
  have hKc : Continuous (fun z : Pos => spRegKernel α R z) :=
    (spRegKernel_contDiff (α := α) (R := R) hα).continuous
  have hKdc : Continuous (fun z : Pos => fderiv ℝ (spRegKernel α R) z) :=
    (spRegKernel_contDiff (α := α) (R := R) hα).continuous_fderiv (by simp)
  have hmeasF : ∀ x : Pos, AEStronglyMeasurable (F x) (volume : Measure Pos) := by
    intro x
    have hc' : Continuous (fun y : Pos => spRegKernel α R (x - y)) :=
      hKc.comp (continuous_const.sub continuous_id)
    exact hρc.aestronglyMeasurable.smul hc'.aestronglyMeasurable
  have hmeasF' : ∀ x : Pos, AEStronglyMeasurable (F' x) (volume : Measure Pos) := by
    intro x
    have hc' : Continuous (fun y : Pos => fderiv ℝ (spRegKernel α R) (x - y)) :=
      hKdc.comp (continuous_const.sub continuous_id)
    exact hρc.aestronglyMeasurable.smul hc'.aestronglyMeasurable
  have hFint : ∀ x : Pos, Integrable (F x) (volume : Measure Pos) := by
    intro x
    have hbound : ∀ y : Pos, ‖F x y‖ ≤
        C * (‖rieszKernel α (x - y)‖ * Real.exp (-c * ‖y‖ ^ 2)) := by
      intro y
      change ‖ρ y • spRegKernel α R (x - y)‖ ≤ _
      rw [norm_smul]
      have h1 : ‖ρ y‖ * ‖spRegKernel α R (x - y)‖ ≤
          (C * Real.exp (-c * ‖y‖ ^ 2)) * ‖rieszKernel α (x - y)‖ :=
        mul_le_mul (hρ y) (spRegKernel_norm_le hR (x - y)) (norm_nonneg _)
          (mul_nonneg hC0 (Real.exp_pos _).le)
      calc ‖ρ y‖ * ‖spRegKernel α R (x - y)‖
          ≤ (C * Real.exp (-c * ‖y‖ ^ 2)) * ‖rieszKernel α (x - y)‖ := h1
        _ = C * (‖rieszKernel α (x - y)‖ * Real.exp (-c * ‖y‖ ^ 2)) := by ring
    exact ((hKint x).const_mul C).mono' (hmeasF x) (Filter.Eventually.of_forall hbound)
  have hF'bound : ∀ x' y : Pos, ‖F' x' y‖ ≤ ‖ρ y‖ * B := by
    intro x' y
    change ‖ρ y • fderiv ℝ (spRegKernel α R) (x' - y)‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (spRegKernel_fderiv_bound hα hR (x' - y)) (norm_nonneg _)
  have hFdiff : ∀ y x' : Pos, HasFDerivAt (fun x : Pos => F x y) (F' x' y) x' := by
    intro y x'
    have hsub : HasFDerivAt (fun x : Pos => x - y) (ContinuousLinearMap.id ℝ Pos) x' :=
      (hasFDerivAt_id x').sub_const y
    have hKd : DifferentiableAt ℝ (spRegKernel α R) (x' - y) :=
      ((spRegKernel_contDiff (α := α) (R := R) hα).differentiable one_ne_zero) _
    have hcomp := (hKd.hasFDerivAt.comp x' hsub).const_smul (ρ y)
    have hcomp' : HasFDerivAt (fun x : Pos => ρ y • spRegKernel α R (x - y))
        (ρ y • fderiv ℝ (spRegKernel α R) (x' - y)) x' := by
      convert hcomp using 1
      · funext x
        rfl
      · simp [ContinuousLinearMap.comp_id]
    simpa [F, F'] using hcomp'
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := (volume : Measure Pos)) (𝕜 := ℝ) (E := Pos) (H := Pos) (α := Pos)
    (F := F) (F' := F') (bound := fun y : Pos => ‖ρ y‖ * B)
    (s := (Set.univ : Set Pos)) (x₀ := x) Filter.univ_mem
    (Filter.Eventually.of_forall hmeasF) (hFint x) (hmeasF' x)
    (Filter.Eventually.of_forall fun y x' _ => hF'bound x' y)
    (hρint.norm.mul_const B)
    (Filter.Eventually.of_forall fun y x' _ => hFdiff y x')
lemma spRegConvDeriv_continuous {α R C c : ℝ} (hα : 1 < α) (hR : 0 < R)
    (hC0 : 0 ≤ C) (hc : 0 < c)
    {ρ : Pos → ℝ} (hρc : Continuous ρ)
    (hρ : ∀ y : Pos, ‖ρ y‖ ≤ C * Real.exp (-c * ‖y‖ ^ 2)) :
    Continuous (spRegConvDeriv α R ρ) := by
  have hρint : Integrable ρ (volume : Measure Pos) :=
    sp_rho_integrable hC0 hc hρc hρ
  let B : ℝ := spRkFarDerivC α hα * R ^ (-(1 + α))
  have hKdc : Continuous (fun z : Pos => fderiv ℝ (spRegKernel α R) z) :=
    (spRegKernel_contDiff (α := α) (R := R) hα).continuous_fderiv (by simp)
  have hmeas : ∀ x : Pos, AEStronglyMeasurable
      (fun y : Pos => ρ y • fderiv ℝ (spRegKernel α R) (x - y))
      (volume : Measure Pos) := by
    intro x
    have hc' : Continuous (fun y : Pos => fderiv ℝ (spRegKernel α R) (x - y)) :=
      hKdc.comp (continuous_const.sub continuous_id)
    exact hρc.aestronglyMeasurable.smul hc'.aestronglyMeasurable
  have hbound : ∀ x : Pos, ∀ᵐ y : Pos ∂(volume : Measure Pos),
      ‖ρ y • fderiv ℝ (spRegKernel α R) (x - y)‖ ≤ ‖ρ y‖ * B := by
    intro x
    refine Filter.Eventually.of_forall fun y => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (spRegKernel_fderiv_bound hα hR (x - y)) (norm_nonneg _)
  refine continuous_of_dominated (μ := (volume : Measure Pos))
    (bound := fun y : Pos => ‖ρ y‖ * B) hmeas hbound (hρint.norm.mul_const B) ?_
  refine Filter.Eventually.of_forall fun y => ?_
  have hcont : Continuous (fun x : Pos => fderiv ℝ (spRegKernel α R) (x - y)) :=
    hKdc.comp (continuous_id.sub continuous_const)
  have hcont' : Continuous (fun x : Pos => ρ y • fderiv ℝ (spRegKernel α R) (x - y)) :=
    hcont.const_smul (ρ y)
  simpa [spRegConvDeriv] using hcont'


/-- Time derivative of the Riesz convolution for a jointly `C¹` density in
time with Gaussian bounds on both the density and its time derivative. -/
lemma spConv_hasDerivAt_time {α C D c : ℝ} (hα : 1 < α) (hα2 : α < 2)
    (hC0 : 0 ≤ C) (hD0 : 0 ≤ D) (hc : 0 < c)
    {ρ dρ : ℝ → Pos → ℝ}
    (hρc : Continuous (fun p : ℝ × Pos => ρ p.1 p.2))
    (hρb : ∀ (t : ℝ) (y : Pos), ‖ρ t y‖ ≤ C * Real.exp (-c * ‖y‖ ^ 2))
    (hρd : ∀ (t : ℝ) (y : Pos), HasDerivAt (fun s => ρ s y) (dρ t y) t)
    (hdρc : Continuous (fun p : ℝ × Pos => dρ p.1 p.2))
    (hdρb : ∀ (t : ℝ) (y : Pos), ‖dρ t y‖ ≤ D * Real.exp (-c * ‖y‖ ^ 2))
    (t : ℝ) (x : Pos) :
    HasDerivAt (fun s : ℝ => spConv α (ρ s) x)
      (∫ y : Pos, dρ t y • rieszKernel α (x - y)) t := by
  obtain ⟨Ck, hCk0, hKint, hKbd⟩ :=
    spKernelIntegralBound (α := α) (c := c) hα hα2 hc
  have hKmeas : Measurable (fun y : Pos => rieszKernel α (x - y)) :=
    (RieszChaos.ProofsB.measurable_rieszKernel α).comp
      (measurable_const.sub measurable_id)
  let bound : Pos → ℝ := fun y => D * (‖rieszKernel α (x - y)‖ *
    Real.exp (-c * ‖y‖ ^ 2))
  have hbound_int : Integrable bound (volume : Measure Pos) :=
    (hKint x).const_mul D
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable
      (fun y : Pos => ρ s y • rieszKernel α (x - y)) (volume : Measure Pos) := by
    refine Filter.Eventually.of_forall fun s => ?_
    have hcont : Continuous (fun y : Pos => ρ s y) :=
      hρc.comp (continuous_const.prodMk continuous_id)
    exact hcont.aestronglyMeasurable.smul hKmeas.aestronglyMeasurable
  have hF_int : Integrable (fun y : Pos => ρ t y • rieszKernel α (x - y))
      (volume : Measure Pos) := by
    have hmajor : Integrable (fun y : Pos =>
        C * (‖rieszKernel α (x - y)‖ * Real.exp (-c * ‖y‖ ^ 2))) volume :=
      (hKint x).const_mul C
    refine hmajor.mono' (hF_meas.self_of_nhds) (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_smul]
    calc ‖ρ t y‖ * ‖rieszKernel α (x - y)‖
        ≤ (C * Real.exp (-c * ‖y‖ ^ 2)) * ‖rieszKernel α (x - y)‖ :=
          mul_le_mul_of_nonneg_right (hρb t y) (norm_nonneg _)
      _ = C * (‖rieszKernel α (x - y)‖ * Real.exp (-c * ‖y‖ ^ 2)) := by ring
  have hF'_meas : AEStronglyMeasurable
      (fun y : Pos => dρ t y • rieszKernel α (x - y)) (volume : Measure Pos) := by
    have hcont : Continuous (fun y : Pos => dρ t y) :=
      hdρc.comp (continuous_const.prodMk continuous_id)
    exact hcont.aestronglyMeasurable.smul hKmeas.aestronglyMeasurable
  have h_bound : ∀ᵐ y : Pos ∂(volume : Measure Pos),
      ∀ s ∈ (univ : Set ℝ),
        ‖dρ s y • rieszKernel α (x - y)‖ ≤ bound y := by
    refine Filter.Eventually.of_forall fun y s _ => ?_
    change ‖dρ s y • rieszKernel α (x - y)‖ ≤
      D * (‖rieszKernel α (x - y)‖ * Real.exp (-c * ‖y‖ ^ 2))
    rw [norm_smul]
    calc ‖dρ s y‖ * ‖rieszKernel α (x - y)‖
        ≤ (D * Real.exp (-c * ‖y‖ ^ 2)) * ‖rieszKernel α (x - y)‖ :=
          mul_le_mul_of_nonneg_right (hdρb s y) (norm_nonneg _)
      _ = D * (‖rieszKernel α (x - y)‖ * Real.exp (-c * ‖y‖ ^ 2)) := by ring
  have h_diff : ∀ᵐ y : Pos ∂(volume : Measure Pos),
      ∀ s ∈ (univ : Set ℝ),
        HasDerivAt (fun r : ℝ => ρ r y • rieszKernel α (x - y))
          (dρ s y • rieszKernel α (x - y)) s := by
    refine Filter.Eventually.of_forall fun y s _ => ?_
    exact (hρd s y).smul_const (rieszKernel α (x - y))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure Pos))
    (𝕜 := ℝ) (E := Pos) (F := fun s y => ρ s y • rieszKernel α (x - y))
    (F' := fun s y => dρ s y • rieszKernel α (x - y))
    (bound := bound) Filter.univ_mem hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2

end RieszChaos.I1
