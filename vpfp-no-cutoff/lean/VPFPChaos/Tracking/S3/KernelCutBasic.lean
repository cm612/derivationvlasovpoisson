module

public import VPFPChaos.Tracking.Interface.S3
public import VPFPChaos.Tracking.A2.KernelUniform
public import VPFPChaos.Tracking.A3.Pairing
public import VPFPChaos.Tracking.A3.Coupling
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Lipschitz truncation of the Coulomb kernel: basic cutoff and derivative bounds

The truncated Coulomb kernel `trkS3_cutK h` equals `kC` outside `ball 0 (2h)`, vanishes
near `0`, is differentiable with derivative `O(h⁻³)`, and is globally Lipschitz with
constant `O(h⁻³)`.  The later `KernelCutTail` module completes the integral estimates.

Main declarations: `trkS3_cutK`, `trkS3_cutK_lip_bound`, `trkS3_cutK_sub_kC_le`,
`trkS3_cutK_norm_le`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S3

open CoulombCutoff MeasureTheory Set Metric Filter Topology
open VPFPChaos.Tracking.A2 VPFPChaos.Tracking.A3
open scoped NNReal ENNReal

/-- A fixed bump with inner radius `1` and outer radius `2`. -/
noncomputable def trkS3_cbump : ContDiffBump (0 : Pos) where
  rIn := 1
  rOut := 2
  rIn_pos := one_pos
  rIn_lt_rOut := one_lt_two

/-- The radial cutoff `χ_h(z) = 1 - b(h⁻¹ z)`, equal to `0` in `ball 0 h` and to `1`
outside `ball 0 (2h)`. -/
noncomputable def trkS3_chi (h : ℝ) (z : Pos) : ℝ :=
  1 - trkS3_cbump ((h⁻¹ : ℝ) • z)

/-- The Lipschitz truncation of `kC` at scale `h`. -/
noncomputable def trkS3_cutK (h : ℝ) (z : Pos) : Pos :=
  trkS3_chi h z • kC z

/-- The radial cutoff `trkS3_chi h` is nonnegative. -/
lemma trkS3_chi_nonneg (h : ℝ) (z : Pos) : 0 ≤ trkS3_chi h z := by
  unfold trkS3_chi
  linarith [trkS3_cbump.le_one (x := (h⁻¹ : ℝ) • z)]

/-- The radial cutoff `trkS3_chi h` is at most one. -/
lemma trkS3_chi_le_one (h : ℝ) (z : Pos) : trkS3_chi h z ≤ 1 := by
  unfold trkS3_chi
  linarith [trkS3_cbump.nonneg (x := (h⁻¹ : ℝ) • z)]

/-- The cutoff vanishes in the ball of radius `h`. -/
lemma trkS3_chi_zero {h : ℝ} (hh : 0 < h) {z : Pos} (hz : ‖z‖ ≤ h) :
    trkS3_chi h z = 0 := by
  unfold trkS3_chi
  have hmem : (h⁻¹ : ℝ) • z ∈ closedBall (0 : Pos) (trkS3_cbump.rIn) := by
    rw [mem_closedBall, dist_zero_right]
    show ‖(h⁻¹ : ℝ) • z‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
    rw [inv_mul_le_iff₀ hh]
    simpa [mul_comm] using hz
  rw [trkS3_cbump.one_of_mem_closedBall hmem]
  norm_num

/-- The cutoff equals one outside the ball of radius `2h`. -/
lemma trkS3_chi_one {h : ℝ} (hh : 0 < h) {z : Pos} (hz : 2 * h ≤ ‖z‖) :
    trkS3_chi h z = 1 := by
  unfold trkS3_chi
  have hzero : trkS3_cbump ((h⁻¹ : ℝ) • z) = 0 := by
    apply trkS3_cbump.zero_of_le_dist
    show (trkS3_cbump.rOut : ℝ) ≤ dist ((h⁻¹ : ℝ) • z) 0
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
    show (2 : ℝ) ≤ h⁻¹ * ‖z‖
    rw [le_inv_mul_iff₀ hh]
    linarith
  rw [hzero]
  ring

/-- The radial cutoff is smooth. -/
lemma trkS3_chi_contDiff (h : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (trkS3_chi h) := by
  unfold trkS3_chi
  have hL : ContDiff ℝ (⊤ : ℕ∞) (fun z : Pos => (h⁻¹ : ℝ) • z) :=
    ((h⁻¹ : ℝ) • ContinuousLinearMap.id ℝ Pos).contDiff
  exact contDiff_const.sub (trkS3_cbump.contDiff.comp hL)

/-- The radial cutoff is differentiable. -/
lemma trkS3_chi_differentiable (h : ℝ) : Differentiable ℝ (trkS3_chi h) :=
  (trkS3_chi_contDiff h).differentiable (by simp)

/-- The derivative of the cutoff is bounded by `C / h`. -/
lemma trkS3_chi_fderiv_bound :
    ∃ Cb : ℝ, 0 < Cb ∧ ∀ (h : ℝ), 0 < h → ∀ z : Pos,
      ‖fderiv ℝ (trkS3_chi h) z‖ ≤ Cb / h := by
  obtain ⟨Cb0, hCb0⟩ : ∃ Cb0 : ℝ, ∀ y : Pos, ‖fderiv ℝ trkS3_cbump y‖ ≤ Cb0 := by
    have hc : Continuous (fderiv ℝ trkS3_cbump) :=
      (trkS3_cbump.contDiff (n := (1 : ℕ∞))).continuous_fderiv one_ne_zero
    have hs : HasCompactSupport (fderiv ℝ trkS3_cbump) :=
      (trkS3_cbump.hasCompactSupport).fderiv ℝ
    exact hc.bounded_above_of_compact_support hs
  have hCb0_nn : 0 ≤ Cb0 := (norm_nonneg (fderiv ℝ trkS3_cbump 0)).trans (hCb0 0)
  refine ⟨Cb0 + 1, by positivity, ?_⟩
  intro h hh z
  let L : Pos →L[ℝ] Pos := (h⁻¹ : ℝ) • ContinuousLinearMap.id ℝ Pos
  have hcomp : DifferentiableAt ℝ (fun w : Pos => trkS3_cbump (L w)) z :=
    ((trkS3_cbump.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero _).comp z
      L.differentiableAt
  have hchi : trkS3_chi h = fun w => 1 - trkS3_cbump (L w) := by
    funext w
    unfold trkS3_chi L
    simp
  rw [hchi]
  have hd1 : DifferentiableAt ℝ (fun _ : Pos => (1 : ℝ)) z := differentiableAt_const _
  change ‖fderiv ℝ ((fun _ : Pos => (1 : ℝ)) - fun w : Pos => trkS3_cbump (L w)) z‖ ≤ _
  rw [fderiv_sub hd1 hcomp]
  have hdconst : fderiv ℝ (fun _ : Pos => (1 : ℝ)) z = 0 := fderiv_const_apply _
  have hsub : fderiv ℝ (fun w : Pos => trkS3_cbump (L w)) z =
      (fderiv ℝ trkS3_cbump (L z)).comp L :=
    (((trkS3_cbump.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero (L z)).hasFDerivAt.comp z
      L.hasFDerivAt).fderiv
  rw [hdconst, hsub, zero_sub, norm_neg]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hb := hCb0 (L z)
  have hL : ‖L‖ ≤ h⁻¹ := by
    rw [show L = (h⁻¹ : ℝ) • ContinuousLinearMap.id ℝ Pos from rfl, norm_smul]
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hh.le) ContinuousLinearMap.norm_id_le
  calc ‖fderiv ℝ trkS3_cbump (L z)‖ * ‖L‖ ≤ Cb0 * h⁻¹ :=
        mul_le_mul hb hL (norm_nonneg _) hCb0_nn
    _ ≤ (Cb0 + 1) / h := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hh.le)

/-- The Coulomb kernel is differentiable away from the origin. -/
lemma trkS3_kC_differentiableAt {z : Pos} (hz : z ≠ 0) : DifferentiableAt ℝ kC z :=
  ((trkA2_contDiffAt_kC hz).differentiableAt (by simp))

/-- The truncation is differentiable everywhere and its derivative is bounded by
`C h⁻³`. -/
lemma trkS3_cutK_fderiv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℝ), 0 < h → ∀ z : Pos,
      DifferentiableAt ℝ (trkS3_cutK h) z ∧
        ‖fderiv ℝ (trkS3_cutK h) z‖ ≤ C * h ^ (-(3 : ℝ)) := by
  obtain ⟨Cb, hCbpos, hCb⟩ := trkS3_chi_fderiv_bound
  obtain ⟨Ck, hCk0, hCk⟩ := trkA2_fderiv_kC_norm_bound
  refine ⟨Cb + Ck + 1, by positivity, ?_⟩
  intro h hh z
  have hdiff_chi : DifferentiableAt ℝ (trkS3_chi h) z :=
    (trkS3_chi_differentiable h) z
  have hbound_chi : ‖fderiv ℝ (trkS3_chi h) z‖ ≤ Cb / h := hCb h hh z
  by_cases hzh : ‖z‖ < h
  · have hzero : trkS3_cutK h =ᶠ[𝓝 z] fun _ => (0 : Pos) := by
      have hδ : 0 < h - ‖z‖ := sub_pos.mpr hzh
      filter_upwards [Metric.ball_mem_nhds z hδ] with w hw
      have hwlt : ‖w‖ < h := by
        have hd : dist w z < h - ‖z‖ := by simpa [Metric.mem_ball] using hw
        rw [dist_eq_norm] at hd
        have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
          simpa [sub_add_cancel] using norm_add_le (w - z) z
        linarith
      unfold trkS3_cutK
      rw [trkS3_chi_zero hh hwlt.le]
      simp
    have hfd : HasFDerivAt (trkS3_cutK h) (0 : Pos →L[ℝ] Pos) z :=
      hzero.hasFDerivAt_iff.mpr (hasFDerivAt_const (0 : Pos) z)
    refine ⟨hfd.differentiableAt, ?_⟩
    rw [hfd.fderiv]
    simp only [norm_zero]
    positivity
  · push Not at hzh
    have hz0 : z ≠ 0 := by
      intro hz
      rw [hz, norm_zero] at hzh
      linarith
    have hdiff_k : DifferentiableAt ℝ kC z := trkS3_kC_differentiableAt hz0
    have hd : DifferentiableAt ℝ (trkS3_cutK h) z := hdiff_chi.smul hdiff_k
    refine ⟨hd, ?_⟩
    unfold trkS3_cutK
    change ‖fderiv ℝ (trkS3_chi h • kC) z‖ ≤ _
    rw [fderiv_smul hdiff_chi hdiff_k]
    have hk_norm : ‖kC z‖ = ‖z‖ ^ (-(2 : ℝ)) := trkA3_pair_norm_kC z
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hpow_le : ‖z‖ ^ (-(3 : ℝ)) ≤ h ^ (-(3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hh hzh (by norm_num)
    have hpow2_le : ‖z‖ ^ (-(2 : ℝ)) ≤ h ^ (-(2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hh hzh (by norm_num)
    have hpow_mul : h⁻¹ * h ^ (-(2 : ℝ)) = h ^ (-(3 : ℝ)) := by
      rw [Real.rpow_neg hh.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      rw [Real.rpow_neg hh.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      field_simp [hh.ne']
    have hterm1 : ‖trkS3_chi h z • fderiv ℝ kC z‖ ≤ Ck * h ^ (-(3 : ℝ)) := by
      rw [norm_smul, Real.norm_eq_abs]
      have hchi_abs : |trkS3_chi h z| ≤ 1 := by
        rw [abs_of_nonneg (trkS3_chi_nonneg h z)]
        exact trkS3_chi_le_one h z
      have hk := hCk z hz0
      calc |trkS3_chi h z| * ‖fderiv ℝ kC z‖
          ≤ 1 * ‖fderiv ℝ kC z‖ := mul_le_mul_of_nonneg_right hchi_abs (norm_nonneg _)
        _ = ‖fderiv ℝ kC z‖ := one_mul _
        _ ≤ Ck * ‖z‖ ^ (-(3 : ℝ)) := hk
        _ ≤ Ck * h ^ (-(3 : ℝ)) := mul_le_mul_of_nonneg_left hpow_le hCk0
    have hterm2 : ‖(fderiv ℝ (trkS3_chi h) z).smulRight (kC z)‖ ≤ Cb * h ^ (-(3 : ℝ)) := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      have h1 : ‖fderiv ℝ (trkS3_chi h) z‖ ≤ Cb / h := hbound_chi
      have h2 : ‖kC z‖ ≤ h ^ (-(2 : ℝ)) := by rw [hk_norm]; exact hpow2_le
      calc ‖fderiv ℝ (trkS3_chi h) z‖ * ‖kC z‖
          ≤ (Cb / h) * h ^ (-(2 : ℝ)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = Cb * h ^ (-(3 : ℝ)) := by
            rw [div_eq_mul_inv]
            calc (Cb * h⁻¹) * h ^ (-(2 : ℝ)) = Cb * (h⁻¹ * h ^ (-(2 : ℝ))) := by ring
              _ = Cb * h ^ (-(3 : ℝ)) := by rw [hpow_mul]
    calc ‖trkS3_chi h z • fderiv ℝ kC z +
          (fderiv ℝ (trkS3_chi h) z).smulRight (kC z)‖
        ≤ ‖trkS3_chi h z • fderiv ℝ kC z‖ +
            ‖(fderiv ℝ (trkS3_chi h) z).smulRight (kC z)‖ := norm_add_le _ _
      _ ≤ Ck * h ^ (-(3 : ℝ)) + Cb * h ^ (-(3 : ℝ)) := add_le_add hterm1 hterm2
      _ = (Cb + Ck) * h ^ (-(3 : ℝ)) := by ring
      _ ≤ (Cb + Ck + 1) * h ^ (-(3 : ℝ)) := by
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hh.le _)

/-- `trkS3_cutK h` is globally Lipschitz with constant `C h⁻³`. -/
lemma trkS3_cutK_lip_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℝ), 0 < h → ∀ z w : Pos,
      ‖trkS3_cutK h z - trkS3_cutK h w‖ ≤ C * h ^ (-(3 : ℝ)) * ‖z - w‖ := by
  obtain ⟨C, hCpos, hC⟩ := trkS3_cutK_fderiv_bound
  refine ⟨C, hCpos, ?_⟩
  intro h hh z w
  have hdiff : ∀ x : Pos, DifferentiableAt ℝ (trkS3_cutK h) x := fun x => (hC h hh x).1
  have hseg := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := trkS3_cutK h) (C := C * h ^ (-(3 : ℝ)))
    (fun x _ => hdiff x) (fun x _ => (hC h hh x).2) (convex_univ)
    (mem_univ z) (mem_univ w)
  have h := hseg
  rw [norm_sub_rev w z] at h
  simpa [norm_sub_rev] using h

/-- Pointwise difference between `kC` and its Lipschitz truncation. -/
lemma trkS3_cutK_sub_kC_le {h : ℝ} (hh : 0 < h) (z : Pos) :
    ‖kC z - trkS3_cutK h z‖ ≤
      if ‖z‖ < 2 * h then ‖kC z‖ else 0 := by
  unfold trkS3_cutK
  by_cases hz : ‖z‖ < 2 * h
  · rw [if_pos hz]
    have hchi1 : trkS3_chi h z = 1 - trkS3_cbump ((h⁻¹ : ℝ) • z) := rfl
    have hchi0 : 0 ≤ trkS3_chi h z := trkS3_chi_nonneg h z
    have hchi_le1 : trkS3_chi h z ≤ 1 := trkS3_chi_le_one h z
    have : kC z - trkS3_chi h z • kC z = (1 - trkS3_chi h z) • kC z := by
      rw [sub_smul, one_smul]
    rw [this, norm_smul, Real.norm_eq_abs]
    have habs : |1 - trkS3_chi h z| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    calc |1 - trkS3_chi h z| * ‖kC z‖ ≤ 1 * ‖kC z‖ :=
          mul_le_mul_of_nonneg_right habs (norm_nonneg _)
      _ = ‖kC z‖ := one_mul _
  · rw [if_neg hz]
    have hge : 2 * h ≤ ‖z‖ := le_of_not_gt hz
    rw [trkS3_chi_one hh hge, one_smul, sub_self, norm_zero]

/-- The truncated kernel is globally bounded by `h⁻²`. -/
lemma trkS3_cutK_norm_le {h : ℝ} (hh : 0 < h) (z : Pos) :
    ‖trkS3_cutK h z‖ ≤ h ^ (-(2 : ℝ)) := by
  unfold trkS3_cutK
  have hchi0 : 0 ≤ trkS3_chi h z := trkS3_chi_nonneg h z
  have hchi1 : trkS3_chi h z ≤ 1 := trkS3_chi_le_one h z
  by_cases hsmall : ‖z‖ ≤ h
  · have hzero : trkS3_chi h z = 0 := trkS3_chi_zero hh hsmall
    rw [hzero, zero_smul, norm_zero]
    exact Real.rpow_nonneg hh.le _
  · have hzpos : h ≤ ‖z‖ := le_of_not_ge hsmall
    have hpos : 0 < ‖z‖ := lt_of_lt_of_le hh hzpos
    have hk : ‖kC z‖ = ‖z‖ ^ (-(2 : ℝ)) := trkA3_pair_norm_kC z
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hchi0, hk]
    calc trkS3_chi h z * ‖z‖ ^ (-(2 : ℝ))
        ≤ 1 * ‖z‖ ^ (-(2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hchi1 (Real.rpow_nonneg hpos.le _)
      _ = ‖z‖ ^ (-(2 : ℝ)) := one_mul _
      _ ≤ h ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hh hzpos (by norm_num)

end VPFPChaos.Tracking.S3
