module

public import ChaosF.Final.Proofs.WeaB2
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Job W3, step (b): the two integration-by-parts identities on `Phase` (prefix `wbt_`)

`wbt_ibp_x`: `∫ φ ∂_x f·v = -∫ ∂_x φ·v f`; `wbt_ibp_v`: `∫ φ ∂_v f·E = -∫ ∂_v φ·E f`, both from the one-variable
integration by parts for line derivatives (fibres in `x`, resp. in `v`), then Fubini. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

theorem wbt_phi_bd {T pad K : ℝ} {φ : ℝ → Phase → ℝ} (hφ : WeakTest T pad K φ) {s : ℝ}
    (hs : s ∈ paddedWindow T pad) (z : Phase) : ‖φ s z‖ ≤ K := by
  have h := hφ.bounded s hs z 0 (by norm_num)
  rwa [norm_iteratedFDeriv_zero] at h

theorem wbt_e_nonneg (c : ℝ) (z : Phase) : 0 ≤ wbt_e c z := by
  unfold wbt_e; positivity

theorem wbt_dir_fst_norm (v : Pos) : ‖((v, (0 : Pos)) : Phase)‖ = ‖v‖ := by simp

theorem wbt_dir_snd_norm (v : Pos) : ‖(((0 : Pos), v) : Phase)‖ = ‖v‖ := by simp

theorem wbt_ibp_x {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f)
    (hφ : WeakTest T pad K φ) {s : ℝ} (hs : s ∈ paddedWindow T pad) :
    ∫ z : Phase, φ s z * fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, z) (0, (z.2, 0)) =
      -∫ z : Phase, fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (0, (z.2, 0)) * f s z := by
  have hc : 0 < c := hf.c_pos
  have hK := hφ.K_pos
  have hC := hf.C_pos
  have hdir : Continuous fun z : Phase => ((0 : ℝ), (z.2, (0 : Pos))) :=
    continuous_const.prodMk (continuous_snd.prodMk continuous_const)
  have hφs : Continuous fun z : Phase => φ s z := (hφ.smooth_phase s hs).continuous
  have hfs : Continuous fun z : Phase => f s z := wbt_slice_cont hf.smooth hs
  have hcF : Continuous fun z : Phase => fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, z) (0, (z.2, 0)) :=
    (wbt_clm_cont hf.smooth (by simp) hs).clm_apply hdir
  have hcΦ : Continuous fun z : Phase => fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (0, (z.2, 0)) :=
    (wbt_clm_cont hφ.time_C1 (by norm_num) hs).clm_apply hdir
  have hint1 : Integrable (fun z : Phase => φ s z *
      fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, z) (0, (z.2, 0))) volume := by
    refine wbt_phase_int hc (hφs.mul hcF).measurable (M := K * C) fun z => ?_
    rw [norm_mul]
    have h1 := wbt_phi_bd hφ hs z
    have h2 := wbt_dirF_bd hf hs z (z.2, 0)
    rw [wbt_dir_fst_norm] at h2
    have hKC : 0 ≤ K * C * wbt_e c z := mul_nonneg (mul_nonneg hK.le hC.le) (wbt_e_nonneg c z)
    have hn := norm_nonneg z.2
    calc ‖φ s z‖ * ‖fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, z) (0, (z.2, 0))‖
        ≤ K * (C * wbt_e c z * ‖z.2‖) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ ≤ K * C * ((1 + ‖z.2‖) * wbt_e c z) := by nlinarith [hKC]
  have hint2 : Integrable (fun z : Phase =>
      fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (0, (z.2, 0)) * f s z) volume := by
    refine wbt_phase_int hc (hcΦ.mul hfs).measurable (M := K * C) fun z => ?_
    rw [norm_mul]
    have h1 := wbt_dirΦ_bd hφ hs z (z.2, 0)
    rw [wbt_dir_fst_norm] at h1
    have h2 := wbt_f_bd hf hs z
    have hKC : 0 ≤ K * C * wbt_e c z := mul_nonneg (mul_nonneg hK.le hC.le) (wbt_e_nonneg c z)
    have hn := norm_nonneg z.2
    calc ‖fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (0, (z.2, 0))‖ * ‖f s z‖
        ≤ (K * ‖z.2‖) * (C * wbt_e c z) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ ≤ K * C * ((1 + ‖z.2‖) * wbt_e c z) := by nlinarith [hKC]
  have hfiber : ∀ v : Pos,
      ∫ x : Pos, φ s (x, v) * fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, (x, v)) (0, (v, 0)) =
        -∫ x : Pos, fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, (x, v)) (0, (v, 0)) * f s (x, v) := by
    intro v
    have hΦd : ∀ x : Pos, DifferentiableAt ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, (x, v)) :=
      fun x => wbt_diff hφ.time_C1 (by norm_num) hs (x, v)
    have hFd : ∀ x : Pos, DifferentiableAt ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, (x, v)) :=
      fun x => wbt_diff hf.smooth (by simp) hs (x, v)
    have hcphi : Continuous fun x : Pos => φ s (x, v) := hφs.comp (continuous_id.prodMk continuous_const)
    have hcf : Continuous fun x : Pos => f s (x, v) := hfs.comp (continuous_id.prodMk continuous_const)
    have hcq : Continuous fun x : Pos => fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, (x, v)) (0, (v, 0)) :=
      ((wbt_clm_cont hf.smooth (by simp) hs).comp (continuous_id.prodMk continuous_const)).clm_apply
        continuous_const
    have hcb : Continuous fun x : Pos => fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, (x, v)) (0, (v, 0)) :=
      ((wbt_clm_cont hφ.time_C1 (by norm_num) hs).comp (continuous_id.prodMk continuous_const)).clm_apply
        continuous_const
    have h1 : Integrable (fun x : Pos => fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, (x, v)) (0, (v, 0)) *
        f s (x, v)) volume := by
      refine wbt_fib_x hc (hcb.mul hcf).measurable v (M := K * ‖v‖ * C) fun x => ?_
      rw [norm_mul]
      have h1 := wbt_dirΦ_bd hφ hs (x, v) (v, 0)
      rw [wbt_dir_fst_norm] at h1
      calc ‖fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, (x, v)) (0, (v, 0))‖ * ‖f s (x, v)‖
          ≤ (K * ‖v‖) * (C * wbt_e c (x, v)) := mul_le_mul h1 (wbt_f_bd hf hs (x, v)) (norm_nonneg _)
            (by have := wbt_e_nonneg c (x, v); positivity)
        _ = K * ‖v‖ * C * wbt_e c (x, v) := by ring
    have h2 : Integrable (fun x : Pos => φ s (x, v) *
        fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, (x, v)) (0, (v, 0))) volume := by
      refine wbt_fib_x hc (hcphi.mul hcq).measurable v (M := K * (‖v‖ * C)) fun x => ?_
      rw [norm_mul]
      have h2 := wbt_dirF_bd hf hs (x, v) (v, 0)
      rw [wbt_dir_fst_norm] at h2
      calc ‖φ s (x, v)‖ * ‖fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, (x, v)) (0, (v, 0))‖
          ≤ K * (C * wbt_e c (x, v) * ‖v‖) := mul_le_mul (wbt_phi_bd hφ hs (x, v)) h2 (norm_nonneg _)
            (by positivity)
        _ = K * (‖v‖ * C) * wbt_e c (x, v) := by ring
    have h3 : Integrable (fun x : Pos => φ s (x, v) * f s (x, v)) volume := by
      refine wbt_fib_x hc (hcphi.mul hcf).measurable v (M := K * C) fun x => ?_
      rw [norm_mul]
      calc ‖φ s (x, v)‖ * ‖f s (x, v)‖ ≤ K * (C * wbt_e c (x, v)) :=
            mul_le_mul (wbt_phi_bd hφ hs (x, v)) (wbt_f_bd hf hs (x, v)) (norm_nonneg _) (by positivity)
        _ = K * C * wbt_e c (x, v) := by ring
    have h4 : ∀ x ∈ tsupport (fun x : Pos => f s (x, v)),
        HasLineDerivAt ℝ (fun x' : Pos => φ s (x', v))
          (fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, (x, v)) (0, (v, 0))) x v :=
      fun x _ => wbt_line_x (hΦd x) v
    have h5 : ∀ x ∈ tsupport (fun x' : Pos => φ s (x', v)),
        HasLineDerivAt ℝ (fun x' : Pos => f s (x', v))
          (fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, (x, v)) (0, (v, 0))) x v :=
      fun x _ => wbt_line_x (hFd x) v
    have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := (volume : Measure Pos))
      (f := fun x : Pos => φ s (x, v))
      (f' := fun x : Pos => fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, (x, v)) (0, (v, 0)))
      (g := fun x : Pos => f s (x, v))
      (g' := fun x : Pos => fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, (x, v)) (0, (v, 0)))
      (v := v) (B := ContinuousLinearMap.mul ℝ ℝ) h1 h2 h3 h4 h5
    simpa only [ContinuousLinearMap.mul_apply'] using key
  have e1 : ∫ z : Phase, φ s z * fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, z) (0, (z.2, 0)) =
      ∫ v : Pos, ∫ x : Pos, φ s (x, v) *
        fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, (x, v)) (0, (v, 0)) :=
    integral_prod_symm _ hint1
  have e2 : ∫ z : Phase, fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (0, (z.2, 0)) * f s z =
      ∫ v : Pos, ∫ x : Pos, fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, (x, v)) (0, (v, 0)) * f s (x, v) :=
    integral_prod_symm _ hint2
  rw [e1, e2, ← MeasureTheory.integral_neg]
  congr 1
  funext v
  exact hfiber v

theorem wbt_ibp_v {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f)
    (hφ : WeakTest T pad K φ) {s : ℝ} (hs : s ∈ paddedWindow T pad) :
    ∫ z : Phase, φ s z * fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, z) (0, (0, E f s z.1)) =
      -∫ z : Phase, fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (0, (0, E f s z.1)) * f s z := by
  have hc : 0 < c := hf.c_pos
  have hK := hφ.K_pos
  have hC := hf.C_pos
  have hφs : Continuous fun z : Phase => φ s z := (hφ.smooth_phase s hs).continuous
  have hfs : Continuous fun z : Phase => f s z := wbt_slice_cont hf.smooth hs
  have hE : Measurable (fun x : Pos => E f s x) := wbt_E_meas s hfs.measurable
  have hr : Measurable fun z : Phase => fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, z) (0, (0, E f s z.1)) :=
    wbt_Eapply_meas hf.smooth (by simp) hs hE
  have hc' : Measurable fun z : Phase => fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (0, (0, E f s z.1)) :=
    wbt_Eapply_meas hφ.time_C1 (by norm_num) hs hE
  have hint1 : Integrable (fun z : Phase => φ s z *
      fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, z) (0, (0, E f s z.1))) volume := by
    refine wbt_phase_int hc (hφs.measurable.mul hr) (M := K * C * C) fun z => ?_
    rw [norm_mul]
    have h2 := wbt_dirF_bd hf hs z (0, E f s z.1)
    rw [wbt_dir_snd_norm] at h2
    have h3 := wbt_E_bd hf hs z.1
    have h1 := wbt_phi_bd hφ hs z
    have hE0 := wbt_e_nonneg c z
    have hn := norm_nonneg z.2
    have hKC : 0 ≤ K * C * C * wbt_e c z := mul_nonneg (mul_nonneg (mul_nonneg hK.le hC.le) hC.le) hE0
    calc ‖φ s z‖ * ‖fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, z) (0, (0, E f s z.1))‖
        ≤ K * (C * wbt_e c z * C) := mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg hC.le hE0))) (norm_nonneg _)
          (by positivity)
      _ ≤ K * C * C * ((1 + ‖z.2‖) * wbt_e c z) := by nlinarith [hKC]
  have hint2 : Integrable (fun z : Phase =>
      fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (0, (0, E f s z.1)) * f s z) volume := by
    refine wbt_phase_int hc (hc'.mul hfs.measurable) (M := K * C * C) fun z => ?_
    rw [norm_mul]
    have h1 := wbt_dirΦ_bd hφ hs z (0, E f s z.1)
    rw [wbt_dir_snd_norm] at h1
    have h3 := wbt_E_bd hf hs z.1
    have h2 := wbt_f_bd hf hs z
    have hE0 := wbt_e_nonneg c z
    have hn := norm_nonneg z.2
    have hKC : 0 ≤ K * C * C * wbt_e c z := mul_nonneg (mul_nonneg (mul_nonneg hK.le hC.le) hC.le) hE0
    calc ‖fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (0, (0, E f s z.1))‖ * ‖f s z‖
        ≤ (K * C) * (C * wbt_e c z) := mul_le_mul (h1.trans (by nlinarith)) h2 (norm_nonneg _)
          (by positivity)
      _ ≤ K * C * C * ((1 + ‖z.2‖) * wbt_e c z) := by nlinarith [hKC]
  have hfiber : ∀ x : Pos,
      ∫ v : Pos, φ s (x, v) * fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, (x, v)) (0, (0, E f s x)) =
        -∫ v : Pos, fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, (x, v)) (0, (0, E f s x)) * f s (x, v) := by
    intro x
    set w := E f s x with hw
    have hΦd : ∀ v : Pos, DifferentiableAt ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, (x, v)) :=
      fun v => wbt_diff hφ.time_C1 (by norm_num) hs (x, v)
    have hFd : ∀ v : Pos, DifferentiableAt ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, (x, v)) :=
      fun v => wbt_diff hf.smooth (by simp) hs (x, v)
    have hcphi : Continuous fun v : Pos => φ s (x, v) := hφs.comp (continuous_const.prodMk continuous_id)
    have hcf : Continuous fun v : Pos => f s (x, v) := hfs.comp (continuous_const.prodMk continuous_id)
    have hcq : Continuous fun v : Pos => fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, (x, v)) (0, (0, w)) :=
      ((wbt_clm_cont hf.smooth (by simp) hs).comp (continuous_const.prodMk continuous_id)).clm_apply
        continuous_const
    have hcb : Continuous fun v : Pos => fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, (x, v)) (0, (0, w)) :=
      ((wbt_clm_cont hφ.time_C1 (by norm_num) hs).comp (continuous_const.prodMk continuous_id)).clm_apply
        continuous_const
    have hEw : ‖w‖ ≤ C := wbt_E_bd hf hs x
    have h1 : Integrable (fun v : Pos => fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, (x, v)) (0, (0, w)) *
        f s (x, v)) volume := by
      refine wbt_fib_v hc (hcb.mul hcf).measurable x (M := K * C * C) fun v => ?_
      rw [norm_mul]
      have h1 := wbt_dirΦ_bd hφ hs (x, v) (0, w)
      rw [wbt_dir_snd_norm] at h1
      have h2 := wbt_f_bd hf hs (x, v)
      have hE0 := wbt_e_nonneg c (x, v)
      calc ‖fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, (x, v)) (0, (0, w))‖ * ‖f s (x, v)‖
          ≤ (K * C) * (C * wbt_e c (x, v)) := mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left hEw hK.le)) h2 (norm_nonneg _)
            (by positivity)
        _ = K * C * C * wbt_e c (x, v) := by ring
    have h2 : Integrable (fun v : Pos => φ s (x, v) *
        fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, (x, v)) (0, (0, w))) volume := by
      refine wbt_fib_v hc (hcphi.mul hcq).measurable x (M := K * C * C) fun v => ?_
      rw [norm_mul]
      have h2 := wbt_dirF_bd hf hs (x, v) (0, w)
      rw [wbt_dir_snd_norm] at h2
      have hE0 := wbt_e_nonneg c (x, v)
      calc ‖φ s (x, v)‖ * ‖fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, (x, v)) (0, (0, w))‖
          ≤ K * (C * wbt_e c (x, v) * ‖w‖) := mul_le_mul (wbt_phi_bd hφ hs (x, v)) h2 (norm_nonneg _)
            (by positivity)
        _ ≤ K * C * C * wbt_e c (x, v) := by
          nlinarith [mul_le_mul_of_nonneg_left hEw (mul_nonneg hK.le (mul_nonneg hC.le hE0))]
    have h3 : Integrable (fun v : Pos => φ s (x, v) * f s (x, v)) volume := by
      refine wbt_fib_v hc (hcphi.mul hcf).measurable x (M := K * C) fun v => ?_
      rw [norm_mul]
      calc ‖φ s (x, v)‖ * ‖f s (x, v)‖ ≤ K * (C * wbt_e c (x, v)) :=
            mul_le_mul (wbt_phi_bd hφ hs (x, v)) (wbt_f_bd hf hs (x, v)) (norm_nonneg _) (by positivity)
        _ = K * C * wbt_e c (x, v) := by ring
    have h4 : ∀ v ∈ tsupport (fun v' : Pos => f s (x, v')),
        HasLineDerivAt ℝ (fun v' : Pos => φ s (x, v'))
          (fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, (x, v)) (0, (0, w))) v w :=
      fun v _ => wbt_line_v (hΦd v) w
    have h5 : ∀ v ∈ tsupport (fun v' : Pos => φ s (x, v')),
        HasLineDerivAt ℝ (fun v' : Pos => f s (x, v'))
          (fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, (x, v)) (0, (0, w))) v w :=
      fun v _ => wbt_line_v (hFd v) w
    have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := (volume : Measure Pos))
      (f := fun v : Pos => φ s (x, v))
      (f' := fun v : Pos => fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, (x, v)) (0, (0, w)))
      (g := fun v : Pos => f s (x, v))
      (g' := fun v : Pos => fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, (x, v)) (0, (0, w)))
      (v := w) (B := ContinuousLinearMap.mul ℝ ℝ) h1 h2 h3 h4 h5
    simpa only [ContinuousLinearMap.mul_apply'] using key
  have e1 : ∫ z : Phase, φ s z * fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, z) (0, (0, E f s z.1)) =
      ∫ x : Pos, ∫ v : Pos, φ s (x, v) *
        fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, (x, v)) (0, (0, E f s x)) :=
    integral_prod _ hint1
  have e2 : ∫ z : Phase, fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (0, (0, E f s z.1)) * f s z =
      ∫ x : Pos, ∫ v : Pos, fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, (x, v)) (0, (0, E f s x)) *
        f s (x, v) :=
    integral_prod _ hint2
  rw [e1, e2, ← MeasureTheory.integral_neg]
  congr 1
  funext x
  exact hfiber x

end ChaosF
