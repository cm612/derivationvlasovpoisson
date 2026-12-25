module

public import ChaosF.Final.Proofs.WeaB3

/-! # Job W3, step (b): integration by parts for `wea_b` (prefix `wbt_`)

Integrability of the five integrands of the Vlasov identity, the time derivative of `int phi_t f_t`
(dominated differentiation), the identity `int (D_t f) phi = int (D_0 phi + E.grad_v phi) f`, and `wea_b`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

theorem wbt_tphi_split {φ : ℝ → Phase → ℝ} (s : ℝ) (z : Phase) :
    fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (1, 0) =
      timeTransport φ s z - fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (0, (z.2, 0)) := by
  unfold timeTransport
  have h : ((1 : ℝ), (z.2, (0 : Pos))) = ((1 : ℝ), (0 : Phase)) + ((0 : ℝ), (z.2, (0 : Pos))) := by
    ext <;> simp
  rw [h, map_add]
  ring

theorem wbt_tphi_bd {T pad K : ℝ} {φ : ℝ → Phase → ℝ} (hφ : WeakTest T pad K φ) {s : ℝ}
    (hs : s ∈ paddedWindow T pad) (z : Phase) :
    ‖fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (1, 0)‖ ≤ 2 * K * (1 + ‖z.2‖) := by
  rw [wbt_tphi_split]
  have h1 := hφ.D0_bound s hs z
  have h2 := wbt_dirΦ_bd hφ hs z (z.2, 0)
  rw [wbt_dir_fst_norm] at h2
  have hK := hφ.K_pos
  have hn := norm_nonneg z.2
  calc ‖timeTransport φ s z - fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (0, (z.2, 0))‖
      ≤ ‖timeTransport φ s z‖ + ‖fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (0, (z.2, 0))‖ :=
        norm_sub_le _ _
    _ ≤ K * (1 + ‖z.2‖) + K * ‖z.2‖ := add_le_add (by rw [Real.norm_eq_abs]; exact h1) h2
    _ ≤ 2 * K * (1 + ‖z.2‖) := by nlinarith

theorem wbt_vf_bd {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {s : ℝ}
    (hs : s ∈ paddedWindow T pad) (z : Phase) :
    ‖fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, z) (1, 0)‖ ≤ C * wbt_e c z * (‖z.2‖ + C) := by
  have h := wbt_vlasov_split hf hs z
  rw [h, norm_neg]
  have hq := wbt_dirF_bd hf hs z (z.2, 0)
  rw [wbt_dir_fst_norm] at hq
  have hr := wbt_dirF_bd hf hs z (0, E f s z.1)
  rw [wbt_dir_snd_norm] at hr
  have hE := wbt_E_bd hf hs z.1
  have he := wbt_e_nonneg c z
  have hC := hf.C_pos
  have hn := norm_nonneg z.2
  calc ‖fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, z) (0, (z.2, 0)) +
      fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, z) (0, (0, E f s z.1))‖
      ≤ ‖fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, z) (0, (z.2, 0))‖ +
        ‖fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, z) (0, (0, E f s z.1))‖ := norm_add_le _ _
    _ ≤ C * wbt_e c z * ‖z.2‖ + C * wbt_e c z * C := add_le_add hq (hr.trans
        (mul_le_mul_of_nonneg_left hE (mul_nonneg hC.le he)))
    _ = C * wbt_e c z * (‖z.2‖ + C) := by ring

/-- Integrability of the five integrands: `D_t f · f`-type (`T1`), `φ ∂_x f·v`, `φ ∂_v f·E`, `∂_x φ·v f`, `∂_v φ·E f`. -/
theorem wbt_terms {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f)
    (hφ : WeakTest T pad K φ) {s : ℝ} (hs : s ∈ paddedWindow T pad) :
    Integrable (fun z : Phase => fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (1, 0) * f s z) volume ∧
    Integrable (fun z : Phase => φ s z *
      fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, z) (0, (z.2, 0))) volume ∧
    Integrable (fun z : Phase => φ s z *
      fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, z) (0, (0, E f s z.1))) volume ∧
    Integrable (fun z : Phase =>
      fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (0, (z.2, 0)) * f s z) volume ∧
    Integrable (fun z : Phase =>
      fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (0, (0, E f s z.1)) * f s z) volume := by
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
  have hx1 : Integrable (fun z : Phase => φ s z *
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
  have hx2 : Integrable (fun z : Phase =>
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
  have hv1 : Integrable (fun z : Phase => φ s z *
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
  have hv2 : Integrable (fun z : Phase =>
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
  have hT1 : Integrable (fun z : Phase => fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (1, 0) * f s z)
      volume := by
    have hcont : Continuous fun z : Phase => fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (1, 0) :=
      (wbt_clm_cont hφ.time_C1 (by norm_num) hs).clm_apply continuous_const
    refine wbt_phase_int hc (hcont.mul hfs).measurable (M := 2 * K * C) fun z => ?_
    rw [norm_mul]
    calc ‖fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (1, 0)‖ * ‖f s z‖
        ≤ (2 * K * (1 + ‖z.2‖)) * (C * wbt_e c z) :=
          mul_le_mul (wbt_tphi_bd hφ hs z) (wbt_f_bd hf hs z) (norm_nonneg _)
            (by have := wbt_e_nonneg c z; positivity)
      _ = 2 * K * C * ((1 + ‖z.2‖) * wbt_e c z) := by ring
  exact ⟨hT1, hx1, hv1, hx2, hv2⟩

/-- The time derivative of `int phi_t f_t` (dominated differentiation on the padded window). -/
theorem wbt_deriv {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f)
    (hφ : WeakTest T pad K φ) {s0 : ℝ} (hs0 : s0 ∈ paddedWindow T pad) :
    HasDerivAt (fun s => ∫ z : Phase, φ s z * f s z)
      (∫ z : Phase, (fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s0, z) (1, 0) * f s0 z +
        φ s0 z * fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s0, z) (1, 0))) s0 := by
  have hc := hf.c_pos
  have hK := hφ.K_pos
  have hC := hf.C_pos
  have hW : paddedWindow T pad ∈ nhds s0 := by
    unfold paddedWindow
    exact isOpen_Ioo.mem_nhds hs0
  have hΦn : ∀ s ∈ paddedWindow T pad, ∀ z : Phase,
      DifferentiableAt ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) :=
    fun s hs z => wbt_diff hφ.time_C1 (by norm_num) hs z
  have hFn : ∀ s ∈ paddedWindow T pad, ∀ z : Phase,
      DifferentiableAt ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, z) :=
    fun s hs z => wbt_diff hf.smooth (by simp) hs z
  have hbound : ∀ s ∈ paddedWindow T pad, ∀ z : Phase,
      ‖fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (1, 0) * f s z +
        φ s z * fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, z) (1, 0)‖ ≤
        (K * C * (3 + C)) * ((1 + ‖z.2‖) * wbt_e c z) := by
    intro s hs z
    have he := wbt_e_nonneg c z
    have hn := norm_nonneg z.2
    have h1 := wbt_tphi_bd hφ hs z
    have h2 := wbt_f_bd hf hs z
    have h3 := wbt_phi_bd hφ hs z
    have h4 := wbt_vf_bd hf hs z
    have hKC : 0 ≤ K * C * wbt_e c z := mul_nonneg (mul_nonneg hK.le hC.le) he
    have hKCC : 0 ≤ K * C * wbt_e c z * (C * ‖z.2‖) := mul_nonneg hKC (mul_nonneg hC.le hn)
    calc _ ≤ ‖fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (1, 0) * f s z‖ +
          ‖φ s z * fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, z) (1, 0)‖ := norm_add_le _ _
      _ = ‖fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (1, 0)‖ * ‖f s z‖ +
          ‖φ s z‖ * ‖fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, z) (1, 0)‖ := by
            rw [norm_mul, norm_mul]
      _ ≤ (2 * K * (1 + ‖z.2‖)) * (C * wbt_e c z) + K * (C * wbt_e c z * (‖z.2‖ + C)) :=
          add_le_add (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
            (mul_le_mul h3 h4 (norm_nonneg _) (by positivity))
      _ ≤ (K * C * (3 + C)) * ((1 + ‖z.2‖) * wbt_e c z) := by nlinarith [hKCC, hKC]
  have hcont1 : ∀ s ∈ paddedWindow T pad, Continuous fun z : Phase =>
      fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (1, 0) := fun s hs =>
    (wbt_clm_cont hφ.time_C1 (by norm_num) hs).clm_apply continuous_const
  have hcont2 : ∀ s ∈ paddedWindow T pad, Continuous fun z : Phase =>
      fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, z) (1, 0) := fun s hs =>
    (wbt_clm_cont hf.smooth (by simp) hs).clm_apply continuous_const
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure Phase))
    (F := fun (s : ℝ) (z : Phase) => φ s z * f s z)
    (F' := fun (s : ℝ) (z : Phase) => fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (s, z) (1, 0) * f s z +
      φ s z * fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, z) (1, 0))
    (bound := fun z : Phase => (K * C * (3 + C)) * ((1 + ‖z.2‖) * wbt_e c z))
    (x₀ := s0) (s := paddedWindow T pad) hW ?_ ?_ ?_ ?_ ?_ ?_).2
  · refine Filter.eventually_of_mem hW fun s hs => ?_
    exact ((hφ.smooth_phase s hs).continuous.mul (wbt_slice_cont hf.smooth hs)).aestronglyMeasurable
  · have hmeas : Continuous fun z : Phase => φ s0 z * f s0 z :=
      (hφ.smooth_phase s0 hs0).continuous.mul (wbt_slice_cont hf.smooth hs0)
    refine Integrable.mono' ((wbt_int_e hc).const_mul (K * C)) hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul]
    calc ‖φ s0 z‖ * ‖f s0 z‖ ≤ K * (C * wbt_e c z) :=
          mul_le_mul (wbt_phi_bd hφ hs0 z) (wbt_f_bd hf hs0 z) (norm_nonneg _)
            (by have := wbt_e_nonneg c z; positivity)
      _ = K * C * wbt_e c z := by ring
  · have hφs0 : Continuous fun z : Phase => φ s0 z := (hφ.smooth_phase s0 hs0).continuous
    exact (((hcont1 s0 hs0).mul (wbt_slice_cont hf.smooth hs0)).add
      (hφs0.mul (hcont2 s0 hs0))).aestronglyMeasurable
  · exact ae_of_all _ fun z s hs => hbound s hs z
  · exact (wbt_int_ve hc).const_mul _
  · exact ae_of_all _ fun z s hs => by
      have hd1 := wbt_time (hΦn s hs z)
      have hd2 := wbt_time (hFn s hs z)
      exact hd1.mul hd2

/-- `|grad_v phi| <= K`. -/
theorem wbt_vel_norm {T pad K : ℝ} {φ : ℝ → Phase → ℝ} (hφ : WeakTest T pad K φ) {s : ℝ}
    (hs : s ∈ paddedWindow T pad) (z : Phase) : ‖velocityGrad φ s z‖ ≤ K := by
  have ht : s ∈ paddedWindow T pad := hs
  set v := velocityGrad φ s z with hv
  have h1 := wbt_inner_vel hφ ht z v
  have h2 := wbt_dirΦ_bd hφ hs z (0, v)
  rw [wbt_dir_snd_norm, Real.norm_eq_abs] at h2
  have h3 : inner ℝ v v = ‖v‖ * ‖v‖ := real_inner_self_eq_norm_mul_norm v
  have h4 : ‖v‖ * ‖v‖ ≤ K * ‖v‖ := by
    rw [← h3, h1]
    exact (le_abs_self _).trans h2
  by_cases h0 : ‖v‖ = 0
  · rw [h0]
    exact hφ.K_pos.le
  · have hpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    exact le_of_mul_le_mul_right h4 hpos

/-- The integrand of `wea_b` is bounded by a constant times the majorant. -/
theorem wbt_G_bd {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f)
    (hφ : WeakTest T pad K φ) {s : ℝ} (hs : s ∈ paddedWindow T pad) (z : Phase) :
    ‖(timeTransport φ s z + inner ℝ (E f s z.1) (velocityGrad φ s z)) * f s z‖ ≤
      (K * C * (1 + C)) * ((1 + ‖z.2‖) * wbt_e c z) := by
  have hK := hφ.K_pos
  have hC := hf.C_pos
  have he := wbt_e_nonneg c z
  have hn := norm_nonneg z.2
  have ht1 : |timeTransport φ s z| ≤ K * (1 + ‖z.2‖) := hφ.D0_bound s hs z
  have hE := wbt_E_bd hf hs z.1
  have hv := wbt_vel_norm hφ hs z
  have h2 := wbt_f_bd hf hs z
  rw [norm_mul]
  have hi : ‖inner ℝ (E f s z.1) (velocityGrad φ s z)‖ ≤ C * K := by
    refine (norm_inner_le_norm _ _).trans ?_
    exact mul_le_mul hE hv (norm_nonneg _) hC.le
  have hsum : ‖timeTransport φ s z + inner ℝ (E f s z.1) (velocityGrad φ s z)‖ ≤ K * (1 + ‖z.2‖) + C * K := by
    refine (norm_add_le _ _).trans (add_le_add ?_ hi)
    rw [Real.norm_eq_abs]
    exact ht1
  calc ‖timeTransport φ s z + inner ℝ (E f s z.1) (velocityGrad φ s z)‖ * ‖f s z‖
      ≤ (K * (1 + ‖z.2‖) + C * K) * (C * wbt_e c z) :=
        mul_le_mul hsum h2 (norm_nonneg _) (by positivity)
    _ ≤ (K * C * (1 + C)) * ((1 + ‖z.2‖) * wbt_e c z) := by
        nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hK.le hC.le) he) (mul_nonneg hC.le hn),
          mul_nonneg (mul_nonneg hK.le hC.le) he]

end ChaosF
