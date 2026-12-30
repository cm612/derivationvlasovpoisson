module
public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpConvJetDiff02

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpConvJetBounds

/-!
# Differentiation of convolution jets
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace ContDiff

namespace RieszChaos.I1

open RieszChaos
lemma hasFDerivAt_convJet_of_diff {α : ℝ} (hα : 1 < α) (hα2 : α < 2)
    {j : ℕ} {Φ : Pos → (Pos [×j]→L[ℝ] ℝ)} {Φ' : Pos → (Pos [×(j + 1)]→L[ℝ] ℝ)}
    {C c C' c' : ℝ} (hC0 : 0 ≤ C) (hc : 0 < c) (hC'0 : 0 ≤ C') (hc' : 0 < c')
    (hΦc : Continuous Φ) (hΦd : ∀ y : Pos, ‖Φ y‖ ≤ C * Real.exp (-(c * ‖y‖)))
    (hΦ'c : Continuous Φ') (hΦ'd : ∀ y : Pos, ‖Φ' y‖ ≤ C' * Real.exp (-(c' * ‖y‖)))
    (hderiv : ∀ y : Pos, HasFDerivAt Φ
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ (Φ' y)) y)
    (x : Pos) :
    HasFDerivAt (convJet α j Φ)
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) Pos
        (convJet α (j + 1) Φ' x)) x := by
  let D : Pos → (Pos →L[ℝ] (Pos [×j]→L[ℝ] ℝ)) := fun y =>
    continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ (Φ' y)
  let L : Pos →L[ℝ] (Pos [×j]→L[ℝ] Pos) :=
    continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) Pos
      (convJet α (j + 1) Φ' x)
  have hR : ∀ h : Pos,
      convJet α j Φ (x + h) - convJet α j Φ x - L h =
        ∫ z : Pos, jetSmul j (Φ (x + h - z) - Φ (x - z) - D (x - z) h)
          (rieszKernel α z) := by
    intro h
    let A : Pos → (Pos [×j]→L[ℝ] Pos) := fun z => jetSmul j (Φ (x + h - z)) (rieszKernel α z)
    let B : Pos → (Pos [×j]→L[ℝ] Pos) := fun z => jetSmul j (Φ (x - z)) (rieszKernel α z)
    let Cf : Pos → (Pos [×j]→L[ℝ] Pos) := fun z => jetSmul j (D (x - z) h) (rieszKernel α z)
    have hA : Integrable A volume :=
      integrable_jetSmul_kernel_shift hα hα2 hC0 hc hΦc hΦd (x + h)
    have hB : Integrable B volume :=
      integrable_jetSmul_kernel_shift hα hα2 hC0 hc hΦc hΦd x
    have hCf : Integrable Cf volume := by
      let Ce : Pos → (Pos [×j]→L[ℝ] ℝ) := fun z =>
        continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Pos) ℝ
          (Φ' (x - z)) h
      have hCe_c : Continuous Ce := continuous_curryLeft_shift hΦ'c x h
      have hCe_d : ∀ z : Pos, ‖Ce z‖ ≤
          (C' * Real.exp (c' * ‖x‖) * ‖h‖) * Real.exp (-(c' * ‖z‖)) :=
        norm_curryLeft_shift_le hC'0 hc' hΦ'd x h
      have hint := integrable_jetSmul_kernel_self hα hα2
        (mul_nonneg (mul_nonneg hC'0 (Real.exp_pos _).le) (norm_nonneg _)) hc' hCe_c hCe_d
      simpa [Cf, Ce, D] using hint
    have hconv_h : convJet α j Φ (x + h) = ∫ z, A z := by
      rw [convJet_eq_convJet']; rfl
    have hconv_x : convJet α j Φ x = ∫ z, B z := by
      rw [convJet_eq_convJet']; rfl
    have hLh : L h = ∫ z, Cf z := by
      simp only [L, D, Cf]
      exact curryLeft_convJet_apply hα hα2 hC'0 hc' hΦ'c hΦ'd x h
    rw [hconv_h, hconv_x]
    have hAB : Integrable (fun z : Pos => A z - B z) volume := hA.sub hB
    rw [← integral_sub hA hB]
    rw [hLh]
    rw [← integral_sub hAB hCf]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      dsimp only [A, B, Cf]
      rw [jetSmul_sub_left j (Φ (x + h - z) - Φ (x - z)) (D (x - z) h) (rieszKernel α z),
        ← jetSmul_sub_left j (Φ (x + h - z)) (Φ (x - z)) (rieszKernel α z)]
  have hnormR : ∀ h : Pos,
      ‖convJet α j Φ (x + h) - convJet α j Φ x - L h‖ ≤
        ∫ z : Pos, ‖Φ (x + h - z) - Φ (x - z) - D (x - z) h‖ * ‖rieszKernel α z‖ := by
    intro h
    rw [hR h]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => norm_jetSmul _ _ _
  let M0 : ℝ := 2 * C' * Real.exp (c' * (‖x‖ + 1))
  have hM00 : 0 ≤ M0 := by
    have : 0 ≤ C' * Real.exp (c' * (‖x‖ + 1)) := mul_nonneg hC'0 (Real.exp_pos _).le
    simp only [M0]; linarith
  have hTaylor : ∀ h : Pos, ‖h‖ ≤ 1 → ∀ z : Pos,
      ‖Φ (x + h - z) - Φ (x - z) - D (x - z) h‖ ≤
        M0 * Real.exp (-(c' * ‖z‖)) * ‖h‖ := by
    intro h hh z
    have := norm_taylor_shift_le (j := j) hC'0 hc' hΦ'c hΦ'd hderiv x h z hh
    simpa [D, M0] using this
  let bound : Pos → ℝ := fun z => M0 * Real.exp (-(c' * ‖z‖)) * ‖rieszKernel α z‖
  have hbound_int : Integrable bound volume := by
    have h := integrable_exp_mul_norm_kernel (α := α) hα hα2 hc'
    have h2 := h.const_mul M0
    simpa [bound, mul_assoc] using h2
  let F : Pos → Pos → ℝ := fun h z =>
    (‖Φ (x + h - z) - Φ (x - z) - D (x - z) h‖ / ‖h‖) * ‖rieszKernel α z‖
  have hFmeas : ∀ᶠ h : Pos in 𝓝 (0 : Pos), AEStronglyMeasurable (F h) volume := by
    refine Filter.Eventually.of_forall fun h => ?_
    have hΦ1 : Continuous (fun z : Pos => Φ (x + h - z)) :=
      hΦc.comp ((continuous_const.add continuous_const).sub continuous_id)
    have hΦ0 : Continuous (fun z : Pos => Φ (x - z)) :=
      hΦc.comp (continuous_const.sub continuous_id)
    have hDs : Continuous (fun z : Pos => D (x - z) h) := by
      simpa [D] using continuous_curryLeft_shift (j := j) hΦ'c x h
    have hc1 : Continuous (fun z : Pos =>
        ‖Φ (x + h - z) - Φ (x - z) - D (x - z) h‖) :=
      ((hΦ1.sub hΦ0).sub hDs).norm
    have hmeasK : Measurable (fun z : Pos => ‖rieszKernel α z‖) :=
      (RieszChaos.ProofsB.measurable_rieszKernel α).norm
    have hmeas : Measurable (F h) :=
      ((hc1.div_const ‖h‖).measurable).mul hmeasK
    exact hmeas.aestronglyMeasurable
  have hFbdd : ∀ᶠ h : Pos in 𝓝 (0 : Pos), ∀ᵐ z : Pos ∂volume, ‖F h z‖ ≤ bound z := by
    filter_upwards [Metric.ball_mem_nhds (0 : Pos) one_pos] with h hh
    filter_upwards with z
    have hh1 : ‖h‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hh
    by_cases hzero : h = 0
    · subst hzero
      have hF0 : F 0 z = 0 := by simp [F]
      rw [hF0, norm_zero]
      exact mul_nonneg (mul_nonneg hM00 (Real.exp_pos _).le) (norm_nonneg _)
    · have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hzero
      have hT := hTaylor h hh1.le z
      have hquot : ‖Φ (x + h - z) - Φ (x - z) - D (x - z) h‖ / ‖h‖ ≤
          M0 * Real.exp (-(c' * ‖z‖)) := by
        rw [div_le_iff₀ hhpos]
        exact hT
      have hFnn : 0 ≤ (‖Φ (x + h - z) - Φ (x - z) - D (x - z) h‖ / ‖h‖) *
          ‖rieszKernel α z‖ :=
        mul_nonneg (div_nonneg (norm_nonneg _) hhpos.le) (norm_nonneg _)
      calc ‖F h z‖
          = (‖Φ (x + h - z) - Φ (x - z) - D (x - z) h‖ / ‖h‖) *
              ‖rieszKernel α z‖ := by
            simp only [F]; exact Real.norm_of_nonneg hFnn
        _ ≤ (M0 * Real.exp (-(c' * ‖z‖))) * ‖rieszKernel α z‖ :=
            mul_le_mul_of_nonneg_right hquot (norm_nonneg _)
        _ = bound z := by simp only [bound]
  have hconvpoint : ∀ᵐ z : Pos ∂volume,
      Tendsto (fun h : Pos => F h z) (𝓝 (0 : Pos)) (𝓝 0) := by
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δc : ℝ := ε / (2 * (‖rieszKernel α z‖ + 1))
    have hδc : 0 < δc := by
      have : 0 < ‖rieszKernel α z‖ + 1 := by positivity
      positivity
    have hlit := (hasFDerivAt_iff_isLittleO_nhds_zero.mp (hderiv (x - z)))
    have hev := (Asymptotics.isLittleO_iff.mp hlit) hδc
    have hev' : ∀ᶠ h : Pos in 𝓝 (0 : Pos),
        ‖Φ (x + h - z) - Φ (x - z) - D (x - z) h‖ ≤ δc * ‖h‖ := by
      filter_upwards [hev] with h hh
      have hxeq : (x - z) + h = x + h - z := by abel
      rw [hxeq] at hh
      simpa [D] using hh
    filter_upwards [hev'] with h hh
    rw [Real.dist_eq, sub_zero]
    by_cases hzero : h = 0
    · subst hzero
      have hzeroNum : Φ (x + 0 - z) - Φ (x - z) - D (x - z) 0 = 0 := by
        simp [D]
      simp only [F, hzeroNum, norm_zero, div_zero, zero_mul, abs_zero]
      exact hε
    · have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hzero
      have hquot : ‖Φ (x + h - z) - Φ (x - z) - D (x - z) h‖ / ‖h‖ ≤ δc := by
        rw [div_le_iff₀ hhpos]
        exact hh
      have hFnn : 0 ≤ (‖Φ (x + h - z) - Φ (x - z) - D (x - z) h‖ / ‖h‖) *
          ‖rieszKernel α z‖ :=
        mul_nonneg (div_nonneg (norm_nonneg _) hhpos.le) (norm_nonneg _)
      have hFval : F h z = (‖Φ (x + h - z) - Φ (x - z) - D (x - z) h‖ / ‖h‖) *
          ‖rieszKernel α z‖ := rfl
      rw [hFval, abs_of_nonneg hFnn]
      calc (‖Φ (x + h - z) - Φ (x - z) - D (x - z) h‖ / ‖h‖) * ‖rieszKernel α z‖
          ≤ δc * ‖rieszKernel α z‖ := mul_le_mul_of_nonneg_right hquot (norm_nonneg _)
        _ < ε := by
            have hK0 : 0 ≤ ‖rieszKernel α z‖ := norm_nonneg _
            have hposden : 0 < 2 * (‖rieszKernel α z‖ + 1) := by positivity
            have h1 : ε * ‖rieszKernel α z‖ < ε * (2 * (‖rieszKernel α z‖ + 1)) := by
              apply mul_lt_mul_of_pos_left _ hε
              nlinarith
            have h2 : ε * ‖rieszKernel α z‖ / (2 * (‖rieszKernel α z‖ + 1)) < ε := by
              rw [div_lt_iff₀ hposden]
              linarith
            calc δc * ‖rieszKernel α z‖
                = ε * ‖rieszKernel α z‖ / (2 * (‖rieszKernel α z‖ + 1)) := by
                    simp only [δc]; ring
              _ < ε := h2
  have htend := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure Pos))
    (l := 𝓝 (0 : Pos)) (bound := bound) (F := F) (f := fun _ : Pos => (0 : ℝ))
    hFmeas hFbdd hbound_int hconvpoint
  rw [show (∫ z : Pos, (0 : ℝ)) = 0 from integral_zero _ _] at htend
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hbp : ∀ᶠ h : Pos in 𝓝 (0 : Pos), ‖h‖ ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : Pos) one_pos] with h hh
    exact (by simpa [Metric.mem_ball, dist_eq_norm] using hh : ‖h‖ < 1).le
  have hevε : ∀ᶠ h : Pos in 𝓝 (0 : Pos),
      dist (∫ z : Pos, F h z) (0 : ℝ) < ε :=
    (Metric.tendsto_nhds.mp htend) ε hε
  filter_upwards [hevε, hbp] with h hint hh1
  have hintabs : |∫ z : Pos, F h z| < ε := by
    simpa [Real.dist_eq] using hint
  have hint_nonneg : 0 ≤ ∫ z : Pos, F h z := by
    refine integral_nonneg fun z => ?_
    by_cases hzero : h = 0
    · subst hzero; simp [F]
    · have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hzero
      exact mul_nonneg (div_nonneg (norm_nonneg _) hhpos.le) (norm_nonneg _)
  have hintle : ∫ z : Pos, F h z < ε := (abs_lt.mp hintabs).2
  have hEqInt : (∫ z : Pos,
        ‖Φ (x + h - z) - Φ (x - z) - D (x - z) h‖ * ‖rieszKernel α z‖) =
      ‖h‖ * ∫ z : Pos, F h z := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      by_cases hzero : h = 0
      · subst hzero
        simp [F, D]
      · have hhpos : 0 < ‖h‖ := norm_pos_iff.mpr hzero
        simp only [F]
        rw [← mul_assoc, mul_div_cancel₀ _ hhpos.ne']
  calc ‖convJet α j Φ (x + h) - convJet α j Φ x - L h‖
      ≤ ∫ z : Pos, ‖Φ (x + h - z) - Φ (x - z) - D (x - z) h‖ * ‖rieszKernel α z‖ :=
        hnormR h
    _ = ‖h‖ * ∫ z : Pos, F h z := hEqInt
    _ ≤ ‖h‖ * ε := mul_le_mul_of_nonneg_left hintle.le (norm_nonneg _)
    _ = ε * ‖h‖ := by ring




end RieszChaos.I1
