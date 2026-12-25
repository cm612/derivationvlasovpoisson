module

public import ChaosF.Final.Proofs.WeaCBase
public import ChaosF.Section3.Proofs.CpCont

/-! # Part W2: `wea_c3`, the cut convolution against the density (Fubini and oddness; prefix `wc3_`). -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

theorem wc3_cont_f {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) : Continuous (f t) := by
  have h1 : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    hf.smooth.continuousOn
  have hm : MapsTo (fun z : Phase => (t, z)) univ (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    fun z _ => ⟨ht, mem_univ _⟩
  exact continuousOn_univ.1 (h1.comp (continuous_const.prodMk continuous_id).continuousOn hm)

theorem wc3_cont_vg {T pad K : ℝ} {φ : ℝ → Phase → ℝ} (hφ : WeakTest T pad K φ) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) : Continuous (fun z : Phase => velocityGrad φ t z) := by
  have h1 : ContDiff ℝ 1 (φ t) := (hφ.smooth_phase t ht).of_le (by norm_num)
  have hfun : (fun z : Phase => velocityGrad φ t z) = fun z : Phase =>
      (InnerProductSpace.toDual ℝ Pos).symm ((fderiv ℝ (φ t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
    funext z
    have hA : HasFDerivAt (fun v : Pos => (z.1, v)) (ContinuousLinearMap.inr ℝ Pos Pos) z.2 :=
      hasFDerivAt_prodMk_right z.1 z.2
    have hB : HasFDerivAt (φ t) (fderiv ℝ (φ t) (z.1, z.2)) (z.1, z.2) :=
      ((h1.differentiable (by norm_num)) (z.1, z.2)).hasFDerivAt
    have hd : fderiv ℝ (fun v : Pos => φ t (z.1, v)) z.2 =
        (fderiv ℝ (φ t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos) :=
      (hB.comp z.2 hA).fderiv
    unfold velocityGrad gradient
    rw [hd]
  rw [hfun]
  exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.comp
    ((h1.continuous_fderiv (by norm_num)).clm_comp continuous_const)

theorem wc3_J_meas {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f)
    (hφ : WeakTest T pad K φ) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    Measurable (testCurrent f φ t) := by
  have hF : Continuous (fun z : Phase => f t z • velocityGrad φ t z) :=
    (wc3_cont_f hf ht).smul (wc3_cont_vg hφ ht)
  have hS := hF.stronglyMeasurable.integral_prod_right' (ν := volume)
  exact hS.measurable

theorem wc3_core_neg (ζ : ℝ → ℝ) (ε : ℝ) (x : Pos) : coreForce ζ ε (-x) = -coreForce ζ ε x := by
  by_cases hx : x = 0
  · subst hx; simp [coreForce]
  · simp only [coreForce, neg_eq_zero, hx, if_false, norm_neg, smul_neg]

theorem wc3_ind_int {c : ℝ} (hc : 0 < c) (x : Pos) :
    Integrable (fun y : Pos => (ball x 1).indicator (fun y => ‖x - y‖ ^ (-2 : ℝ)) y +
      Real.exp (-(c * ‖y‖))) ∧
    ∫ y : Pos, ((ball x 1).indicator (fun y => ‖x - y‖ ^ (-2 : ℝ)) y + Real.exp (-(c * ‖y‖))) =
      4 * Real.pi + ∫ v : Pos, Real.exp (-(c * ‖v‖)) := by
  have hE : Integrable (fun y : Pos => Real.exp (-(c * ‖y‖))) :=
    CoulombCutoff.integrable_exp_neg_const_mul_norm hc
  refine ⟨(wcb_ind_int x).1.add hE, ?_⟩
  rw [integral_add (wcb_ind_int x).1 hE, (wcb_ind_int x).2]

/-- The pointwise bound of the integrand `K_eps(z.1 - y) . J(y) f(z)`. -/
theorem wc3_H_bound {ζ : ℝ → ℝ} {ε : ℝ} (hζ : Cutoff ζ) (hε : 0 < ε) {T pad C c K : ℝ}
    {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) (hφ : WeakTest T pad K φ) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (z : Phase) (y : Pos) :
    ‖inner ℝ (coreForce ζ ε (z.1 - y)) (testCurrent f φ t y) * f t z‖ ≤
      (K * C * ∫ v : Pos, Real.exp (-(c * ‖v‖))) * ‖f t z‖ *
        ((ball z.1 1).indicator (fun y => ‖z.1 - y‖ ^ (-2 : ℝ)) y + Real.exp (-(c * ‖y‖))) := by
  have hc : 0 < c := hf.c_pos
  have hK : 0 < K := hφ.K_pos
  have hC : 0 < C := hf.C_pos
  have hI : 0 ≤ ∫ v : Pos, Real.exp (-(c * ‖v‖)) := integral_nonneg (fun v => (Real.exp_pos _).le)
  have hJ := wcb_J_bound hf hφ ht y
  have hKy := wcb_coreForce_le hζ hε (z.1 - y)
  have hkm := wcb_kernel_major hc z.1 y
  rw [norm_mul]
  calc ‖inner ℝ (coreForce ζ ε (z.1 - y)) (testCurrent f φ t y)‖ * ‖f t z‖
      ≤ (‖z.1 - y‖ ^ (-2 : ℝ) * ((K * C * ∫ v : Pos, Real.exp (-(c * ‖v‖))) * Real.exp (-(c * ‖y‖)))) *
          ‖f t z‖ :=
        mul_le_mul_of_nonneg_right
          ((norm_inner_le_norm _ _).trans (mul_le_mul hKy hJ (norm_nonneg _)
            (Real.rpow_nonneg (norm_nonneg _) _))) (norm_nonneg _)
    _ = ((K * C * ∫ v : Pos, Real.exp (-(c * ‖v‖))) * ‖f t z‖) *
          (‖z.1 - y‖ ^ (-2 : ℝ) * Real.exp (-(c * ‖y‖))) := by ring
    _ ≤ ((K * C * ∫ v : Pos, Real.exp (-(c * ‖v‖))) * ‖f t z‖) *
          ((ball z.1 1).indicator (fun y => ‖z.1 - y‖ ^ (-2 : ℝ)) y + Real.exp (-(c * ‖y‖))) :=
        mul_le_mul_of_nonneg_left hkm
          (mul_nonneg (mul_nonneg (mul_nonneg hK.le hC.le) hI) (norm_nonneg _))
    _ = _ := by ring

/-- The joint integrand `H(z,y) = <K_eps(z.1 - y), J(y)> f(z)`. -/
noncomputable def wc3_H (ζ : ℝ → ℝ) (ε : ℝ) (f φ : ℝ → Phase → ℝ) (t : ℝ) (p : Phase × Pos) : ℝ :=
  inner ℝ (coreForce ζ ε (p.1.1 - p.2)) (testCurrent f φ t p.2) * f t p.1

theorem wc3_H_meas {ζ : ℝ → ℝ} {ε : ℝ} (hζ : Cutoff ζ) (hε : 0 < ε) {T pad C c K : ℝ}
    {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) (hφ : WeakTest T pad K φ) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) : Measurable (wc3_H ζ ε f φ t) := by
  have hcf : Measurable (fun p : Phase × Pos => coreForce ζ ε (p.1.1 - p.2)) :=
    (ChaosF.Proofs.cp_core_continuous hζ hε).measurable.comp ((measurable_fst.comp measurable_fst).sub measurable_snd)
  have hJ : Measurable (fun p : Phase × Pos => testCurrent f φ t p.2) :=
    (wc3_J_meas hf hφ ht).comp measurable_snd
  have hg : Measurable (fun p : Phase × Pos => f t p.1) :=
    (wc3_cont_f hf ht).measurable.comp measurable_fst
  exact (hcf.inner hJ).mul hg

theorem wc3_H_slice_int {ζ : ℝ → ℝ} {ε : ℝ} (hζ : Cutoff ζ) (hε : 0 < ε) {T pad C c K : ℝ}
    {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) (hφ : WeakTest T pad K φ) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (z : Phase) :
    Integrable (fun y : Pos => wc3_H ζ ε f φ t (z, y)) := by
  have hc : 0 < c := hf.c_pos
  have hF := (wc3_ind_int hc z.1).1
  have hmeas : Measurable (fun y : Pos => wc3_H ζ ε f φ t (z, y)) := by
    have h1 : Measurable (fun y : Pos => coreForce ζ ε (z.1 - y)) :=
      (ChaosF.Proofs.cp_core_continuous hζ hε).measurable.comp (measurable_const.sub measurable_id)
    have h2 : Measurable (fun y : Pos => inner ℝ (coreForce ζ ε (z.1 - y)) (testCurrent f φ t y)) :=
      h1.inner (wc3_J_meas hf hφ ht)
    have heq : (fun y : Pos => wc3_H ζ ε f φ t (z, y)) = fun y => inner ℝ (coreForce ζ ε (z.1 - y)) (testCurrent f φ t y) * f t z := rfl
    rw [heq]
    exact h2.mul_const _
  refine Integrable.mono' (hF.const_mul ((K * C * ∫ v : Pos, Real.exp (-(c * ‖v‖))) * ‖f t z‖))
    hmeas.aestronglyMeasurable (ae_of_all _ (fun y => ?_))
  exact wc3_H_bound hζ hε hf hφ ht z y

theorem wc3_wcf_int {ζ : ℝ → ℝ} {ε : ℝ} (hζ : Cutoff ζ) (hε : 0 < ε) {T pad C c : ℝ}
    {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (y : Pos) :
    Integrable (fun z : Phase => f t z • coreForce ζ ε (y - z.1)) := by
  have hc : 0 < c := hf.c_pos
  have hC : 0 < C := hf.C_pos
  have hE : Integrable (fun w : Pos => Real.exp (-(c * ‖w‖))) :=
    CoulombCutoff.integrable_exp_neg_const_mul_norm hc
  have hG : Integrable (fun z : Phase => ((ball y 1).indicator (fun w => ‖y - w‖ ^ (-2 : ℝ)) z.1 +
      Real.exp (-(c * ‖z.1‖))) * Real.exp (-(c * ‖z.2‖))) := by
    rw [Measure.volume_eq_prod]
    exact Integrable.mul_prod (wc3_ind_int hc y).1 hE
  refine Integrable.mono' (hG.const_mul C) ?_ (ae_of_all _ (fun z => ?_))
  · exact ((wc3_cont_f hf ht).smul
      ((ChaosF.Proofs.cp_core_continuous hζ hε).comp (continuous_const.sub continuous_fst))).aestronglyMeasurable
  · rw [norm_smul]
    have h1 := wcb_rho_pt hf ht z
    have h2 := wcb_coreForce_le hζ hε (y - z.1)
    have hkm := wcb_kernel_major hc y z.1
    have he2 : 0 ≤ Real.exp (-(c * ‖z.2‖)) := (Real.exp_pos _).le
    calc ‖f t z‖ * ‖coreForce ζ ε (y - z.1)‖
        ≤ (C * (Real.exp (-(c * ‖z.1‖)) * Real.exp (-(c * ‖z.2‖)))) * ‖y - z.1‖ ^ (-2 : ℝ) :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hC.le (by positivity))
      _ = C * (Real.exp (-(c * ‖z.2‖)) * (‖y - z.1‖ ^ (-2 : ℝ) * Real.exp (-(c * ‖z.1‖)))) := by ring
      _ ≤ C * (Real.exp (-(c * ‖z.2‖)) * ((ball y 1).indicator (fun w => ‖y - w‖ ^ (-2 : ℝ)) z.1 +
            Real.exp (-(c * ‖z.1‖)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkm he2) hC.le
      _ = C * (((ball y 1).indicator (fun w => ‖y - w‖ ^ (-2 : ℝ)) z.1 + Real.exp (-(c * ‖z.1‖))) *
            Real.exp (-(c * ‖z.2‖))) := by ring

theorem wc3_H_int {ζ : ℝ → ℝ} {ε : ℝ} (hζ : Cutoff ζ) (hε : 0 < ε) {T pad C c K : ℝ}
    {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) (hφ : WeakTest T pad K φ) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) :
    Integrable (wc3_H ζ ε f φ t) ((volume : Measure Phase).prod (volume : Measure Pos)) := by
  have hc : 0 < c := hf.c_pos
  have hC : 0 < C := hf.C_pos
  have hHm := wc3_H_meas hζ hε hf hφ ht
  rw [integrable_prod_iff hHm.aestronglyMeasurable]
  refine ⟨ae_of_all _ (fun z => wc3_H_slice_int hζ hε hf hφ ht z), ?_⟩
  have hnm : StronglyMeasurable (fun p : Phase × Pos => ‖wc3_H ζ ε f φ t p‖) :=
    hHm.norm.stronglyMeasurable
  have hmeas2 : AEStronglyMeasurable (fun z : Phase => ∫ y : Pos, ‖wc3_H ζ ε f φ t (z, y)‖) volume :=
    (hnm.integral_prod_right' (ν := volume)).aestronglyMeasurable
  refine Integrable.mono' (((hf.probability t ht).1.norm).const_mul
    ((K * C * ∫ v : Pos, Real.exp (-(c * ‖v‖))) * (4 * Real.pi + ∫ v : Pos, Real.exp (-(c * ‖v‖)))))
    hmeas2 (ae_of_all _ (fun z => ?_))
  have hnn : 0 ≤ ∫ y : Pos, ‖wc3_H ζ ε f φ t (z, y)‖ := integral_nonneg (fun y => norm_nonneg _)
  rw [Real.norm_of_nonneg hnn]
  have hle : ∫ y : Pos, ‖wc3_H ζ ε f φ t (z, y)‖ ≤
      ∫ y : Pos, (K * C * ∫ v : Pos, Real.exp (-(c * ‖v‖))) * ‖f t z‖ *
        ((ball z.1 1).indicator (fun w => ‖z.1 - w‖ ^ (-2 : ℝ)) y + Real.exp (-(c * ‖y‖))) :=
    integral_mono (wc3_H_slice_int hζ hε hf hφ ht z).norm ((wc3_ind_int hc z.1).1.const_mul _)
      (fun y => wc3_H_bound hζ hε hf hφ ht z y)
  rw [integral_const_mul, (wc3_ind_int hc z.1).2] at hle
  exact hle.trans (le_of_eq (by ring))

theorem wc3_slice_eq {ζ : ℝ → ℝ} {ε : ℝ} (hζ : Cutoff ζ) (hε : 0 < ε) {T pad C c : ℝ}
    {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (y : Pos) :
    ∫ z : Phase, wc3_H ζ ε f φ t (z, y) = -inner ℝ (testCurrent f φ t y) (weaCutField ζ ε f t y) := by
  unfold weaCutField
  rw [← integral_inner (wc3_wcf_int hζ hε hf ht y), ← integral_neg]
  refine integral_congr_ae (ae_of_all _ (fun z => ?_))
  show inner ℝ (coreForce ζ ε (z.1 - y)) (testCurrent f φ t y) * f t z =
    -inner ℝ (testCurrent f φ t y) (f t z • coreForce ζ ε (y - z.1))
  rw [inner_smul_right, ← neg_sub z.1 y, wc3_core_neg, inner_neg_right,
    real_inner_comm (coreForce ζ ε (z.1 - y)) (testCurrent f φ t y)]
  ring

theorem wc3_conv_eq {ζ : ℝ → ℝ} {ε : ℝ}
    {f φ : ℝ → Phase → ℝ} {t : ℝ} (z : Phase) :
    weaCutConv ζ ε (testCurrent f φ t) z.1 * f t z = ∫ y : Pos, wc3_H ζ ε f φ t (z, y) := by
  unfold weaCutConv
  rw [← integral_mul_const]
  rfl

/-- **`wea_c3`** (step (c3)): `int (K_eps * J) rho = - int J . E_eps` (Fubini on `Phase x Pos` and oddness). -/
theorem wea_c3 (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad C₀ c₀ K : ℝ) (ε : ℝ) (hε : 0 < ε)
    (f φ : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f) (hφ : WeakTest T pad K φ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ∫ z : Phase, weaCutConv ζ ε (testCurrent f φ t) z.1 * f t z =
      - ∫ y : Pos, inner ℝ (testCurrent f φ t y) (weaCutField ζ ε f t y) := by
  have htw : t ∈ paddedWindow T pad :=
    ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  have hHint := wc3_H_int hζ hε hf hφ htw
  calc ∫ z : Phase, weaCutConv ζ ε (testCurrent f φ t) z.1 * f t z
      = ∫ z : Phase, ∫ y : Pos, wc3_H ζ ε f φ t (z, y) :=
        integral_congr_ae (ae_of_all _ (fun z => wc3_conv_eq z))
    _ = ∫ y : Pos, ∫ z : Phase, wc3_H ζ ε f φ t (z, y) :=
        integral_integral_swap (f := fun z y => wc3_H ζ ε f φ t (z, y)) hHint
    _ = ∫ y : Pos, -inner ℝ (testCurrent f φ t y) (weaCutField ζ ε f t y) :=
        integral_congr_ae (ae_of_all _ (fun y => wc3_slice_eq hζ hε hf htw y))
    _ = _ := integral_neg _

end ChaosF
