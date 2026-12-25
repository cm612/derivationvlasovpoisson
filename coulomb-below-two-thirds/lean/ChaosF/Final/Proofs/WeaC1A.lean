module

public import ChaosF.Final.Proofs.WeaC3
public import ChaosF.Final.Proofs.WeaC4

/-! # Part W2: analytic lemmas for `wea_c1` (symmetry of the pair kernel, the Fubini identity for the current,
the centred integrals `F1`-`F3`, the mean identity; prefix `wc1_`). -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

theorem wc1_k_symm {ζ : ℝ → ℝ} {ε : ℝ} (A : Phase → Pos) (z w : Phase) :
    inner ℝ (coreForce ζ ε (z.1 - w.1)) (A z - A w) = inner ℝ (coreForce ζ ε (w.1 - z.1)) (A w - A z) := by
  rw [← neg_sub z.1 w.1, ← neg_sub (A z) (A w), wc3_core_neg, inner_neg_left, inner_neg_right, neg_neg]

theorem wc1_vec_slice {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f)
    (hφ : WeakTest T pad K φ) {t : ℝ} (ht : t ∈ paddedWindow T pad) (y : Pos) :
    Integrable (fun v : Pos => f t (y, v) • velocityGrad φ t (y, v)) := by
  have hc : 0 < c := hf.c_pos
  have hC : 0 < C := hf.C_pos
  have hE : Integrable (fun v : Pos => Real.exp (-(c * ‖v‖))) :=
    CoulombCutoff.integrable_exp_neg_const_mul_norm hc
  refine Integrable.mono' (hE.const_mul (K * C * Real.exp (-(c * ‖y‖)))) ?_ (ae_of_all _ (fun v => ?_))
  · exact (((wc3_cont_f hf ht).comp (continuous_const.prodMk continuous_id)).smul
      ((wc3_cont_vg hφ ht).comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · rw [norm_smul]
    have h1 := wcb_rho_pt hf ht (y, v)
    have h2 := wcb_vel_bound hφ ht (y, v)
    calc ‖f t (y, v)‖ * ‖velocityGrad φ t (y, v)‖
        ≤ (C * (Real.exp (-(c * ‖y‖)) * Real.exp (-(c * ‖v‖)))) * K :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hC.le (by positivity))
      _ = _ := by ring

theorem wc1_Jint {ζ : ℝ → ℝ} {ε : ℝ} (hζ : Cutoff ζ) (hε : 0 < ε) {T pad C c K : ℝ}
    {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) (hφ : WeakTest T pad K φ) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (x : Pos) :
    Integrable (fun w : Phase => inner ℝ (coreForce ζ ε (x - w.1)) (velocityGrad φ t w) * f t w) := by
  have hc : 0 < c := hf.c_pos
  have hC : 0 < C := hf.C_pos
  have hK : 0 < K := hφ.K_pos
  have hE : Integrable (fun w : Pos => Real.exp (-(c * ‖w‖))) :=
    CoulombCutoff.integrable_exp_neg_const_mul_norm hc
  have hG : Integrable (fun w : Phase => ((ball x 1).indicator (fun y => ‖x - y‖ ^ (-2 : ℝ)) w.1 +
      Real.exp (-(c * ‖w.1‖))) * Real.exp (-(c * ‖w.2‖))) := by
    rw [Measure.volume_eq_prod]
    exact Integrable.mul_prod (wc3_ind_int hc x).1 hE
  have hcont : Continuous (fun w : Phase => inner ℝ (coreForce ζ ε (x - w.1)) (velocityGrad φ t w) * f t w) := by
    have h1 : Continuous (fun w : Phase => coreForce ζ ε (x - w.1)) :=
      (ChaosF.Proofs.cp_core_continuous hζ hε).comp (continuous_const.sub continuous_fst)
    exact (h1.inner (wc3_cont_vg hφ ht)).mul (wc3_cont_f hf ht)
  refine Integrable.mono' (hG.const_mul (K * C)) hcont.aestronglyMeasurable (ae_of_all _ (fun w => ?_))
  rw [norm_mul]
  have h1 := wcb_rho_pt hf ht w
  have h2 := wcb_coreForce_le hζ hε (x - w.1)
  have h3 := wcb_vel_bound hφ ht w
  have hkm := wcb_kernel_major hc x w.1
  have he2 : 0 ≤ Real.exp (-(c * ‖w.2‖)) := (Real.exp_pos _).le
  have hr : 0 ≤ ‖x - w.1‖ ^ (-2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
  calc ‖inner ℝ (coreForce ζ ε (x - w.1)) (velocityGrad φ t w)‖ * ‖f t w‖
      ≤ (‖x - w.1‖ ^ (-2 : ℝ) * K) * (C * (Real.exp (-(c * ‖w.1‖)) * Real.exp (-(c * ‖w.2‖)))) :=
        mul_le_mul ((norm_inner_le_norm _ _).trans (mul_le_mul h2 h3 (norm_nonneg _) hr)) h1
          (norm_nonneg _) (mul_nonneg hr hK.le)
    _ = (K * C) * (Real.exp (-(c * ‖w.2‖)) * (‖x - w.1‖ ^ (-2 : ℝ) * Real.exp (-(c * ‖w.1‖)))) := by ring
    _ ≤ (K * C) * (Real.exp (-(c * ‖w.2‖)) * ((ball x 1).indicator (fun y => ‖x - y‖ ^ (-2 : ℝ)) w.1 +
          Real.exp (-(c * ‖w.1‖)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkm he2) (mul_nonneg hK.le hC.le)
    _ = _ := by ring

theorem wc1_Eint {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f)
    (hφ : WeakTest T pad K φ) {t : ℝ} (ht : t ∈ paddedWindow T pad) {E : Pos → Pos} (hEm : Measurable E)
    {CE : ℝ} (hEb : ∀ x, ‖E x‖ ≤ CE) :
    Integrable (fun w : Phase => inner ℝ (E w.1) (velocityGrad φ t w) * f t w) := by
  refine Integrable.mono' (((hf.probability t ht).1.norm).const_mul (CE * K)) ?_ (ae_of_all _ (fun w => ?_))
  · exact (((hEm.comp measurable_fst).inner (wc3_cont_vg hφ ht).measurable).mul
      (wc3_cont_f hf ht).measurable).aestronglyMeasurable
  · rw [norm_mul]
    have h1 := hEb w.1
    have h2 := wcb_vel_bound hφ ht w
    have h3 : ‖inner ℝ (E w.1) (velocityGrad φ t w)‖ ≤ CE * K :=
      (norm_inner_le_norm _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1))
    exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)

theorem wc1_E_meas {ζ : ℝ → ℝ} {ε : ℝ} (hζ : Cutoff ζ) (hε : 0 < ε) {T pad C c : ℝ}
    {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    Measurable (weaCutField ζ ε f t) := by
  have hcont : Continuous (fun p : Pos × Phase => f t p.2 • coreForce ζ ε (p.1 - p.2.1)) :=
    ((wc3_cont_f hf ht).comp continuous_snd).smul
      ((ChaosF.Proofs.cp_core_continuous hζ hε).comp (continuous_fst.sub (continuous_fst.comp continuous_snd)))
  have hS := hcont.stronglyMeasurable.integral_prod_right' (ν := volume)
  exact hS.measurable

theorem wc1_Jc_meas {ζ : ℝ → ℝ} {ε : ℝ} (hζ : Cutoff ζ) (hε : 0 < ε) {T pad C c K : ℝ}
    {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) (hφ : WeakTest T pad K φ) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) :
    Measurable (fun x : Pos => weaCutConv ζ ε (testCurrent f φ t) x) := by
  have hcf : Measurable (fun p : Pos × Pos => coreForce ζ ε (p.1 - p.2)) :=
    (ChaosF.Proofs.cp_core_continuous hζ hε).measurable.comp (measurable_fst.sub measurable_snd)
  have hJ : Measurable (fun p : Pos × Pos => testCurrent f φ t p.2) :=
    (wc3_J_meas hf hφ ht).comp measurable_snd
  have hI : Measurable (fun p : Pos × Pos => inner ℝ (coreForce ζ ε (p.1 - p.2)) (testCurrent f φ t p.2)) :=
    hcf.inner hJ
  have hS := hI.stronglyMeasurable.integral_prod_right' (ν := volume)
  exact hS.measurable

/-- Fubini for the current: `int <G(x), A(z)> f(z) dz = int <G(y), J(y)> dy`. -/
theorem wc1_fub {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f)
    (hφ : WeakTest T pad K φ) {t : ℝ} (ht : t ∈ paddedWindow T pad) (G : Pos → Pos)
    (hint : Integrable (fun w : Phase => inner ℝ (G w.1) (velocityGrad φ t w) * f t w)) :
    ∫ w : Phase, inner ℝ (G w.1) (velocityGrad φ t w) * f t w = ∫ y : Pos, inner ℝ (G y) (testCurrent f φ t y) := by
  have hint' := hint
  rw [Measure.volume_eq_prod] at hint' ⊢
  rw [integral_prod _ hint']
  refine integral_congr_ae (ae_of_all _ (fun y => ?_))
  dsimp only
  unfold testCurrent
  rw [← integral_inner (wc1_vec_slice hf hφ ht y)]
  refine integral_congr_ae (ae_of_all _ (fun v => ?_))
  dsimp only
  rw [inner_smul_right, mul_comm]

theorem wc1_F1 {ζ : ℝ → ℝ} {ε : ℝ} (hζ : Cutoff ζ) (hε : 0 < ε) {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) (hφ : WeakTest T pad K φ) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    ∫ w : Phase, inner ℝ (coreForce ζ ε (z.1 - w.1)) (velocityGrad φ t z - velocityGrad φ t w) * f t w =
      inner ℝ (velocityGrad φ t z) (weaCutField ζ ε f t z.1) - weaCutConv ζ ε (testCurrent f φ t) z.1 := by
  have hcont : Continuous (fun w : Phase => f t w • coreForce ζ ε (z.1 - w.1)) := by
    have h1 : Continuous (fun w : Phase => coreForce ζ ε (z.1 - w.1)) :=
      (ChaosF.Proofs.cp_core_continuous hζ hε).comp (continuous_const.sub continuous_fst)
    exact (wc3_cont_f hf ht).smul h1
  have hI1 : Integrable (fun w : Phase => inner ℝ (velocityGrad φ t z) (f t w • coreForce ζ ε (z.1 - w.1))) := by
    refine Integrable.mono' ((wc3_wcf_int hζ hε hf ht z.1).norm.const_mul ‖velocityGrad φ t z‖) ?_
      (ae_of_all _ (fun w => ?_))
    · exact (continuous_const.inner hcont).aestronglyMeasurable
    · exact norm_inner_le_norm _ _
  have hI2 := wc1_Jint hζ hε hf hφ ht z.1
  have hpt : ∀ w : Phase, inner ℝ (coreForce ζ ε (z.1 - w.1)) (velocityGrad φ t z - velocityGrad φ t w) * f t w =
      inner ℝ (velocityGrad φ t z) (f t w • coreForce ζ ε (z.1 - w.1)) -
        inner ℝ (coreForce ζ ε (z.1 - w.1)) (velocityGrad φ t w) * f t w := by
    intro w
    rw [inner_sub_right, inner_smul_right, real_inner_comm (coreForce ζ ε (z.1 - w.1)) (velocityGrad φ t z)]
    ring
  have hfub : ∫ w : Phase, inner ℝ (coreForce ζ ε (z.1 - w.1)) (velocityGrad φ t w) * f t w =
      weaCutConv ζ ε (testCurrent f φ t) z.1 :=
    wc1_fub hf hφ ht (fun y => coreForce ζ ε (z.1 - y)) hI2
  rw [integral_congr_ae (ae_of_all _ hpt), integral_sub hI1 hI2, hfub,
    integral_inner (wc3_wcf_int hζ hε hf ht z.1)]
  rfl

theorem wc1_F2 {ζ : ℝ → ℝ} {ε : ℝ} (hζ : Cutoff ζ) (hε : 0 < ε) {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) (hφ : WeakTest T pad K φ) {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) :
    ∫ w : Phase, inner ℝ (coreForce ζ ε (w.1 - z.1)) (velocityGrad φ t w - velocityGrad φ t z) * f t w =
      inner ℝ (velocityGrad φ t z) (weaCutField ζ ε f t z.1) - weaCutConv ζ ε (testCurrent f φ t) z.1 := by
  rw [← wc1_F1 hζ hε hf hφ ht z]
  refine integral_congr_ae (ae_of_all _ (fun w => ?_))
  dsimp only
  rw [wc1_k_symm (ζ := ζ) (ε := ε) (velocityGrad φ t) z w]

theorem wc1_F3 {ζ : ℝ → ℝ} {ε : ℝ} (hζ : Cutoff ζ) (hε : 0 < ε) {T pad C c K : ℝ} {f φ : ℝ → Phase → ℝ}
    (hf : ChaosData T pad C c f) (hφ : WeakTest T pad K φ) {t : ℝ} (ht : t ∈ paddedWindow T pad) :
    ∫ w : Phase, ∫ w' : Phase, inner ℝ (coreForce ζ ε (w.1 - w'.1)) (velocityGrad φ t w - velocityGrad φ t w') *
        f t w * f t w' =
      ∫ w : Phase, (inner ℝ (velocityGrad φ t w) (weaCutField ζ ε f t w.1) -
        weaCutConv ζ ε (testCurrent f φ t) w.1) * f t w := by
  refine integral_congr_ae (ae_of_all _ (fun w => ?_))
  have hs : ∀ w' : Phase, inner ℝ (coreForce ζ ε (w.1 - w'.1)) (velocityGrad φ t w - velocityGrad φ t w') *
      f t w * f t w' = (inner ℝ (coreForce ζ ε (w.1 - w'.1)) (velocityGrad φ t w - velocityGrad φ t w') *
      f t w') * f t w := fun w' => by ring
  simp only [hs]
  rw [integral_mul_const, wc1_F1 hζ hε hf hφ ht w]

theorem wc1_mean {ζ : ℝ → ℝ} {ε : ℝ} (hζ : Cutoff ζ) (hε : 0 < ε) (hε1 : ε ≤ 1) {T pad C₀ c₀ K : ℝ}
    (hT : 0 < T) (hpad : 0 < pad) {f φ : ℝ → Phase → ℝ} (hf : ChaosData T pad C₀ c₀ f)
    (hφ : WeakTest T pad K φ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ w : Phase, (inner ℝ (velocityGrad φ t w) (weaCutField ζ ε f t w.1) -
        weaCutConv ζ ε (testCurrent f φ t) w.1) * f t w =
      -2 * ∫ z : Phase, weaCutConv ζ ε (testCurrent f φ t) z.1 * f t z := by
  have htw : t ∈ paddedWindow T pad :=
    ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  obtain ⟨C, _, hC⟩ := wea_c4 ζ hζ T pad C₀ c₀ K hT hpad
  have hEb : ∀ x, ‖weaCutField ζ ε f t x‖ ≤ C := fun x => (hC f hf φ hφ ε hε hε1 t ht x).1
  have hJb : ∀ x, |weaCutConv ζ ε (testCurrent f φ t) x| ≤ C := fun x => (hC f hf φ hφ ε hε hε1 t ht x).2
  have hEm := wc1_E_meas hζ hε hf htw
  have hJm := wc1_Jc_meas hζ hε hf hφ htw
  have hI1 := wc1_Eint hf hφ htw hEm hEb
  have hI2 : Integrable (fun w : Phase => weaCutConv ζ ε (testCurrent f φ t) w.1 * f t w) := by
    refine Integrable.mono' ((hf.probability t htw).1.norm.const_mul C) ?_ (ae_of_all _ (fun w => ?_))
    · exact ((hJm.comp measurable_fst).mul (wc3_cont_f hf htw).measurable).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hJb w.1) (norm_nonneg _)
  have hsplit : ∫ w : Phase, (inner ℝ (velocityGrad φ t w) (weaCutField ζ ε f t w.1) -
      weaCutConv ζ ε (testCurrent f φ t) w.1) * f t w =
      (∫ w : Phase, inner ℝ (weaCutField ζ ε f t w.1) (velocityGrad φ t w) * f t w) -
        ∫ w : Phase, weaCutConv ζ ε (testCurrent f φ t) w.1 * f t w := by
    have hpt : ∀ w : Phase, (inner ℝ (velocityGrad φ t w) (weaCutField ζ ε f t w.1) -
        weaCutConv ζ ε (testCurrent f φ t) w.1) * f t w =
        inner ℝ (weaCutField ζ ε f t w.1) (velocityGrad φ t w) * f t w -
          weaCutConv ζ ε (testCurrent f φ t) w.1 * f t w := by
      intro w
      rw [real_inner_comm (weaCutField ζ ε f t w.1) (velocityGrad φ t w)]
      ring
    rw [integral_congr_ae (ae_of_all _ hpt)]
    exact integral_sub hI1 hI2
  have hfub : ∫ w : Phase, inner ℝ (weaCutField ζ ε f t w.1) (velocityGrad φ t w) * f t w =
      ∫ y : Pos, inner ℝ (weaCutField ζ ε f t y) (testCurrent f φ t y) :=
    wc1_fub hf hφ htw (weaCutField ζ ε f t) hI1
  have hcomm : ∫ y : Pos, inner ℝ (weaCutField ζ ε f t y) (testCurrent f φ t y) =
      ∫ y : Pos, inner ℝ (testCurrent f φ t y) (weaCutField ζ ε f t y) :=
    integral_congr_ae (ae_of_all _ (fun y => real_inner_comm _ _))
  have hc3 := wea_c3 ζ hζ T pad C₀ c₀ K ε hε f φ hf hφ t ht
  linarith [hsplit, hfub, hcomm, hc3]

end ChaosF
