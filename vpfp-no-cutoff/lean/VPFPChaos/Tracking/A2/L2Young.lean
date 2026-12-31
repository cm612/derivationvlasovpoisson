module

public import VPFPChaos.Tracking.A2.L2DerivW

/-!
# A2: the weighted Jensen and Young inequalities for `R = φ_a * Q`

We prove `‖φ_a * Q‖₂ ≤ ‖Q‖₂` by Jensen's inequality against the probability
density `φ_a` and Fubini.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise
open VPFPChaos.Tracking.Interface

/-- Weighted Jensen inequality: for a probability density `w`, the square of the
weighted mean of `q` is bounded by the weighted mean of `q²`. -/
lemma trkA2_sq_weighted_integral_le {w q : Pos → ℝ}
    (hw_nonneg : ∀ t : Pos, 0 ≤ w t) (hw_mass : ∫ t : Pos, w t = 1)
    (hw_int : Integrable w (volume : Measure Pos))
    (hwq_int : Integrable (fun t : Pos => w t * q t) (volume : Measure Pos))
    (hwq2_int : Integrable (fun t : Pos => w t * q t ^ 2) (volume : Measure Pos)) :
    (∫ t : Pos, w t * q t) ^ 2 ≤ ∫ t : Pos, w t * q t ^ 2 := by
  let m : ℝ := ∫ t : Pos, w t * q t
  have h_expand_int : Integrable (fun t : Pos => w t * (q t - m) ^ 2)
      (volume : Measure Pos) := by
    have h1 : (fun t : Pos => w t * (q t - m) ^ 2) =
        fun t : Pos => w t * q t ^ 2 - (2 * m) * (w t * q t) + m ^ 2 * w t := by
      funext t
      ring
    rw [h1]
    exact (hwq2_int.sub (hwq_int.const_mul (2 * m))).add (hw_int.const_mul (m ^ 2))
  have h_nonneg : 0 ≤ ∫ t : Pos, w t * (q t - m) ^ 2 := by
    refine integral_nonneg ?_
    intro t
    exact mul_nonneg (hw_nonneg t) (sq_nonneg _)
  have h_int_eq : ∫ t : Pos, w t * (q t - m) ^ 2 =
      (∫ t : Pos, w t * q t ^ 2) - m ^ 2 := by
    have hi2 : Integrable (fun t : Pos => (2 * m) * (w t * q t)) (volume : Measure Pos) :=
      hwq_int.const_mul (2 * m)
    have hi3 : Integrable (fun t : Pos => m ^ 2 * w t) (volume : Measure Pos) :=
      hw_int.const_mul (m ^ 2)
    have hA : Integrable (fun t : Pos => w t * q t ^ 2 -
        (2 * m) * (w t * q t)) (volume : Measure Pos) := hwq2_int.sub hi2
    have hEq : (fun t : Pos => w t * (q t - m) ^ 2) =
        fun t : Pos => (w t * q t ^ 2 - (2 * m) * (w t * q t)) + m ^ 2 * w t := by
      funext t
      ring
    rw [hEq, integral_add hA hi3, integral_sub hwq2_int hi2,
      integral_const_mul, integral_const_mul]
    have hm : (∫ t : Pos, w t * q t) = m := rfl
    rw [hm, hw_mass]
    ring
  linarith

/-- A continuous compactly supported vector field has square-integrable norm. -/
lemma trkA2_integrable_norm_sq_of_cont_compact {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Pos → F} (hcont : Continuous f) (hcs : HasCompactSupport f) :
    Integrable (fun y : Pos => ‖f y‖ ^ 2) (volume : Measure Pos) := by
  have hcont2 : Continuous (fun y : Pos => ‖f y‖ ^ 2) := hcont.norm.pow 2
  have hcs2 : HasCompactSupport (fun y : Pos => ‖f y‖ ^ 2) :=
    hcs.comp_left (g := fun v : F => ‖v‖ ^ 2) (by simp)
  exact trkA2_integrable_of_continuous_compactSupport hcont2 hcs2

/-- `R = φ_a * Q` written with the convolution variable on the right. -/
lemma trkA2_R_apply_swap {φ : Pos → ℝ} (a : ℝ) (Q : Pos → Pos) (y : Pos) :
    trkA2_R φ a Q y =
      ∫ t : Pos, trkA2_phiA φ a t • Q (y - t) := by
  rw [trkA2_R_apply]
  simpa [sub_sub_cancel] using
    (integral_sub_left_eq_self (μ := (volume : Measure Pos))
      (fun z : Pos => trkA2_phiA φ a z • Q (y - z)) y)

/-- Pointwise Jensen bound for `R = φ_a * Q`. -/
lemma trkA2_R_energy_pointwise {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q)
    (y : Pos) :
    ‖trkA2_R φ a Q y‖ ^ 2 ≤
      ∫ t : Pos, trkA2_phiA φ a t * ‖Q (y - t)‖ ^ 2 := by
  have hphi_nonneg : ∀ t : Pos, 0 ≤ trkA2_phiA φ a t := trkA2_phiA_nonneg hφ ha.le
  have hphi_mass : ∫ t : Pos, trkA2_phiA φ a t = 1 := trkA2_phiA_integral hφ ha
  have hphi_int : Integrable (trkA2_phiA φ a) := trkA2_phiA_integrable hφ ha
  have hphi_cs : HasCompactSupport (trkA2_phiA φ a) := trkA2_phiA_hasCompactSupport hφ ha
  have hphi_cont : Continuous (trkA2_phiA φ a) := (trkA2_phiA_contDiff hφ a).continuous
  have hQ_cont : Continuous Q := hQ.continuous
  have hq_cont : Continuous (fun t : Pos => ‖Q (y - t)‖) :=
    hQ_cont.norm.comp (continuous_const.sub continuous_id)
  have hq2_cont : Continuous (fun t : Pos => ‖Q (y - t)‖ ^ 2) := hq_cont.pow 2
  have hwq_int : Integrable (fun t : Pos => trkA2_phiA φ a t * ‖Q (y - t)‖) :=
    trkA2_integrable_mul_compact hphi_cont hphi_cs hq_cont
  have hwq2_int : Integrable (fun t : Pos =>
      trkA2_phiA φ a t * ‖Q (y - t)‖ ^ 2) :=
    trkA2_integrable_mul_compact hphi_cont hphi_cs hq2_cont
  have hnorm_le : ‖trkA2_R φ a Q y‖ ≤
      ∫ t : Pos, trkA2_phiA φ a t * ‖Q (y - t)‖ := by
    rw [trkA2_R_apply_swap a Q y]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hphi_nonneg t)]
  have hjensen := trkA2_sq_weighted_integral_le (w := trkA2_phiA φ a)
    (q := fun t : Pos => ‖Q (y - t)‖) hphi_nonneg hphi_mass hphi_int hwq_int hwq2_int
  calc ‖trkA2_R φ a Q y‖ ^ 2
      ≤ (∫ t : Pos, trkA2_phiA φ a t * ‖Q (y - t)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ ≤ ∫ t : Pos, trkA2_phiA φ a t * ‖Q (y - t)‖ ^ 2 := hjensen

/-- Integrability of the pointwise majorant in `trkA2_R_energy_pointwise`. -/
lemma trkA2_majorant_integrable {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) :
    Integrable (fun y : Pos => ∫ t : Pos,
      trkA2_phiA φ a t * ‖Q (y - t)‖ ^ 2) (volume : Measure Pos) := by
  have hphi_int : Integrable (trkA2_phiA φ a) := trkA2_phiA_integrable hφ ha
  have hphi_cs : HasCompactSupport (trkA2_phiA φ a) := trkA2_phiA_hasCompactSupport hφ ha
  let H : Pos → ℝ := fun z => ‖Q z‖ ^ 2
  have hQ_cont : Continuous Q := hQ.continuous
  have hH_cont : Continuous H := hQ_cont.norm.pow 2
  have hH_cs : HasCompactSupport H :=
    hQs.comp_left (g := fun v : Pos => ‖v‖ ^ 2) (by simp)
  have hg_eq : (fun y : Pos => ∫ t : Pos,
        trkA2_phiA φ a t * ‖Q (y - t)‖ ^ 2) =
      MeasureTheory.convolution (trkA2_phiA φ a) H
        (ContinuousLinearMap.mul ℝ ℝ) (volume : Measure Pos) := by
    funext y
    rw [MeasureTheory.convolution_mul]
  rw [hg_eq]
  exact (HasCompactSupport.continuous_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) (μ := (volume : Measure Pos))
    hH_cs hphi_int.locallyIntegrable hH_cont).integrable_of_hasCompactSupport
    (HasCompactSupport.convolution (ContinuousLinearMap.mul ℝ ℝ)
      (μ := (volume : Measure Pos)) hphi_cs hH_cs)

/-- Fubini evaluation of the majorant integral. -/
lemma trkA2_majorant_integral {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) :
    ∫ y : Pos, (∫ t : Pos, trkA2_phiA φ a t * ‖Q (y - t)‖ ^ 2) =
      ∫ y : Pos, ‖Q y‖ ^ 2 := by
  have hphi_mass : ∫ t : Pos, trkA2_phiA φ a t = 1 := trkA2_phiA_integral hφ ha
  have hphi_cont : Continuous (trkA2_phiA φ a) := (trkA2_phiA_contDiff hφ a).continuous
  have hQ_cont : Continuous Q := hQ.continuous
  let F : Pos → Pos → ℝ := fun y t => trkA2_phiA φ a t * ‖Q (y - t)‖ ^ 2
  have hF_cont : Continuous F.uncurry := by
    have h1 : Continuous (fun p : Pos × Pos => trkA2_phiA φ a p.2) :=
      hphi_cont.comp continuous_snd
    have h2 : Continuous (fun p : Pos × Pos => ‖Q (p.1 - p.2)‖ ^ 2) :=
      (hQ_cont.comp (continuous_fst.sub continuous_snd)).norm.pow 2
    exact h1.mul h2
  obtain ⟨RQ, hRQ0, hRQ⟩ : ∃ RQ : ℝ, 0 ≤ RQ ∧ ∀ z : Pos, Q z ≠ 0 → ‖z‖ ≤ RQ := by
    obtain ⟨R0, hR0⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Pos)).mp
      hQs.isCompact.isBounded
    refine ⟨max R0 0, le_max_right _ _, fun z hz => ?_⟩
    have hmem : z ∈ tsupport Q := subset_closure hz
    have hzle : ‖z‖ ≤ R0 := by
      have h := hR0 hmem
      simpa [mem_closedBall, dist_zero_right] using h
    exact hzle.trans (le_max_left _ _)
  have hF_cs : HasCompactSupport F.uncurry := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Pos) (RQ + a / 2) |>.prod
        (isCompact_closedBall (0 : Pos) (a / 2))) ?_
    rintro ⟨y, t⟩ hmem
    have hne : trkA2_phiA φ a t * ‖Q (y - t)‖ ^ 2 ≠ 0 := hmem
    have ht_ne : trkA2_phiA φ a t ≠ 0 := left_ne_zero_of_mul hne
    have hQ_ne : ‖Q (y - t)‖ ^ 2 ≠ 0 := right_ne_zero_of_mul hne
    have hQnz : Q (y - t) ≠ 0 := by
      intro h0
      exact hQ_ne (by simp [h0])
    have ht_le : ‖t‖ ≤ a / 2 := by
      have hmem_t := trkA2_phiA_support_subset hφ ha (Function.mem_support.mpr ht_ne)
      simpa [mem_closedBall, dist_zero_right] using hmem_t
    have hyz_le : ‖y - t‖ ≤ RQ := hRQ (y - t) hQnz
    have hy_le : ‖y‖ ≤ RQ + a / 2 := by
      have h1 : ‖y‖ ≤ ‖y - t‖ + ‖t‖ := by
        calc ‖y‖ = ‖(y - t) + t‖ := by rw [sub_add_cancel]
          _ ≤ ‖y - t‖ + ‖t‖ := norm_add_le _ _
      linarith
    exact ⟨by simpa [mem_closedBall, dist_zero_right] using hy_le,
      by simpa [mem_closedBall, dist_zero_right] using ht_le⟩
  have hswap := integral_integral_swap_of_hasCompactSupport (f := F)
    (μ := (volume : Measure Pos)) (ν := (volume : Measure Pos)) hF_cont hF_cs
  let H : Pos → ℝ := fun z => ‖Q z‖ ^ 2
  calc ∫ y : Pos, (∫ t : Pos, trkA2_phiA φ a t * ‖Q (y - t)‖ ^ 2)
      = ∫ y : Pos, ∫ t : Pos, F y t := rfl
    _ = ∫ t : Pos, ∫ y : Pos, F y t := hswap
    _ = ∫ t : Pos, ∫ y : Pos, trkA2_phiA φ a t * H (y - t) := rfl
    _ = ∫ t : Pos, trkA2_phiA φ a t * ∫ y : Pos, H (y - t) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        rw [← integral_const_mul]
    _ = ∫ t : Pos, trkA2_phiA φ a t * ∫ y : Pos, H y := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        rw [integral_sub_right_eq_self (fun y : Pos => H y) t]
    _ = (∫ t : Pos, trkA2_phiA φ a t) * (∫ y : Pos, H y) := by
        rw [integral_mul_const]
    _ = ∫ y : Pos, ‖Q y‖ ^ 2 := by rw [hphi_mass, one_mul]

/-- **Young's inequality in `L²`**: `‖φ_a * Q‖₂ ≤ ‖Q‖₂`. -/
theorem trkA2_R_energy_le {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {Q : Pos → Pos} (hQ : ContDiff ℝ 1 Q) (hQs : HasCompactSupport Q) :
    ∫ y : Pos, ‖trkA2_R φ a Q y‖ ^ 2 ≤ ∫ y : Pos, ‖Q y‖ ^ 2 := by
  have hR_cont : Continuous (trkA2_R φ a Q) := trkA2_R_continuous hφ hQ hQs
  have hR_cs : HasCompactSupport (trkA2_R φ a Q) := trkA2_R_hasCompactSupport hφ ha hQs
  have hR_sq_int : Integrable (fun y : Pos => ‖trkA2_R φ a Q y‖ ^ 2) :=
    trkA2_integrable_norm_sq_of_cont_compact hR_cont hR_cs
  have hmaj_int := trkA2_majorant_integrable hφ ha hQ hQs
  have hmono : ∫ y : Pos, ‖trkA2_R φ a Q y‖ ^ 2 ≤
      ∫ y : Pos, (∫ t : Pos, trkA2_phiA φ a t * ‖Q (y - t)‖ ^ 2) :=
    integral_mono hR_sq_int hmaj_int fun y => trkA2_R_energy_pointwise hφ ha hQ hQs y
  rwa [trkA2_majorant_integral hφ ha hQ hQs] at hmono

end VPFPChaos.Tracking.A2
