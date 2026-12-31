module

public import VPFPChaos.Tracking.A2.Basic
public import CoulombCutoff.Infra.Potential.Derivative
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# A2: distributional-kernel identity for the second Riesz kernel

We identify the frozen kernel `trkA2_DKernel` with the derivative of the mollified
Coulomb field `K * φ_a`, and (for smooth compactly supported vector fields) move the
derivative onto the vector field by integration by parts.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- `coulombKernel 1` is the Coulomb force `kC`. -/
lemma trkA2_coulombKernel_one (x : Pos) : CoulombCutoff.coulombKernel 1 x = kC x := by
  simp [CoulombCutoff.coulombKernel, kC]

/-- The mollified Coulomb field `K_a = K * φ_a`. -/
noncomputable def trkA2_K (φ : Pos → ℝ) (a : ℝ) (x : Pos) : Pos :=
  CoulombCutoff.kernelConv 1 (trkA2_phiA φ a) x

/-- The second Riesz kernel is the Fréchet derivative of the mollified field `K_a`. -/
theorem trkA2_DKernel_eq_fderiv {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a)
    (x v : Pos) :
    trkA2_DKernel φ a x v = fderiv ℝ (trkA2_K φ a) x v := by
  obtain ⟨R, hR⟩ := trkA2_phiA_bound hφ ha
  obtain ⟨R₁, hR₁⟩ := trkA2_phiA_fderiv_bound hφ ha
  have hρ : ContDiff ℝ 1 (trkA2_phiA φ a) :=
    (trkA2_phiA_contDiff hφ a).of_le (by simp)
  have hint : Integrable (trkA2_phiA φ a) := trkA2_phiA_integrable hφ ha
  have hint' : Integrable (fun y : Pos => fderiv ℝ (trkA2_phiA φ a) y) :=
    trkA2_phiA_fderiv_integrable hφ ha
  unfold trkA2_DKernel trkA2_K
  rw [CoulombCutoff.fderiv_kernelConv_apply 1 hρ hint hint' hR hR₁ x v]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [trkA2_coulombKernel_one]

/-- The mollified field `K_a` is differentiable everywhere. -/
lemma trkA2_K_differentiableAt {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) (x : Pos) : DifferentiableAt ℝ (trkA2_K φ a) x := by
  obtain ⟨R, hR⟩ := trkA2_phiA_bound hφ ha
  obtain ⟨R₁, hR₁⟩ := trkA2_phiA_fderiv_bound hφ ha
  have hρ : ContDiff ℝ 1 (trkA2_phiA φ a) :=
    (trkA2_phiA_contDiff hφ a).of_le (by simp)
  have hint : Integrable (trkA2_phiA φ a) := trkA2_phiA_integrable hφ ha
  have hint' : Integrable (fun y : Pos => fderiv ℝ (trkA2_phiA φ a) y) :=
    trkA2_phiA_fderiv_integrable hφ ha
  obtain ⟨L, hL, -⟩ :=
    CoulombCutoff.hasFDerivAt_kernelConv 1 hρ hint hint' hR hR₁ x
  exact hL.differentiableAt

/-- Norm of `kC` in terms of the inverse square of the norm. -/
lemma trkA2_kC_norm (y : Pos) : ‖kC y‖ = ‖y‖ ^ (-(2 : ℝ)) := by
  rw [← trkA2_coulombKernel_one y, CoulombCutoff.norm_coulombKernel_eq]
  norm_num

/-- On a ball centered at `w`, the integral of `|x - w|^{-2}` is `4π r`. -/
lemma trkA2_integral_kC_ball_center (r : ℝ) (hr : 0 < r) (w : Pos) :
    (∫ x in ball w r, ‖kC (x - w)‖) = 4 * Real.pi * r := by
  let F : Pos → ℝ := fun u => ‖kC u‖
  have hshift : (∫ x in ball w r, F (x - w)) =
      ∫ x, (ball (0 : Pos) r).indicator F (x - w) := by
    rw [← integral_indicator measurableSet_ball]
    congr 1
    funext x
    by_cases hx : x ∈ ball w r
    · have hx' : x - w ∈ ball (0 : Pos) r := by
        simpa [mem_ball, dist_eq_norm] using hx
      simp [indicator_of_mem hx, indicator_of_mem hx']
    · have hx' : x - w ∉ ball (0 : Pos) r := by
        rw [mem_ball, dist_eq_norm] at hx
        simpa [mem_ball, dist_eq_norm] using hx
      simp [indicator_of_notMem hx, indicator_of_notMem hx']
  rw [hshift, integral_sub_right_eq_self]
  rw [integral_indicator measurableSet_ball]
  have h4 : (∫ u in ball (0 : Pos) r, F u) =
      ∫ u in ball (0 : Pos) r, ‖CoulombCutoff.coulombKernel 1 u‖ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    change ‖kC u‖ = ‖CoulombCutoff.coulombKernel 1 u‖
    rw [trkA2_coulombKernel_one]
  rw [h4, CoulombCutoff.integral_norm_coulombKernel_ball 1 hr]
  norm_num

/-- Integrability of `|x - w|^{-2}` on a ball centered at `w`. -/
lemma trkA2_integrableOn_kC_ball_center (r : ℝ) (hr : 0 < r) (w : Pos) :
    IntegrableOn (fun x : Pos => ‖kC (x - w)‖) (ball w r) := by
  have hbaseOn : IntegrableOn (fun u : Pos => ‖kC u‖) (ball (0 : Pos) r) := by
    have h0 : IntegrableOn (fun u : Pos => ‖CoulombCutoff.coulombKernel 1 u‖) (ball (0 : Pos) r) :=
      (CoulombCutoff.integrableOn_coulombKernel_ball 1 hr).norm
    exact IntegrableOn.congr_fun h0 (fun u _ => by rw [trkA2_coulombKernel_one]) measurableSet_ball
  have hbase : Integrable (fun u : Pos => (ball (0 : Pos) r).indicator (fun u => ‖kC u‖) u) :=
    (integrable_indicator_iff measurableSet_ball).mpr hbaseOn
  have hcomp : Integrable (fun x : Pos =>
      (ball (0 : Pos) r).indicator (fun u => ‖kC u‖) (x - w)) :=
    hbase.comp_sub_right w
  refine (integrable_indicator_iff measurableSet_ball).mp ?_
  refine hcomp.congr ?_
  filter_upwards with x
  by_cases hx : x ∈ ball w r
  · have hx' : x - w ∈ ball (0 : Pos) r := by
      simpa [mem_ball, dist_eq_norm] using hx
    simp [indicator_of_mem hx, indicator_of_mem hx']
  · have hx' : x - w ∉ ball (0 : Pos) r := by
      rw [mem_ball, dist_eq_norm] at hx
      simpa [mem_ball, dist_eq_norm] using hx
    simp [indicator_of_notMem hx, indicator_of_notMem hx']

/-- Integrability of `|w - x|^{-2}` on the ball `B(0,a)`. -/
lemma trkA2_integrableOn_kC_ball {a : ℝ} (ha : 0 < a) (w : Pos) :
    IntegrableOn (fun x : Pos => ‖kC (w - x)‖) (ball (0 : Pos) a) := by
  have hbig : IntegrableOn (fun x : Pos => ‖kC (x - w)‖) (ball w (a + ‖w‖)) :=
    trkA2_integrableOn_kC_ball_center (a + ‖w‖) (by positivity) w
  have hsub : ball (0 : Pos) a ⊆ ball w (a + ‖w‖) := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx
    have hx' : ‖x‖ < a := by simpa using hx
    rw [mem_ball, dist_eq_norm]
    calc ‖x - w‖ ≤ ‖x‖ + ‖w‖ := norm_sub_le x w
      _ < a + ‖w‖ := by linarith
  have hmono : IntegrableOn (fun x : Pos => ‖kC (x - w)‖) (ball (0 : Pos) a) :=
    hbig.mono_set hsub
  refine IntegrableOn.congr_fun hmono ?_ measurableSet_ball
  intro x _
  change ‖kC (x - w)‖ = ‖kC (w - x)‖
  rw [trkA2_kC_norm, trkA2_kC_norm, norm_sub_rev]

/-- Uniform bound of the singular kernel mass on a mollifier ball. -/
lemma trkA2_integral_kC_mollBall_le {a : ℝ} (ha : 0 < a) (w : Pos) :
    (∫ x in ball (0 : Pos) (a / 2), ‖kC (w - x)‖) ≤ 6 * Real.pi * a := by
  have ha2 : 0 < a / 2 := by positivity
  have hfun : (fun x : Pos => ‖kC (w - x)‖) = fun x => ‖kC (x - w)‖ := by
    funext x
    rw [trkA2_kC_norm, trkA2_kC_norm, norm_sub_rev]
  rw [hfun]
  by_cases hw : ‖w‖ ≤ a
  · have hsub : ball (0 : Pos) (a / 2) ⊆ ball w (3 * a / 2) := by
      intro x hx
      rw [mem_ball, dist_eq_norm] at hx
      have hx' : ‖x‖ < a / 2 := by simpa using hx
      rw [mem_ball, dist_eq_norm]
      calc ‖x - w‖ ≤ ‖x‖ + ‖w‖ := norm_sub_le x w
        _ < a / 2 + a := add_lt_add_of_lt_of_le hx' hw
        _ = 3 * a / 2 := by ring
    have hmono : (∫ x in ball (0 : Pos) (a / 2), ‖kC (x - w)‖) ≤
        ∫ x in ball w (3 * a / 2), ‖kC (x - w)‖ := by
      refine setIntegral_mono_set ?_ ?_ (Filter.Eventually.of_forall fun x hx => hsub hx)
      · exact trkA2_integrableOn_kC_ball_center (3 * a / 2) (by positivity) w
      · exact Filter.Eventually.of_forall fun x => norm_nonneg _
    refine hmono.trans ?_
    rw [trkA2_integral_kC_ball_center (3 * a / 2) (by positivity)]
    nlinarith [Real.pi_pos]
  · have hw' : a < ‖w‖ := lt_of_not_ge hw
    have hpt : ∀ x : Pos, x ∈ ball (0 : Pos) (a / 2) → ‖kC (x - w)‖ ≤ 4 / a ^ 2 := by
      intro x hx
      rw [mem_ball, dist_eq_norm] at hx
      have hx' : ‖x‖ < a / 2 := by simpa using hx
      have hge : a / 2 ≤ ‖x - w‖ := by
        have h1 : ‖w‖ ≤ ‖w - x‖ + ‖x‖ := by
          calc ‖w‖ = ‖(w - x) + x‖ := by rw [sub_add_cancel]
            _ ≤ ‖w - x‖ + ‖x‖ := norm_add_le _ _
        rw [norm_sub_rev] at h1
        linarith
      have hpos : 0 < ‖x - w‖ := lt_of_lt_of_le (by positivity) hge
      rw [trkA2_kC_norm, Real.rpow_neg (norm_nonneg _), Real.rpow_two]
      have hsq : (a / 2) ^ 2 ≤ ‖x - w‖ ^ 2 := by nlinarith
      have h4 : (4 / a ^ 2 : ℝ) = ((a / 2) ^ 2)⁻¹ := by
        field_simp [ha.ne']
        ring
      rw [h4]
      exact inv_anti₀ (by positivity) hsq
    have hint : IntegrableOn (fun x : Pos => ‖kC (x - w)‖) (ball (0 : Pos) (a / 2)) := by
      have hbig := trkA2_integrableOn_kC_ball_center (a / 2 + ‖w‖) (by positivity) w
      refine hbig.mono_set ?_
      intro x hx
      rw [mem_ball, dist_eq_norm] at hx ⊢
      have hx' : ‖x‖ < a / 2 := by simpa using hx
      calc ‖x - w‖ ≤ ‖x‖ + ‖w‖ := norm_sub_le x w
        _ < a / 2 + ‖w‖ := by linarith
    have hvol : (volume : Measure Pos) (ball (0 : Pos) (a / 2)) =
        ENNReal.ofReal (Real.pi * a ^ 3 / 6) := by
      rw [EuclideanSpace.volume_ball_fin_three]
      have h1 : ENNReal.ofReal (a / 2) ^ (3 : ℕ) = ENNReal.ofReal ((a / 2) ^ (3 : ℕ)) := by
        rw [ENNReal.ofReal_pow (by positivity)]
      rw [h1]
      have hcalc : (a / 2) ^ (3 : ℕ) * (Real.pi * 4 / 3) = Real.pi * a ^ 3 / 6 := by ring
      rw [← ENNReal.ofReal_mul (by positivity), hcalc]
    have hle : (∫ x in ball (0 : Pos) (a / 2), ‖kC (x - w)‖) ≤
        ∫ x in ball (0 : Pos) (a / 2), (4 / a ^ 2 : ℝ) := by
      refine setIntegral_mono_on hint ?_ measurableSet_ball ?_
      · exact integrableOn_const (C := (4 / a ^ 2 : ℝ)) (by
          rw [hvol]; exact ENNReal.ofReal_lt_top.ne) (by simp)
      · intro x hx; exact hpt x hx
    refine hle.trans ?_
    rw [setIntegral_const, Measure.real, hvol]
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    have hcalc : (4 / a ^ 2 : ℝ) * (Real.pi * a ^ 3 / 6) = 2 * Real.pi * a / 3 := by
      field_simp [ha.ne']
      ring
    rw [mul_comm, hcalc]
    nlinarith [Real.pi_pos]

/-- Uniform bound of the direct second Riesz kernel `trkA2_DKernel`. -/
lemma trkA2_DKernel_bound {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w v : Pos), ‖trkA2_DKernel φ a w v‖ ≤ C * ‖v‖ := by
  obtain ⟨R₁, hR₁⟩ := trkA2_phiA_fderiv_bound hφ ha
  set R : ℝ := max R₁ 0
  refine ⟨12 * Real.pi * a * R, by positivity, fun w v => ?_⟩
  have hR : ∀ x : Pos, ‖fderiv ℝ (trkA2_phiA φ a) x‖ ≤ R :=
    fun x => (hR₁ x).trans (le_max_left _ _)
  have hts : tsupport (trkA2_phiA φ a) ⊆ closedBall (0 : Pos) (a / 2) :=
    closure_minimal (trkA2_phiA_support_subset hφ ha) isClosed_closedBall
  have hclosed_sub : closedBall (0 : Pos) (a / 2) ⊆ ball (0 : Pos) a := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_ball, dist_eq_norm]
    have hx' : ‖x - 0‖ ≤ a / 2 := hx
    simpa using lt_of_le_of_lt hx' (by linarith : a / 2 < a)
  have hzero : ∀ x : Pos, x ∉ ball (0 : Pos) a →
      fderiv ℝ (trkA2_phiA φ a) x = 0 := by
    intro x hx
    by_contra hne
    have hmem : x ∈ tsupport (trkA2_phiA φ a) := support_fderiv_subset ℝ hne
    exact hx (hclosed_sub (hts hmem))
  let G : Pos → ℝ := fun x => ‖fderiv ℝ (trkA2_phiA φ a) x v‖ * ‖kC (w - x)‖
  have hGzero : ∀ x : Pos, x ∉ ball (0 : Pos) a → G x = 0 := by
    intro x hx
    simp [G, hzero x hx]
  have hG_eq : ∀ x : Pos,
      ‖(fderiv ℝ (trkA2_phiA φ a) x v) • kC (w - x)‖ = G x := by
    intro x
    rw [norm_smul]
  have hnorm : ‖trkA2_DKernel φ a w v‖ ≤ ∫ x, G x := by
    have h := norm_integral_le_integral_norm (μ := (volume : Measure Pos))
      (fun x : Pos => (fderiv ℝ (trkA2_phiA φ a) x v) • kC (w - x))
    simpa [trkA2_DKernel, hG_eq] using h
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : Pos) a) hGzero] at hnorm
  have hkint : IntegrableOn (fun x : Pos => ‖kC (w - x)‖) (ball (0 : Pos) a) := by
    have hbig : IntegrableOn (fun x : Pos => ‖kC (x - w)‖) (ball w (a + ‖w‖)) :=
      trkA2_integrableOn_kC_ball_center (a + ‖w‖) (by positivity) w
    have hsub : ball (0 : Pos) a ⊆ ball w (a + ‖w‖) := by
      intro x hx
      rw [mem_ball, dist_eq_norm] at hx
      have hx' : ‖x‖ < a := by simpa using hx
      rw [mem_ball, dist_eq_norm]
      calc ‖x - w‖ ≤ ‖x‖ + ‖w‖ := norm_sub_le x w
        _ < a + ‖w‖ := by linarith
    have hmono : IntegrableOn (fun x : Pos => ‖kC (x - w)‖) (ball (0 : Pos) a) :=
      hbig.mono_set hsub
    refine IntegrableOn.congr_fun hmono ?_ measurableSet_ball
    intro x _
    change ‖kC (x - w)‖ = ‖kC (w - x)‖
    rw [trkA2_kC_norm, trkA2_kC_norm, norm_sub_rev]
  have hCnonneg : 0 ≤ R * ‖v‖ := mul_nonneg (le_max_right _ _) (norm_nonneg _)
  have hGint : IntegrableOn G (ball (0 : Pos) a) := by
    refine (hkint.const_mul (R * ‖v‖)).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · have hmeas1 : Measurable (fun x : Pos => fderiv ℝ (trkA2_phiA φ a) x v) :=
        measurable_fderiv_apply_const ℝ (trkA2_phiA φ a) v
      have hmeas2 : Measurable (fun x : Pos => ‖kC (w - x)‖) := by
        have hEq : (fun x : Pos => ‖kC (w - x)‖) = fun x => ‖w - x‖ ^ (-(2 : ℝ)) := by
          funext x
          rw [trkA2_kC_norm]
        rw [hEq]
        have hnormmeas : Measurable (fun x : Pos => ‖w - x‖) :=
          measurable_norm.comp (measurable_const.sub measurable_id)
        exact hnormmeas.pow_const _
      exact (hmeas1.norm.mul hmeas2).aestronglyMeasurable
    · have hGnn : 0 ≤ G x := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hGnn]
      calc G x = ‖fderiv ℝ (trkA2_phiA φ a) x v‖ * ‖kC (w - x)‖ := rfl
        _ ≤ (R * ‖v‖) * ‖kC (w - x)‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc ‖fderiv ℝ (trkA2_phiA φ a) x v‖
              ≤ ‖fderiv ℝ (trkA2_phiA φ a) x‖ * ‖v‖ :=
                (fderiv ℝ (trkA2_phiA φ a) x).le_opNorm v
            _ ≤ R * ‖v‖ := mul_le_mul_of_nonneg_right (hR x) (norm_nonneg v)
  have hstep : (∫ x in ball (0 : Pos) a, G x) ≤
      ∫ x in ball (0 : Pos) a, (R * ‖v‖) * ‖kC (w - x)‖ := by
    refine setIntegral_mono hGint (hkint.const_mul (R * ‖v‖)) ?_
    intro x
    calc G x = ‖fderiv ℝ (trkA2_phiA φ a) x v‖ * ‖kC (w - x)‖ := rfl
      _ ≤ (R * ‖v‖) * ‖kC (w - x)‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc ‖fderiv ℝ (trkA2_phiA φ a) x v‖
            ≤ ‖fderiv ℝ (trkA2_phiA φ a) x‖ * ‖v‖ :=
              (fderiv ℝ (trkA2_phiA φ a) x).le_opNorm v
          _ ≤ R * ‖v‖ := mul_le_mul_of_nonneg_right (hR x) (norm_nonneg v)
  have hkb := trkA2_integral_kC_mollBall_le (a := 2 * a) (by positivity) w
  have hrad : (2 * a) / 2 = a := by ring
  rw [hrad] at hkb
  have hstep2 : (∫ x in ball (0 : Pos) a, (R * ‖v‖) * ‖kC (w - x)‖) =
      (R * ‖v‖) * ∫ x in ball (0 : Pos) a, ‖kC (w - x)‖ := by
    rw [integral_const_mul]
  calc ‖trkA2_DKernel φ a w v‖
      ≤ ∫ x in ball (0 : Pos) a, G x := by simpa using hnorm
    _ ≤ ∫ x in ball (0 : Pos) a, (R * ‖v‖) * ‖kC (w - x)‖ := hstep
    _ = (R * ‖v‖) * ∫ x in ball (0 : Pos) a, ‖kC (w - x)‖ := hstep2
    _ ≤ (R * ‖v‖) * (12 * Real.pi * a) := by
      refine mul_le_mul_of_nonneg_left ?_ hCnonneg
      simpa [show 6 * Real.pi * (2 * a) = 12 * Real.pi * a by ring] using hkb
    _ = (12 * Real.pi * a * R) * ‖v‖ := by ring

/-- Uniform bound of the mollified Coulomb field `K_a = K * φ_a`. -/
lemma trkA2_K_bound {φ : Pos → ℝ} (hφ : trkA2_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Pos, ‖trkA2_K φ a w‖ ≤ C := by
  obtain ⟨R, hR⟩ := trkA2_phiA_bound hφ ha
  have hR0 : 0 ≤ R := le_trans (abs_nonneg _) (by simpa using hR 0)
  refine ⟨12 * Real.pi * a * R, by positivity, fun w => ?_⟩
  have hts : tsupport (trkA2_phiA φ a) ⊆ closedBall (0 : Pos) (a / 2) :=
    closure_minimal (trkA2_phiA_support_subset hφ ha) isClosed_closedBall
  have hclosed_sub : closedBall (0 : Pos) (a / 2) ⊆ ball (0 : Pos) a := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    rw [mem_ball, dist_eq_norm]
    have hx' : ‖x - 0‖ ≤ a / 2 := hx
    simpa using lt_of_le_of_lt hx' (by linarith : a / 2 < a)
  have hzero : ∀ y : Pos, y ∉ ball (0 : Pos) a → trkA2_phiA φ a y = 0 := by
    intro y hy
    by_contra hne
    have hmem : y ∈ tsupport (trkA2_phiA φ a) := subset_closure hne
    exact hy (hclosed_sub (hts hmem))
  have hmeas_phi : Measurable (trkA2_phiA φ a) := (trkA2_phiA_contDiff hφ a).continuous.measurable
  have hmeas_norm : Measurable (fun x : Pos => ‖kC (w - x)‖) := by
    have hEq : (fun x : Pos => ‖kC (w - x)‖) = fun x => ‖w - x‖ ^ (-(2 : ℝ)) := by
      funext x
      rw [trkA2_kC_norm]
    rw [hEq]
    have hnormmeas : Measurable (fun x : Pos => ‖w - x‖) :=
      measurable_norm.comp (measurable_const.sub measurable_id)
    exact hnormmeas.pow_const _
  let G : Pos → ℝ := fun y => ‖trkA2_phiA φ a y‖ * ‖kC (w - y)‖
  have hGzero : ∀ y : Pos, y ∉ ball (0 : Pos) a → G y = 0 := by
    intro y hy
    simp [G, hzero y hy]
  have hKunfold : trkA2_K φ a w =
      ∫ y, trkA2_phiA φ a y • CoulombCutoff.coulombKernel 1 (w - y) := rfl
  have hnorm : ‖trkA2_K φ a w‖ ≤ ∫ y, G y := by
    rw [hKunfold]
    have h := norm_integral_le_integral_norm (μ := (volume : Measure Pos))
      (fun y : Pos => trkA2_phiA φ a y • CoulombCutoff.coulombKernel 1 (w - y))
    refine h.trans (le_of_eq ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    calc ‖trkA2_phiA φ a y • CoulombCutoff.coulombKernel 1 (w - y)‖
        = ‖trkA2_phiA φ a y‖ * ‖CoulombCutoff.coulombKernel 1 (w - y)‖ := norm_smul _ _
      _ = G y := by
        simp only [G]
        rw [trkA2_coulombKernel_one]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : Pos) a) hGzero] at hnorm
  have hkint : IntegrableOn (fun x : Pos => ‖kC (w - x)‖) (ball (0 : Pos) a) :=
    trkA2_integrableOn_kC_ball ha w
  have hGint : IntegrableOn G (ball (0 : Pos) a) := by
    refine (hkint.const_mul R).mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact (hmeas_phi.norm.mul hmeas_norm).aestronglyMeasurable
    · have hGnn : 0 ≤ G y := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hGnn]
      have hb : |trkA2_phiA φ a y| ≤ R := by simpa [Real.norm_eq_abs] using hR y
      simpa [G, Real.norm_eq_abs] using mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  have hstep : (∫ y in ball (0 : Pos) a, G y) ≤
      ∫ y in ball (0 : Pos) a, R * ‖kC (w - y)‖ := by
    refine setIntegral_mono hGint (hkint.const_mul R) ?_
    intro y
    have hb : |trkA2_phiA φ a y| ≤ R := by simpa [Real.norm_eq_abs] using hR y
    simpa [G, Real.norm_eq_abs] using mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  have hkb := trkA2_integral_kC_mollBall_le (a := 2 * a) (by positivity) w
  have hrad : (2 * a) / 2 = a := by ring
  rw [hrad] at hkb
  calc ‖trkA2_K φ a w‖
      ≤ ∫ y in ball (0 : Pos) a, G y := by simpa using hnorm
    _ ≤ ∫ y in ball (0 : Pos) a, R * ‖kC (w - y)‖ := hstep
    _ = R * ∫ y in ball (0 : Pos) a, ‖kC (w - y)‖ := by rw [integral_const_mul]
    _ ≤ R * (12 * Real.pi * a) := by
      refine mul_le_mul_of_nonneg_left ?_ hR0
      simpa [show 6 * Real.pi * (2 * a) = 12 * Real.pi * a by ring] using hkb
    _ = 12 * Real.pi * a * R := by ring

end VPFPChaos.Tracking.A2


