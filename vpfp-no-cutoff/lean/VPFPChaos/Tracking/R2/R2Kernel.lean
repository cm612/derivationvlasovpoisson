module

public import VPFPChaos.Tracking.Interface.R2
public import VPFPChaos.Tracking.Interface.H4
public import VPFPChaos.Tracking.R3.KernelTools
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Block R2: identification of the R2 kernel with the H4/H3 mollified kernel

The frozen R2 interface defines its stopped field `D_t` through `trkR1Ka`, while the
H4 interface (and H3) use `trkH4_Ka` / `trkH3_Ka`.  The two definitions are both
`K * φ_a * φ_a` written with different orders of integration.  This file proves
their pointwise equality by Fubini, together with the resulting identification of
the R2 stopping objects (`trkR2D`, `trkR2C`, `trkR2B`, `trkR2J`, `trkR2Bad`,
`trkR2Tau`) with their H4 counterparts, and the consequence that on the R2 good
event the H4 cutoff indicator `trkH4_chi` equals one on `[0,T]`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R2

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A1
open VPFPChaos.Tracking.R1
open VPFPChaos.Tracking.R3

/-- The first mollifier factor is bounded. -/
lemma trkR2_mollify_le {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : Pos, trkR1Mollify φ a x ≤ B := by
  obtain ⟨B, hBpos, hB⟩ := trkR1_mollifier_bound hφ
  refine ⟨B * (a ^ 3)⁻¹, by positivity, fun x => ?_⟩
  unfold trkR1Mollify
  have hcoef : 0 ≤ (a ^ 3)⁻¹ := by positivity
  calc (a ^ 3)⁻¹ * φ (a⁻¹ • x) ≤ (a ^ 3)⁻¹ * B :=
        mul_le_mul_of_nonneg_left (hB _) hcoef
    _ = B * (a ^ 3)⁻¹ := by ring

/-- Rescaled mollifiers are nonnegative. -/
lemma trkR2_mollify_nonneg {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) {a : ℝ} (ha : 0 < a)
    (x : Pos) : 0 ≤ trkR1Mollify φ a x := by
  have hA1 : trkA1_Mollifier φ := trkR1_to_A1_mollifier hφ
  rw [trkR1_mollify_eq_phiA]
  exact trkA1_phiA_nonneg hA1 ha x

/-- The rescaled mollifier is supported in the ball of radius `a/2`. -/
lemma trkR2_mollify_support {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) {a : ℝ} (ha : 0 < a)
    {x : Pos} (hx : trkR1Mollify φ a x ≠ 0) : ‖x‖ ≤ a / 2 := by
  have hA1 : trkA1_Mollifier φ := trkR1_to_A1_mollifier hφ
  rw [trkR1_mollify_eq_phiA] at hx
  exact trkA1_phiA_support hA1 ha hx

/-- The integral of a rescaled mollifier is one. -/
lemma trkR2_mollify_integral {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) {a : ℝ} (ha : 0 < a) :
    ∫ x : Pos, trkR1Mollify φ a x = 1 := by
  have hA1 : trkA1_Mollifier φ := trkR1_to_A1_mollifier hφ
  rw [trkR1_mollify_eq_phiA]
  exact trkA1_phiA_integral hA1 ha

/-- The rescaled mollifier is integrable. -/
lemma trkR2_mollify_integrable {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : Pos => trkR1Mollify φ a x) := by
  have hA1 : trkA1_Mollifier φ := trkR1_to_A1_mollifier hφ
  rw [trkR1_mollify_eq_phiA]
  exact trkA1_phiA_integrable hA1 ha


/-- Uniform bound for the `lintegral` of `φ_a(u) |kC(w-u)|`, with an explicit
constant from a bound `φ ≤ B`. -/
lemma trkR2_mollify_kC_lintegral_bound {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {B : ℝ} (hBpos : 0 < B) (hB : ∀ x : Pos, φ x ≤ B)
    {a : ℝ} (ha : 0 < a) (w : Pos) :
    ∫⁻ u : Pos, ENNReal.ofReal (trkR1Mollify φ a u * ‖kC (w - u)‖) ≤
      ENNReal.ofReal (B * (a ^ 3)⁻¹ * (12 * Real.pi * a)) := by
  let Bg : ℝ := B * (a ^ 3)⁻¹
  have hBgpos : 0 < Bg := by positivity
  have hψ_nn : ∀ z : Pos, 0 ≤ trkR1Mollify φ a z := fun z =>
    trkR2_mollify_nonneg hφ ha z
  have hψ_supp : ∀ z : Pos, trkR1Mollify φ a z ≠ 0 → ‖z‖ ≤ a / 2 := fun z =>
    trkR2_mollify_support hφ ha
  have hψ_le : ∀ z : Pos, trkR1Mollify φ a z ≤ Bg := by
    intro z
    unfold Bg trkR1Mollify
    have hcoef : 0 ≤ (a ^ 3)⁻¹ := by positivity
    calc (a ^ 3)⁻¹ * φ (a⁻¹ • z) ≤ (a ^ 3)⁻¹ * B :=
          mul_le_mul_of_nonneg_left (hB _) hcoef
      _ = B * (a ^ 3)⁻¹ := by ring
  let g : Pos → ℝ≥0∞ := fun z => ENNReal.ofReal ‖kC (w - z)‖
  have hg_meas : Measurable g := by
    have h : Measurable (fun z : Pos => kC (w - z)) :=
      trkA1_measurable_kC.comp (measurable_const.sub measurable_id)
    exact ENNReal.continuous_ofReal.measurable.comp h.norm
  let F : Pos → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (trkR1Mollify φ a z * ‖kC (w - z)‖)
  have hball : ∫⁻ z : Pos, F z = ∫⁻ z in Metric.ball (0 : Pos) a, F z := by
    rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ Metric.ball (0 : Pos) a
    · simp [Set.indicator_of_mem hz]
    · have hz' : ¬ ‖z‖ < a := by
        simpa [Metric.mem_ball, dist_eq_norm, sub_zero] using hz
      have hψ0 : trkR1Mollify φ a z = 0 := by
        by_contra hne
        have hle := hψ_supp z hne
        linarith
      simp only [Set.indicator_of_notMem hz]
      simp [F, hψ0]
  rw [hball]
  have hpt : ∀ z ∈ Metric.ball (0 : Pos) a, F z ≤ ENNReal.ofReal Bg * g z := by
    intro z _
    have hle : trkR1Mollify φ a z * ‖kC (w - z)‖ ≤ Bg * ‖kC (w - z)‖ :=
      mul_le_mul_of_nonneg_right (hψ_le z) (norm_nonneg _)
    dsimp [F, g]
    calc ENNReal.ofReal (trkR1Mollify φ a z * ‖kC (w - z)‖)
        ≤ ENNReal.ofReal (Bg * ‖kC (w - z)‖) := ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal Bg * ENNReal.ofReal ‖kC (w - z)‖ :=
          ENNReal.ofReal_mul hBgpos.le
  have hmeas_rhs : Measurable (fun z : Pos => ENNReal.ofReal Bg * g z) :=
    measurable_const.mul hg_meas
  have hmono : ∫⁻ z in Metric.ball (0 : Pos) a, F z ≤
      ∫⁻ z in Metric.ball (0 : Pos) a, ENNReal.ofReal Bg * g z :=
    setLIntegral_mono hmeas_rhs hpt
  have hfactor := lintegral_const_mul (μ := volume.restrict (Metric.ball (0 : Pos) a))
    (ENNReal.ofReal Bg) hg_meas
  have hg_bound : ∫⁻ z in Metric.ball (0 : Pos) a, g z ≤
      ENNReal.ofReal (12 * Real.pi * a) := by
    simpa [g] using trkR3_kC_ball_lintegral_bound (R := a) ha w
  calc ∫⁻ z in Metric.ball (0 : Pos) a, F z
      ≤ ∫⁻ z in Metric.ball (0 : Pos) a, ENNReal.ofReal Bg * g z := hmono
    _ = ENNReal.ofReal Bg * ∫⁻ z in Metric.ball (0 : Pos) a, g z := hfactor
    _ ≤ ENNReal.ofReal Bg * ENNReal.ofReal (12 * Real.pi * a) :=
        mul_le_mul_of_nonneg_left hg_bound (by positivity)
    _ = ENNReal.ofReal (B * (a ^ 3)⁻¹ * (12 * Real.pi * a)) := by
        dsimp [Bg]
        rw [← ENNReal.ofReal_mul hBgpos.le]

/-- The product integrand `φ_a(y) φ_a(z) kC(x - y - z)` is integrable on
`Pos × Pos`. -/
lemma trkR2_double_kernel_integrable {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {a : ℝ} (ha : 0 < a) (x : Pos) :
    Integrable (Function.uncurry fun (y z : Pos) =>
      (trkR1Mollify φ a y * trkR1Mollify φ a z) • kC (x - y - z))
      ((volume : Measure Pos).prod (volume : Measure Pos)) := by
  have hA1 : trkA1_Mollifier φ := trkR1_to_A1_mollifier hφ
  obtain ⟨B, hBpos, hB⟩ := trkR1_mollifier_bound hφ
  have hK := trkR3_kC_ball_integral_bound (R := a) ha
  have hKlin := trkR3_kC_ball_lintegral_bound (R := a) ha
  let Bg : ℝ := B * (a ^ 3)⁻¹
  have hBgpos : 0 < Bg := by positivity
  have hψ_nn : ∀ z : Pos, 0 ≤ trkR1Mollify φ a z := fun z =>
    trkR2_mollify_nonneg hφ ha z
  have hψ_supp : ∀ z : Pos, trkR1Mollify φ a z ≠ 0 → ‖z‖ ≤ a / 2 := fun z =>
    trkR2_mollify_support hφ ha
  have hψ_le : ∀ z : Pos, trkR1Mollify φ a z ≤ Bg := by
    intro z
    unfold Bg trkR1Mollify
    have hcoef : 0 ≤ (a ^ 3)⁻¹ := by positivity
    calc (a ^ 3)⁻¹ * φ (a⁻¹ • z) ≤ (a ^ 3)⁻¹ * B :=
          mul_le_mul_of_nonneg_left (hB _) hcoef
      _ = B * (a ^ 3)⁻¹ := by ring
  have hψ_meas : Measurable (fun z : Pos => trkR1Mollify φ a z) := by
    have hcont : Continuous (fun z : Pos => trkR1Mollify φ a z) := by
      simpa [trkR1_mollify_eq_phiA] using (trkA1_phiA_contDiff hA1 a).continuous
    exact hcont.measurable
  have hk_meas : Measurable (fun p : Pos × Pos => kC (x - p.1 - p.2)) :=
    trkA1_measurable_kC.comp ((measurable_const.sub measurable_fst).sub measurable_snd)
  have hf_meas : Measurable (fun p : Pos × Pos =>
      (trkR1Mollify φ a p.1 * trkR1Mollify φ a p.2) • kC (x - p.1 - p.2)) := by
    have h1 : Measurable (fun p : Pos × Pos => trkR1Mollify φ a p.1) :=
      hψ_meas.comp measurable_fst
    have h2 : Measurable (fun p : Pos × Pos => trkR1Mollify φ a p.2) :=
      hψ_meas.comp measurable_snd
    exact (h1.mul h2).smul hk_meas
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  -- bound the inner `lintegral` for every `y`
  let K : ℝ := Bg * (12 * Real.pi * a)
  have hK_nonneg : 0 ≤ K := by dsimp [K]; positivity
  have hinner : ∀ y : Pos, ∫⁻ z : Pos,
      ENNReal.ofReal ‖(trkR1Mollify φ a y * trkR1Mollify φ a z) • kC (x - y - z)‖
        ≤ ENNReal.ofReal (trkR1Mollify φ a y) * ENNReal.ofReal K := by
    intro y
    let w : Pos := x - y
    let g : Pos → ℝ≥0∞ := fun z => ENNReal.ofReal ‖kC (w - z)‖
    have hg_meas : Measurable g := by
      have h : Measurable (fun z : Pos => kC (w - z)) :=
        trkA1_measurable_kC.comp (measurable_const.sub measurable_id)
      exact ENNReal.continuous_ofReal.measurable.comp h.norm
    let F : Pos → ℝ≥0∞ := fun z =>
      ENNReal.ofReal ‖(trkR1Mollify φ a y * trkR1Mollify φ a z) • kC (x - y - z)‖
    have hball : ∫⁻ z : Pos, F z = ∫⁻ z in Metric.ball (0 : Pos) a, F z := by
      rw [← lintegral_indicator measurableSet_ball]
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ Metric.ball (0 : Pos) a
      · simp [Set.indicator_of_mem hz]
      · have hz' : ¬ ‖z‖ < a := by
          simpa [Metric.mem_ball, dist_eq_norm, sub_zero] using hz
        have hψ0 : trkR1Mollify φ a z = 0 := by
          by_contra hne
          have hle := hψ_supp z hne
          linarith
        simp only [Set.indicator_of_notMem hz]
        simp [F, hψ0]
    rw [hball]
    have hpt : ∀ z ∈ Metric.ball (0 : Pos) a, F z ≤
        ENNReal.ofReal (trkR1Mollify φ a y) *
          (ENNReal.ofReal Bg * g z) := by
      intro z _
      have hnorm : ‖(trkR1Mollify φ a y * trkR1Mollify φ a z) • kC (w - z)‖ =
          (trkR1Mollify φ a y * trkR1Mollify φ a z) * ‖kC (w - z)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hψ_nn y) (hψ_nn z))]
      dsimp [F, g, w]
      rw [hnorm]
      have hle : (trkR1Mollify φ a y * trkR1Mollify φ a z) * ‖kC (x - y - z)‖ ≤
          trkR1Mollify φ a y * (Bg * ‖kC (x - y - z)‖) := by
        have h1 : trkR1Mollify φ a z ≤ Bg := hψ_le z
        have h0y : 0 ≤ trkR1Mollify φ a y := hψ_nn y
        have hkn : 0 ≤ ‖kC (x - y - z)‖ := norm_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left h1 h0y, mul_nonneg h0y hkn]
      calc ENNReal.ofReal ((trkR1Mollify φ a y * trkR1Mollify φ a z) * ‖kC (x - y - z)‖)
          ≤ ENNReal.ofReal (trkR1Mollify φ a y * (Bg * ‖kC (x - y - z)‖)) :=
            ENNReal.ofReal_le_ofReal hle
        _ = ENNReal.ofReal (trkR1Mollify φ a y) *
              (ENNReal.ofReal Bg * g z) := by
            rw [ENNReal.ofReal_mul (hψ_nn y)]
            rw [ENNReal.ofReal_mul hBgpos.le]
    have hmeas_rhs : Measurable (fun z : Pos =>
        ENNReal.ofReal (trkR1Mollify φ a y) *
          (ENNReal.ofReal Bg * g z)) :=
      measurable_const.mul (measurable_const.mul hg_meas)
    have hmono : ∫⁻ z in Metric.ball (0 : Pos) a, F z ≤
        ∫⁻ z in Metric.ball (0 : Pos) a,
          ENNReal.ofReal (trkR1Mollify φ a y) *
            (ENNReal.ofReal Bg * g z) := by
      exact setLIntegral_mono hmeas_rhs hpt
    have hmeas_cg : Measurable (fun z : Pos => ENNReal.ofReal Bg * g z) :=
      measurable_const.mul hg_meas
    have h1 := lintegral_const_mul (μ := volume.restrict (Metric.ball (0 : Pos) a))
      (ENNReal.ofReal (trkR1Mollify φ a y)) hmeas_cg
    have h2 := lintegral_const_mul (μ := volume.restrict (Metric.ball (0 : Pos) a))
      (ENNReal.ofReal Bg) hg_meas
    have hfactor : ∫⁻ z in Metric.ball (0 : Pos) a,
          ENNReal.ofReal (trkR1Mollify φ a y) *
            (ENNReal.ofReal Bg * g z) =
        ENNReal.ofReal (trkR1Mollify φ a y) *
          (ENNReal.ofReal Bg *
            ∫⁻ z in Metric.ball (0 : Pos) a, g z) := by
      rw [h1, h2]
    have hg_bound : ∫⁻ z in Metric.ball (0 : Pos) a, g z ≤
        ENNReal.ofReal (12 * Real.pi * a) := by
      simpa [g, w] using trkR3_kC_ball_lintegral_bound (R := a) ha w
    calc ∫⁻ z in Metric.ball (0 : Pos) a, F z
        ≤ ENNReal.ofReal (trkR1Mollify φ a y) *
            (ENNReal.ofReal Bg *
              ∫⁻ z in Metric.ball (0 : Pos) a, g z) := by
          rw [← hfactor]; exact hmono
      _ ≤ ENNReal.ofReal (trkR1Mollify φ a y) *
            (ENNReal.ofReal Bg * ENNReal.ofReal (12 * Real.pi * a)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hg_bound (by positivity)
      _ = ENNReal.ofReal (trkR1Mollify φ a y) * ENNReal.ofReal K := by
          congr 1
          dsimp [K]
          rw [← ENNReal.ofReal_mul hBgpos.le]
  -- outer integral of `ofReal (l y)` is finite
  have hlin : ∫⁻ y : Pos, ENNReal.ofReal (trkR1Mollify φ a y) = 1 := by
    have hint := trkR2_mollify_integrable hφ ha
    have hnn : ∀ y : Pos, 0 ≤ trkR1Mollify φ a y := fun y => hψ_nn y
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)]
    rw [trkR2_mollify_integral hφ ha]
    norm_num
  have hmeas_norm : Measurable (fun p : Pos × Pos =>
      ENNReal.ofReal ‖(trkR1Mollify φ a p.1 * trkR1Mollify φ a p.2) •
        kC (x - p.1 - p.2)‖) :=
    ENNReal.continuous_ofReal.measurable.comp hf_meas.norm
  change ∫⁻ p : Pos × Pos,
      ENNReal.ofReal ‖(trkR1Mollify φ a p.1 * trkR1Mollify φ a p.2) •
        kC (x - p.1 - p.2)‖ ∂((volume : Measure Pos).prod (volume : Measure Pos)) < ⊤
  rw [lintegral_prod _ hmeas_norm.aemeasurable]
  calc ∫⁻ y : Pos, (∫⁻ z : Pos,
        ENNReal.ofReal ‖(trkR1Mollify φ a y * trkR1Mollify φ a z) •
          kC (x - y - z)‖) ∂volume
      ≤ ∫⁻ y : Pos, ENNReal.ofReal (trkR1Mollify φ a y) * ENNReal.ofReal K ∂volume :=
        lintegral_mono hinner
    _ = ENNReal.ofReal K * ∫⁻ y : Pos,
          ENNReal.ofReal (trkR1Mollify φ a y) ∂volume := by
        rw [lintegral_mul_const _ (by measurability), mul_comm]
    _ = ENNReal.ofReal K := by
        rw [hlin, mul_one]
    _ < ⊤ := ENNReal.ofReal_lt_top


/-- The sheared product integrand `φ_a(y-z) φ_a(z) kC(x-y)` is integrable. -/
lemma trkR2_sheared_kernel_integrable {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {a : ℝ} (ha : 0 < a) (x : Pos) :
    Integrable (Function.uncurry fun (y z : Pos) =>
      (trkR1Mollify φ a (y - z) * trkR1Mollify φ a z) • kC (x - y))
      ((volume : Measure Pos).prod (volume : Measure Pos)) := by
  have hA1 : trkA1_Mollifier φ := trkR1_to_A1_mollifier hφ
  obtain ⟨B, hBpos, hB⟩ := trkR1_mollifier_bound hφ
  let Bg : ℝ := B * (a ^ 3)⁻¹
  have hBgpos : 0 < Bg := by positivity
  let K : ℝ := Bg * (12 * Real.pi * a)
  have hK_nonneg : 0 ≤ K := by dsimp [K]; positivity
  have hψ_nn : ∀ z : Pos, 0 ≤ trkR1Mollify φ a z := fun z =>
    trkR2_mollify_nonneg hφ ha z
  have hψ_meas : Measurable (fun z : Pos => trkR1Mollify φ a z) := by
    have hcont : Continuous (fun z : Pos => trkR1Mollify φ a z) := by
      simpa [trkR1_mollify_eq_phiA] using (trkA1_phiA_contDiff hA1 a).continuous
    exact hcont.measurable
  have hk_meas : Measurable (fun p : Pos × Pos => kC (x - p.1)) :=
    trkA1_measurable_kC.comp (measurable_const.sub measurable_fst)
  have hf_meas : Measurable (fun p : Pos × Pos =>
      (trkR1Mollify φ a (p.1 - p.2) * trkR1Mollify φ a p.2) • kC (x - p.1)) := by
    have h1 : Measurable (fun p : Pos × Pos => trkR1Mollify φ a (p.1 - p.2)) :=
      hψ_meas.comp (measurable_fst.sub measurable_snd)
    have h2 : Measurable (fun p : Pos × Pos => trkR1Mollify φ a p.2) :=
      hψ_meas.comp measurable_snd
    exact (h1.mul h2).smul hk_meas
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hinner : ∀ z : Pos, ∫⁻ y : Pos,
      ENNReal.ofReal ‖(trkR1Mollify φ a (y - z) * trkR1Mollify φ a z) • kC (x - y)‖
        ≤ ENNReal.ofReal (trkR1Mollify φ a z) * ENNReal.ofReal K := by
    intro z
    have hrew : ∫⁻ y : Pos,
        ENNReal.ofReal ‖(trkR1Mollify φ a (y - z) * trkR1Mollify φ a z) • kC (x - y)‖ =
        ∫⁻ u : Pos,
        ENNReal.ofReal ‖(trkR1Mollify φ a (u + z - z) * trkR1Mollify φ a z) •
          kC (x - (u + z))‖ := by
      rw [← lintegral_add_right_eq_self
        (fun y : Pos => ENNReal.ofReal
          ‖(trkR1Mollify φ a (y - z) * trkR1Mollify φ a z) • kC (x - y)‖) z]
    rw [hrew]
    have hsubst : ∀ u : Pos, (u + z) - z = u := fun u => add_sub_cancel_right u z
    have hxsub : ∀ u : Pos, x - (u + z) = x - z - u := fun u => by abel
    simp_rw [hsubst, hxsub]
    have hnorm : ∀ u : Pos,
        ‖(trkR1Mollify φ a u * trkR1Mollify φ a z) • kC (x - z - u)‖ =
        trkR1Mollify φ a z * (trkR1Mollify φ a u * ‖kC (x - z - u)‖) := by
      intro u
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (hψ_nn u) (hψ_nn z))]
      ring
    simp_rw [hnorm]
    simp_rw [ENNReal.ofReal_mul (hψ_nn z)]
    rw [lintegral_const_mul (μ := (volume : Measure Pos))
      (ENNReal.ofReal (trkR1Mollify φ a z)) (by
        have h : Measurable (fun u : Pos => ENNReal.ofReal
            (trkR1Mollify φ a u * ‖kC (x - z - u)‖)) :=
          ENNReal.continuous_ofReal.measurable.comp
            (hψ_meas.mul ((trkA1_measurable_kC.comp
              (measurable_const.sub measurable_id)).norm))
        exact h)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hb := trkR2_mollify_kC_lintegral_bound hφ hBpos hB ha (x - z)
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc, K, Bg] using hb
  have hlin : ∫⁻ z : Pos, ENNReal.ofReal (trkR1Mollify φ a z) = 1 := by
    have hint := trkR2_mollify_integrable hφ ha
    have hnn : ∀ z : Pos, 0 ≤ trkR1Mollify φ a z := fun z => hψ_nn z
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)]
    rw [trkR2_mollify_integral hφ ha]
    norm_num
  have hmeas_norm : Measurable (fun p : Pos × Pos =>
      ENNReal.ofReal ‖(trkR1Mollify φ a (p.1 - p.2) * trkR1Mollify φ a p.2) •
        kC (x - p.1)‖) :=
    ENNReal.continuous_ofReal.measurable.comp hf_meas.norm
  change ∫⁻ p : Pos × Pos,
      ENNReal.ofReal ‖(trkR1Mollify φ a (p.1 - p.2) * trkR1Mollify φ a p.2) •
        kC (x - p.1)‖ ∂((volume : Measure Pos).prod (volume : Measure Pos)) < ⊤
  rw [lintegral_prod_symm _ hmeas_norm.aemeasurable]
  calc ∫⁻ z : Pos, (∫⁻ y : Pos,
        ENNReal.ofReal ‖(trkR1Mollify φ a (y - z) * trkR1Mollify φ a z) •
          kC (x - y)‖) ∂volume
      ≤ ∫⁻ z : Pos, ENNReal.ofReal (trkR1Mollify φ a z) * ENNReal.ofReal K ∂volume :=
        lintegral_mono hinner
    _ = ENNReal.ofReal K * ∫⁻ z : Pos,
          ENNReal.ofReal (trkR1Mollify φ a z) ∂volume := by
        rw [lintegral_mul_const _ (by measurability), mul_comm]
    _ = ENNReal.ofReal K := by
        rw [hlin, mul_one]
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- The R1 mollified kernel `K * φ_a * φ_a` equals the H4/H3 kernel. -/
lemma trkR2Ka_eq_trkH4Ka {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) {a : ℝ} (ha : 0 < a)
    (x : Pos) : trkR1Ka φ a x = trkH4_Ka φ a x := by
  have hG := trkR2_double_kernel_integrable hφ ha x
  have hH := trkR2_sheared_kernel_integrable hφ ha x
  have hL : trkR1Ka φ a x =
      ∫ y : Pos, ∫ z : Pos,
        (trkR1Mollify φ a y * trkR1Mollify φ a z) • kC (x - y - z) := by
    unfold trkR1Ka trkR1ConvK
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [smul_smul]
  have hR : trkH4_Ka φ a x =
      ∫ y : Pos, ∫ z : Pos,
        (trkR1Mollify φ a (y - z) * trkR1Mollify φ a z) • kC (x - y) := by
    unfold trkH4_Ka trkH4_kernelConv trkH4_phi2 trkH4_phiA trkR1Mollify
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← integral_smul_const]
  rw [hL, hR]
  rw [integral_integral_swap (μ := (volume : Measure Pos)) (ν := (volume : Measure Pos))
    (f := fun (y z : Pos) =>
      (trkR1Mollify φ a y * trkR1Mollify φ a z) • kC (x - y - z)) hG]
  rw [integral_integral_swap (μ := (volume : Measure Pos)) (ν := (volume : Measure Pos))
    (f := fun (y z : Pos) =>
      (trkR1Mollify φ a (y - z) * trkR1Mollify φ a z) • kC (x - y)) hH]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [← integral_add_right_eq_self
    (fun y : Pos => (trkR1Mollify φ a (y - z) * trkR1Mollify φ a z) • kC (x - y)) z]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  have huz : (u + z) - z = u := add_sub_cancel_right u z
  have hx : x - (u + z) = x - z - u := by abel
  have hx2 : x - u - z = x - z - u := by abel
  rw [huz, hx, hx2]



end VPFPChaos.Tracking.R2
