module

public import VPFPChaos.Tracking.A4.A4DensityOfVolume
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# A4 support: smooth approximation of the measurable Lipschitz field

The phase-volume preservation residual `trkA4_PhaseVolumePreserving` quantifies over
fields `E` that are jointly measurable, bounded and Lipschitz in `x` on `[0,T]`,
without spatial `C¹` regularity.  This file constructs a sequence of spatially smooth
approximants by convolution with normalised bump functions `trkA4_volumeBump n`.
Each `trkA4_smoothField E n t` is `C¹` (indeed smooth) in `x`, jointly time
measurable, bounded by the same `C₀`, Lipschitz with the same constant `C₀`, and
converges to `E t` uniformly with error at most `C₀ / (n + 1)`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal Convolution

/-- A normalised smooth bump on `Pos = ℝ³` with outer radius `1/(n+1)` and inner
radius half of that. -/
noncomputable def trkA4_volumeBump (n : ℕ) : ContDiffBump (0 : Pos) where
  rIn := 1 / (2 * ((n : ℝ) + 1))
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    field_simp [h.ne']
    norm_num

/-- The spatial convolution of `E t` with the normalised bump of scale `1/(n+1)`. -/
noncomputable def trkA4_smoothField (E : ℝ → Pos → Pos) (n : ℕ) (t : ℝ) (x : Pos) : Pos :=
  (((trkA4_volumeBump n).normed (μ := volume)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
    (fun y : Pos => E t y)) x

/-- Symmetric convolution formula for the smoothed field. -/
lemma trkA4_smoothField_apply (E : ℝ → Pos → Pos) (n : ℕ) (t : ℝ) (x : Pos) :
    trkA4_smoothField E n t x =
      ∫ z : Pos, (trkA4_volumeBump n).normed volume z • E t (x - z) ∂volume := by
  unfold trkA4_smoothField
  exact MeasureTheory.convolution_lsmul (μ := (volume : Measure Pos))
    (f := (trkA4_volumeBump n).normed volume) (g := fun y : Pos => E t y) (x := x)

/-- The normalised bump has support in the ball of radius its outer radius. -/
lemma trkA4_volumeBump_normed_support (n : ℕ) :
    Function.support ((trkA4_volumeBump n).normed volume) ⊆
      Metric.ball (0 : Pos) (1 / ((n : ℝ) + 1)) := by
  rw [ContDiffBump.support_normed_eq]
  rfl

/-- The normalised bump has integral one. -/
lemma trkA4_volumeBump_normed_integral (n : ℕ) :
    ∫ z : Pos, (trkA4_volumeBump n).normed volume z ∂volume = 1 :=
  (trkA4_volumeBump n).integral_normed (μ := volume)

/-- The normalised bump is integrable. -/
lemma trkA4_volumeBump_normed_integrable (n : ℕ) :
    Integrable (fun z : Pos => (trkA4_volumeBump n).normed volume z) volume :=
  integrable_of_integral_eq_one (trkA4_volumeBump_normed_integral n)

/-- The normalised bump is smooth of every order. -/
lemma trkA4_volumeBump_normed_contDiff (n : ℕ) {m : ℕ∞} :
    ContDiff ℝ m ((trkA4_volumeBump n).normed volume) :=
  (trkA4_volumeBump n).contDiff_normed (μ := volume) (n := m)

/-- The normalised bump is measurable. -/
lemma trkA4_volumeBump_normed_measurable (n : ℕ) :
    Measurable (fun z : Pos => (trkA4_volumeBump n).normed volume z) :=
  (trkA4_volumeBump_normed_contDiff n (m := (⊤ : ℕ∞))).continuous.measurable

/-- Measurability in `x` of the field at a fixed time. -/
lemma trkA4_field_time_slice_measurable {E : ℝ → Pos → Pos}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2)) (t : ℝ) :
    Measurable (fun y : Pos => E t y) := by
  have hpair : Measurable (fun y : Pos => (t, y)) := measurable_const.prodMk measurable_id
  exact hE_meas.comp hpair

/-- Integrability of one convolution integrand slice. -/
lemma trkA4_smoothField_integrable
    {E : ℝ → Pos → Pos} {T C₀ : ℝ}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : Pos) :
    Integrable
      (fun z : Pos => (trkA4_volumeBump n).normed volume z • E t (x - z)) volume := by
  have hbump_int : Integrable (fun z : Pos => (trkA4_volumeBump n).normed volume z) volume :=
    trkA4_volumeBump_normed_integrable n
  have hbound : Integrable
      (fun z : Pos => (trkA4_volumeBump n).normed volume z * C₀) volume :=
    hbump_int.mul_const C₀
  have hE_slice := trkA4_field_time_slice_measurable hE_meas t
  have hmeas : Measurable
      (fun z : Pos => (trkA4_volumeBump n).normed volume z • E t (x - z)) := by
    refine Measurable.smul (trkA4_volumeBump_normed_measurable n) ?_
    exact hE_slice.comp (continuous_const.sub continuous_id).measurable
  refine Integrable.mono' hbound hmeas.aestronglyMeasurable ?_
  filter_upwards with z
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ((trkA4_volumeBump n).nonneg_normed (μ := volume) z)]
  exact mul_le_mul_of_nonneg_left (hE_bdd t ht (x - z))
    ((trkA4_volumeBump n).nonneg_normed (μ := volume) z)

/-- Uniform field-size bound for the smoothed field. -/
lemma trkA4_smoothField_norm_le
    {E : ℝ → Pos → Pos} {T C₀ : ℝ}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : Pos) :
    ‖trkA4_smoothField E n t x‖ ≤ C₀ := by
  rw [trkA4_smoothField_apply]
  have hint := trkA4_smoothField_integrable hE_meas hE_bdd n ht x
  have hbump_int : Integrable (fun z : Pos => (trkA4_volumeBump n).normed volume z) volume :=
    trkA4_volumeBump_normed_integrable n
  have hbound : Integrable
      (fun z : Pos => (trkA4_volumeBump n).normed volume z * C₀) volume :=
    hbump_int.mul_const C₀
  have hmono : ∀ z : Pos,
      ‖(trkA4_volumeBump n).normed volume z • E t (x - z)‖ ≤
        (trkA4_volumeBump n).normed volume z * C₀ := by
    intro z
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ((trkA4_volumeBump n).nonneg_normed (μ := volume) z)]
    exact mul_le_mul_of_nonneg_left (hE_bdd t ht (x - z))
      ((trkA4_volumeBump n).nonneg_normed (μ := volume) z)
  calc ‖∫ z : Pos, (trkA4_volumeBump n).normed volume z • E t (x - z) ∂volume‖
      ≤ ∫ z : Pos, ‖(trkA4_volumeBump n).normed volume z • E t (x - z)‖ ∂volume :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z : Pos, (trkA4_volumeBump n).normed volume z * C₀ ∂volume :=
        integral_mono hint.norm hbound hmono
    _ = C₀ := by
        rw [integral_mul_const, trkA4_volumeBump_normed_integral, one_mul]

/-- The smoothed field has the same spatial Lipschitz constant. -/
lemma trkA4_smoothField_lipschitz
    {E : ℝ → Pos → Pos} {T C₀ : ℝ}
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀)
    (hE_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x y : Pos) :
    ‖trkA4_smoothField E n t x - trkA4_smoothField E n t y‖ ≤ C₀ * ‖x - y‖ := by
  rw [trkA4_smoothField_apply, trkA4_smoothField_apply]
  have hx_int := trkA4_smoothField_integrable hE_meas hE_bdd n ht x
  have hy_int := trkA4_smoothField_integrable hE_meas hE_bdd n ht y
  have hdiff : (∫ z : Pos, (trkA4_volumeBump n).normed volume z • E t (x - z) ∂volume) -
      (∫ z : Pos, (trkA4_volumeBump n).normed volume z • E t (y - z) ∂volume) =
      ∫ z : Pos, ((trkA4_volumeBump n).normed volume z • E t (x - z) -
        (trkA4_volumeBump n).normed volume z • E t (y - z)) ∂volume := by
    rw [← integral_sub hx_int hy_int]
  rw [hdiff]
  have hbump_int : Integrable (fun z : Pos => (trkA4_volumeBump n).normed volume z) volume :=
    trkA4_volumeBump_normed_integrable n
  have hbound : Integrable
      (fun z : Pos => (trkA4_volumeBump n).normed volume z * (C₀ * ‖x - y‖)) volume :=
    hbump_int.mul_const (C₀ * ‖x - y‖)
  have hmono : ∀ z : Pos,
      ‖(trkA4_volumeBump n).normed volume z • E t (x - z) -
        (trkA4_volumeBump n).normed volume z • E t (y - z)‖ ≤
        (trkA4_volumeBump n).normed volume z * (C₀ * ‖x - y‖) := by
    intro z
    rw [← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ((trkA4_volumeBump n).nonneg_normed (μ := volume) z)]
    have hlip := hE_lip t ht (x - z) (y - z)
    have hdist : ‖(x - z) - (y - z)‖ = ‖x - y‖ := by
      congr 1
      abel
    rw [hdist] at hlip
    exact mul_le_mul_of_nonneg_left hlip
      ((trkA4_volumeBump n).nonneg_normed (μ := volume) z)
  calc ‖∫ z : Pos, ((trkA4_volumeBump n).normed volume z • E t (x - z) -
        (trkA4_volumeBump n).normed volume z • E t (y - z)) ∂volume‖
      ≤ ∫ z : Pos, ‖(trkA4_volumeBump n).normed volume z • E t (x - z) -
          (trkA4_volumeBump n).normed volume z • E t (y - z)‖ ∂volume :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z : Pos, (trkA4_volumeBump n).normed volume z * (C₀ * ‖x - y‖) ∂volume :=
        integral_mono (hx_int.sub hy_int).norm hbound hmono
    _ = C₀ * ‖x - y‖ := by
        rw [integral_mul_const, trkA4_volumeBump_normed_integral, one_mul]

/-- Uniform O(1/(n+1)) error of the smoothed field, in operator norm. -/
lemma trkA4_smoothField_error_le
    {E : ℝ → Pos → Pos} {T C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (hE_bdd : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos, ‖E t x‖ ≤ C₀)
    (hE_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (x : Pos) :
    ‖trkA4_smoothField E n t x - E t x‖ ≤ C₀ * (1 / ((n : ℝ) + 1)) := by
  rw [trkA4_smoothField_apply]
  have hx_int := trkA4_smoothField_integrable hE_meas hE_bdd n ht x
  have hconst_int : Integrable
      (fun z : Pos => (trkA4_volumeBump n).normed volume z • E t x) volume := by
    refine Integrable.mono' ((trkA4_volumeBump_normed_integrable n).mul_const ‖E t x‖)
      (Measurable.smul (trkA4_volumeBump_normed_measurable n) measurable_const).aestronglyMeasurable ?_
    filter_upwards with z
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ((trkA4_volumeBump n).nonneg_normed (μ := volume) z)]
  have hconst_val : (∫ z : Pos, (trkA4_volumeBump n).normed volume z • E t x ∂volume) = E t x := by
    rw [integral_smul_const, trkA4_volumeBump_normed_integral, one_smul]
  have hdiff : (∫ z : Pos, (trkA4_volumeBump n).normed volume z • E t (x - z) ∂volume) -
      E t x = ∫ z : Pos, (trkA4_volumeBump n).normed volume z •
        (E t (x - z) - E t x) ∂volume := by
    calc (∫ z : Pos, (trkA4_volumeBump n).normed volume z • E t (x - z) ∂volume) - E t x
        = (∫ z : Pos, (trkA4_volumeBump n).normed volume z • E t (x - z) ∂volume) -
            (∫ z : Pos, (trkA4_volumeBump n).normed volume z • E t x ∂volume) := by
              rw [hconst_val]
      _ = ∫ z : Pos, ((trkA4_volumeBump n).normed volume z • E t (x - z) -
            (trkA4_volumeBump n).normed volume z • E t x) ∂volume :=
          (integral_sub hx_int hconst_int).symm
      _ = ∫ z : Pos, (trkA4_volumeBump n).normed volume z •
            (E t (x - z) - E t x) ∂volume := by
          apply integral_congr_ae
          filter_upwards with z
          rw [smul_sub]
  rw [hdiff]
  have hbump_int : Integrable (fun z : Pos => (trkA4_volumeBump n).normed volume z) volume :=
    trkA4_volumeBump_normed_integrable n
  have hbound : Integrable
      (fun z : Pos => (trkA4_volumeBump n).normed volume z *
        (C₀ * (1 / ((n : ℝ) + 1)))) volume :=
    hbump_int.mul_const (C₀ * (1 / ((n : ℝ) + 1)))
  have hmono : ∀ z : Pos,
      ‖(trkA4_volumeBump n).normed volume z • (E t (x - z) - E t x)‖ ≤
        (trkA4_volumeBump n).normed volume z * (C₀ * (1 / ((n : ℝ) + 1))) := by
    intro z
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ((trkA4_volumeBump n).nonneg_normed (μ := volume) z)]
    by_cases hz : z ∈ Function.support ((trkA4_volumeBump n).normed volume)
    · have hzball : z ∈ Metric.ball (0 : Pos) (1 / ((n : ℝ) + 1)) :=
        trkA4_volumeBump_normed_support n hz
      have hznorm : ‖z‖ < 1 / ((n : ℝ) + 1) := by
        simpa [Metric.mem_ball, dist_eq_norm] using hzball
      have hlip := hE_lip t ht (x - z) x
      have hdist : ‖(x - z) - x‖ = ‖z‖ := by
        have hsub : (x - z) - x = -z := by abel
        rw [hsub, norm_neg]
      rw [hdist] at hlip
      have h1 : ‖E t (x - z) - E t x‖ ≤ C₀ * (1 / ((n : ℝ) + 1)) := by
        exact hlip.trans (mul_le_mul_of_nonneg_left hznorm.le hC₀)
      exact mul_le_mul_of_nonneg_left h1 ((trkA4_volumeBump n).nonneg_normed (μ := volume) z)
    · have hzero : (trkA4_volumeBump n).normed volume z = 0 := by
        simpa [Function.mem_support] using hz
      simp [hzero]
  have hE_slice := trkA4_field_time_slice_measurable hE_meas t
  have hint : Integrable
      (fun z : Pos => (trkA4_volumeBump n).normed volume z •
        (E t (x - z) - E t x)) volume := by
    refine Integrable.mono' hbound ?_ ?_
    · exact (Measurable.smul (trkA4_volumeBump_normed_measurable n)
        (hE_slice.comp (continuous_const.sub continuous_id).measurable |>.sub
          measurable_const)).aestronglyMeasurable
    · filter_upwards with z
      exact hmono z
  calc ‖∫ z : Pos, (trkA4_volumeBump n).normed volume z •
        (E t (x - z) - E t x) ∂volume‖
      ≤ ∫ z : Pos, ‖(trkA4_volumeBump n).normed volume z •
          (E t (x - z) - E t x)‖ ∂volume :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z : Pos, (trkA4_volumeBump n).normed volume z *
          (C₀ * (1 / ((n : ℝ) + 1))) ∂volume :=
        integral_mono hint.norm hbound hmono
    _ = C₀ * (1 / ((n : ℝ) + 1)) := by
        rw [integral_mul_const, trkA4_volumeBump_normed_integral, one_mul]

/-- The smoothed field is `C¹` in the spatial variable. -/
lemma trkA4_smoothField_contDiff
    {E : ℝ → Pos → Pos} {T C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hE_lip : ∀ t ∈ Icc (0 : ℝ) T, ∀ x y : Pos, ‖E t x - E t y‖ ≤ C₀ * ‖x - y‖)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ContDiff ℝ 1 (fun x : Pos => trkA4_smoothField E n t x) := by
  have hE_cont : Continuous (fun y : Pos => E t y) := by
    let K : ℝ≥0 := Real.toNNReal C₀
    have hK : (K : ℝ) = C₀ := Real.coe_toNNReal C₀ hC₀
    have hlip : LipschitzWith K (fun y : Pos => E t y) := by
      refine LipschitzWith.of_dist_le_mul ?_
      intro x y
      rw [dist_eq_norm, dist_eq_norm]
      simpa [hK] using hE_lip t ht x y
    exact hlip.continuous
  have hloc : LocallyIntegrable (fun y : Pos => E t y) volume :=
    hE_cont.locallyIntegrable
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => trkA4_smoothField E n t x) := by
    unfold trkA4_smoothField
    exact ((trkA4_volumeBump n).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)
      (trkA4_volumeBump_normed_contDiff n (m := (⊤ : ℕ∞))) hloc
  exact hcd.of_le (by simp)

/-- Time measurability of the smoothed field at every fixed position. -/
lemma trkA4_smoothField_time_measurable
    {E : ℝ → Pos → Pos} (hE_meas : Measurable (fun p : ℝ × Pos => E p.1 p.2))
    (n : ℕ) (x : Pos) :
    Measurable (fun t : ℝ => trkA4_smoothField E n t x) := by
  let f : ℝ → Pos → Pos := fun t z =>
    (trkA4_volumeBump n).normed volume z • E t (x - z)
  have hmeas_uncurry : Measurable (Function.uncurry f) := by
    have hbump : Measurable (fun p : ℝ × Pos =>
        (trkA4_volumeBump n).normed volume p.2) :=
      (trkA4_volumeBump_normed_measurable n).comp measurable_snd
    have hEcomp : Measurable (fun p : ℝ × Pos => E p.1 (x - p.2)) := by
      have hmap : Measurable (fun p : ℝ × Pos => (p.1, x - p.2)) :=
        measurable_fst.prodMk (measurable_const.sub measurable_snd)
      exact hE_meas.comp hmap
    exact hbump.smul hEcomp
  have hstrong : StronglyMeasurable (fun t : ℝ => trkA4_smoothField E n t x) := by
    have h := hmeas_uncurry.stronglyMeasurable.integral_prod_right
      (ν := (volume : Measure Pos))
    simpa [f, Function.uncurry, trkA4_smoothField_apply] using h
  exact hstrong.measurable

end VPFPChaos.Tracking.A4
