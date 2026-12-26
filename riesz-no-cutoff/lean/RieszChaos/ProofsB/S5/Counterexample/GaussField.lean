module

public import RieszChaos.ProofsB.S5.Counterexample.KernelTaylor
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# The Gaussian test density and its Riesz field

We use the normalised positive Gaussian density on `Pos = ℝ³`,
`gaussPos x = (π^{3/2})^{-1} exp(-|x|²)`, and study the convolution
`gaussField α x = ∫ y, gaussPos y • K(x - y)`.

The main results are:
* `gaussField_zero`: the field vanishes at the origin (oddness);
* `gaussField_hasFDerivAt`: `gaussField` is `C¹`, with derivative given by
  convolving `gaussPos` with `DK`;
* `gaussFieldDeriv_zero_ne`: the derivative at the origin is nonzero
  (its trace is the positive integral `(2-α) ∫ gaussPos |y|^{-(1+α)}`);
* continuity and uniform boundedness of `gaussFieldDeriv`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace NNReal

namespace S5Counterexample

open RieszChaos RieszChaos.ProofsB RieszChaos.Geometry

/-- The normalised Gaussian probability density on `Pos = ℝ³`. -/
noncomputable def gaussPos (x : Pos) : ℝ :=
  ((Real.pi) ^ (3 / 2 : ℝ))⁻¹ * Real.exp (-(‖x‖ ^ 2))

lemma gaussPos_pos (x : Pos) : 0 < gaussPos x := by
  unfold gaussPos
  positivity

lemma gaussPos_nonneg (x : Pos) : 0 ≤ gaussPos x := (gaussPos_pos x).le

lemma gaussPos_neg (x : Pos) : gaussPos (-x) = gaussPos x := by
  simp [gaussPos]

lemma gaussPos_le_const (x : Pos) : gaussPos x ≤ gaussPos 0 := by
  unfold gaussPos
  have h : 0 ≤ (Real.pi) ^ (3 / 2 : ℝ) := Real.rpow_nonneg Real.pi_pos.le _
  have hexp : Real.exp (-(‖x‖ ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg ‖x‖]
  have hgoal : ((Real.pi) ^ (3 / 2 : ℝ))⁻¹ * Real.exp (-(‖x‖ ^ 2)) ≤
      ((Real.pi) ^ (3 / 2 : ℝ))⁻¹ * 1 :=
    mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr h)
  simpa using hgoal

lemma integrable_exp_neg_norm_sq :
    Integrable (fun x : Pos => Real.exp (-(‖x‖ ^ 2))) (volume : Measure Pos) := by
  have hc : Integrable (fun x : Pos =>
      Complex.exp (-(1 : ℂ) * (((↑‖x‖ : ℂ)) ^ 2) + 0 * (inner ℝ (0 : Pos) x : ℂ))) volume :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Pos) (b := (1 : ℂ)) (c := 0)
      (w := 0) (by norm_num)
  have hn := hc.norm
  have hnorm : (fun x : Pos => ‖Complex.exp (-(1 : ℂ) * (((↑‖x‖ : ℂ)) ^ 2) +
      0 * (inner ℝ (0 : Pos) x : ℂ))‖) =
      fun x : Pos => Real.exp (-(‖x‖ ^ 2)) := by
    funext x
    rw [Complex.norm_exp]
    have hre : (-(1 : ℂ) * (((↑‖x‖ : ℂ)) ^ 2) +
        0 * (inner ℝ (0 : Pos) x : ℂ)).re = -(‖x‖ ^ 2) := by
      rw [zero_mul, add_zero, neg_mul, one_mul, ← Complex.ofReal_pow]
      exact Complex.ofReal_re _
    rw [hre]
  rwa [hnorm] at hn

lemma gaussPos_integrable : Integrable gaussPos (volume : Measure Pos) := by
  unfold gaussPos
  exact (integrable_exp_neg_norm_sq.const_mul _)

lemma gaussPos_integral : (∫ x : Pos, gaussPos x) = 1 := by
  unfold gaussPos
  rw [integral_const_mul]
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Pos) (b := (1 : ℝ)) one_pos
  have hpi : (∫ x : Pos, Real.exp (-(‖x‖ ^ 2))) = (Real.pi) ^ (3 / 2 : ℝ) := by
    simpa using h
  rw [hpi]
  field_simp [(Real.rpow_pos_of_pos Real.pi_pos (3 / 2 : ℝ)).ne']


lemma gaussPos_continuous : Continuous gaussPos := by
  unfold gaussPos
  fun_prop

/-- Pointwise integrability of `gaussPos y * |x - y|^{-q}` for `0 ≤ q < 3`. -/
lemma integrable_gaussPos_mul_rpow_sub {q : ℝ} (hq0 : 0 ≤ q) (hq3 : q < 3) (x : Pos) :
    Integrable (fun y : Pos => gaussPos y * ‖x - y‖ ^ (-q)) (volume : Measure Pos) := by
  let B := Metric.ball x 1
  have hBmeas : MeasurableSet B := measurableSet_ball
  have hfmeas : Measurable (fun y : Pos => gaussPos y * ‖x - y‖ ^ (-q)) := by
    have h1 : Measurable gaussPos := gaussPos_continuous.measurable
    have h2 : Measurable (fun y : Pos => ‖x - y‖ ^ (-q)) := by
      have hn : Measurable (fun y : Pos => ‖x - y‖) :=
        (measurable_const.sub measurable_id).norm
      exact hn.pow_const _
    exact h1.mul h2
  have hB : IntegrableOn (fun y : Pos => gaussPos y * ‖x - y‖ ^ (-q)) B volume := by
    have hbase : IntegrableOn (fun y : Pos => gaussPos 0 * ‖x - y‖ ^ (-q)) B volume :=
      (integrableOn_ball_rpow_norm_sub hq3 x).const_mul (gaussPos 0)
    refine hbase.mono' hfmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hBmeas] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (gaussPos_nonneg y)
      (Real.rpow_nonneg (norm_nonneg _) _))]
    exact mul_le_mul_of_nonneg_right (gaussPos_le_const y)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hBc : IntegrableOn (fun y : Pos => gaussPos y * ‖x - y‖ ^ (-q)) Bᶜ volume := by
    refine gaussPos_integrable.integrableOn.mono' hfmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hBmeas.compl] with y hy
    have hdist : 1 ≤ ‖x - y‖ := by
      have hnot : ¬ dist y x < 1 := by simpa [B, Metric.mem_ball] using hy
      have hdist' : 1 ≤ dist y x := le_of_not_gt hnot
      simpa [dist_eq_norm, norm_sub_rev] using hdist'
    have hrpow : ‖x - y‖ ^ (-q) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hdist (by linarith)
    rw [Real.norm_of_nonneg (mul_nonneg (gaussPos_nonneg y)
      (Real.rpow_nonneg (norm_nonneg _) _))]
    calc gaussPos y * ‖x - y‖ ^ (-q) ≤ gaussPos y * 1 :=
          mul_le_mul_of_nonneg_left hrpow (gaussPos_nonneg y)
      _ = gaussPos y := mul_one _
  have hunion : IntegrableOn (fun y : Pos => gaussPos y * ‖x - y‖ ^ (-q)) (B ∪ Bᶜ) volume :=
    hB.union hBc
  have : B ∪ Bᶜ = (univ : Set Pos) := by ext y; simp
  rw [this] at hunion
  simpa [IntegrableOn] using hunion

/-- The smooth version of `DK`, set to zero at the origin (a null set for
all integrals below). -/
noncomputable def DKsmooth (α : ℝ) (z : Pos) : Pos →L[ℝ] Pos :=
  if z = 0 then 0 else fderiv ℝ (rieszKernel α) z

lemma DKsmooth_of_ne_zero {α : ℝ} {z : Pos} (hz : z ≠ 0) :
    DKsmooth α z = fderiv ℝ (rieszKernel α) z := by
  simp [DKsmooth, hz]

lemma norm_DKsmooth_le {α : ℝ} (hα : 1 < α) (z : Pos) :
    ‖DKsmooth α z‖ ≤ (2 + α) * ‖z‖ ^ (-(1 + α)) := by
  unfold DKsmooth
  by_cases hz : z = 0
  · subst hz
    have hzpow : (0 : ℝ) ^ (-(1 + α)) = 0 := Real.zero_rpow (by linarith)
    simp only [↓reduceIte, norm_zero]
    rw [hzpow, mul_zero]
  · rw [if_neg hz]
    exact norm_fderiv_rieszKernel_le hα hz

lemma norm_rieszKernel_le_rpow {α : ℝ} (hα : 0 < α) (z : Pos) :
    ‖rieszKernel α z‖ ≤ ‖z‖ ^ (-α) := by
  by_cases hz : z = 0
  · subst hz
    have hzp : (0 : ℝ) ^ (-α) = 0 := Real.zero_rpow (by linarith : -α ≠ 0)
    simp [rieszKernel_zero, hzp]
  · exact le_of_eq (norm_rieszKernel α hz)

lemma measurable_DKsmooth (α : ℝ) : Measurable (DKsmooth α) := by
  unfold DKsmooth
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_fderiv ℝ (rieszKernel α))

/-- The Gaussian Riesz field `E(x) = ∫ gaussPos(y) K(x-y) dy`. -/
noncomputable def gaussField (α : ℝ) (x : Pos) : Pos :=
  ∫ y : Pos, gaussPos y • rieszKernel α (x - y)

/-- Its formal derivative `∫ gaussPos(y) DK(x-y) dy`. -/
noncomputable def gaussFieldDeriv (α : ℝ) (x : Pos) : Pos →L[ℝ] Pos :=
  ∫ y : Pos, gaussPos y • DKsmooth α (x - y)

lemma gaussField_integrand_integrable {α : ℝ} (hα : IsRieszExponent α) (x : Pos) :
    Integrable (fun y : Pos => gaussPos y • rieszKernel α (x - y))
      (volume : Measure Pos) := by
  have hdom : Integrable (fun y : Pos => gaussPos y * ‖x - y‖ ^ (-α))
      (volume : Measure Pos) :=
    integrable_gaussPos_mul_rpow_sub hα.pos.le hα.lt_three x
  have hmeas : AEStronglyMeasurable
      (fun y : Pos => gaussPos y • rieszKernel α (x - y)) (volume : Measure Pos) := by
    have h1 : Measurable gaussPos := gaussPos_continuous.measurable
    have h2 : Measurable (fun y : Pos => rieszKernel α (x - y)) :=
      (measurable_rieszKernel α).comp (measurable_const.sub measurable_id)
    exact (h1.smul h2).aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_smul, Real.norm_of_nonneg (gaussPos_nonneg y)]
  exact mul_le_mul_of_nonneg_left (norm_rieszKernel_le_rpow hα.pos (x - y)) (gaussPos_nonneg y)

lemma gaussFieldDeriv_integrand_integrable {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (x : Pos) :
    Integrable (fun y : Pos => gaussPos y • DKsmooth α (x - y))
      (volume : Measure Pos) := by
  have hdom : Integrable (fun y : Pos => gaussPos y * ‖x - y‖ ^ (-(1 + α)))
      (volume : Measure Pos) :=
    integrable_gaussPos_mul_rpow_sub (q := 1 + α) (by linarith) (by linarith) x
  have hdom2 : Integrable (fun y : Pos => (2 + α) *
      (gaussPos y * ‖x - y‖ ^ (-(1 + α)))) (volume : Measure Pos) :=
    hdom.const_mul (2 + α)
  have hmeas : AEStronglyMeasurable
      (fun y : Pos => gaussPos y • DKsmooth α (x - y)) (volume : Measure Pos) := by
    have h1 : Measurable gaussPos := gaussPos_continuous.measurable
    have h2 : Measurable (fun y : Pos => DKsmooth α (x - y)) :=
      (measurable_DKsmooth α).comp (measurable_const.sub measurable_id)
    exact (h1.smul h2).aestronglyMeasurable
  refine hdom2.mono' hmeas (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_smul, Real.norm_of_nonneg (gaussPos_nonneg y)]
  calc gaussPos y * ‖DKsmooth α (x - y)‖
      ≤ gaussPos y * ((2 + α) * ‖x - y‖ ^ (-(1 + α))) :=
        mul_le_mul_of_nonneg_left (norm_DKsmooth_le hα1 (x - y)) (gaussPos_nonneg y)
    _ = (2 + α) * (gaussPos y * ‖x - y‖ ^ (-(1 + α))) := by ring


/-- The Riesz field of the even Gaussian vanishes at the origin: the
integrand is odd and integrable. -/
lemma gaussField_zero {α : ℝ} (hα : IsRieszExponent α) : gaussField α 0 = 0 := by
  unfold gaussField
  have hzs : (∫ y : Pos, gaussPos y • rieszKernel α (0 - y)) =
      ∫ y : Pos, gaussPos y • rieszKernel α (-y) := by
    apply integral_congr_ae
    filter_upwards with y
    rw [zero_sub]
  rw [hzs]
  set I : Pos := ∫ y : Pos, gaussPos y • rieszKernel α (-y)
  set J : Pos := ∫ y : Pos, gaussPos y • rieszKernel α y
  change I = 0
  have hJeq : J = I := by
    have hneg := integral_neg_eq_self (fun y : Pos => gaussPos y • rieszKernel α (-y))
      (volume : Measure Pos)
    have hc : (fun y : Pos => gaussPos (-y) • rieszKernel α (-(-y))) =
        fun y : Pos => gaussPos y • rieszKernel α y := by
      funext y
      rw [gaussPos_neg, neg_neg]
    rw [hc] at hneg
    exact hneg
  have hIeq : I = -J := by
    rw [← integral_neg (fun y : Pos => gaussPos y • rieszKernel α y)]
    apply integral_congr_ae
    filter_upwards with y
    simp [I, rieszKernel_neg]
  have hIn : I = -I := by
    calc I = -J := hIeq
      _ = -I := by rw [hJeq]
  have hzero : I + I = 0 := by
    have hstep : I + I = (-I) + I := congrArg (fun v : Pos => v + I) hIn
    rw [hstep, neg_add_cancel]
  have h2 : (2 : ℝ) • I = 0 := by
    rw [two_smul]
    exact hzero
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

lemma integrableOn_ball_rpow_norm_sub' {q r : ℝ} (hq3 : q < 3) (x : Pos) (hr : 0 < r) :
    IntegrableOn (fun y : Pos => ‖x - y‖ ^ (-q)) (Metric.ball x r)
      (volume : Measure Pos) := by
  have hbase : IntegrableOn (fun z : Pos => ‖z‖ ^ (-q)) (Metric.ball (0 : Pos) r)
      (volume : Measure Pos) := by
    have hd : 1 ≤ Module.finrank ℝ Pos := by
      rw [finrank_pos_eq_three]; norm_num
    have hdimq : q < (Module.finrank ℝ Pos : ℝ) := by
      rw [finrank_pos_eq_three]; exact hq3
    refine MeasureTheory.integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) hd hdimq ?_ ?_
    · filter_upwards with z
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      simp
    · exact (measurable_norm.pow_const (-q)).aestronglyMeasurable
  have hmp : MeasurePreserving (fun y : Pos => x - y) volume volume :=
    Measure.measurePreserving_sub_left volume x
  have hemb : MeasurableEmbedding (fun y : Pos => x - y) :=
    Homeomorph.measurableEmbedding (Homeomorph.subLeft x)
  have hpre : (fun y : Pos => x - y) ⁻¹' Metric.ball (0 : Pos) r = Metric.ball x r := by
    ext y
    simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  have h := (hmp.integrableOn_comp_preimage hemb (f := fun z : Pos => ‖z‖ ^ (-q))
    (s := Metric.ball (0 : Pos) r)).2 hbase
  rw [hpre] at h
  exact h

lemma setIntegral_gaussPos_mul_rpow_le_ball (x0 : Pos) {q r : ℝ}
    (hq0 : 0 < q) (hq3 : q < 3) (hr : 0 < r) :
    (∫ y in Metric.ball x0 r, gaussPos y * ‖x0 - y‖ ^ (-q) ∂(volume : Measure Pos)) ≤
      gaussPos 0 * (4 * Real.pi * r ^ (3 - q) / (3 - q)) := by
  have hgint : IntegrableOn (fun y : Pos => gaussPos y * ‖x0 - y‖ ^ (-q))
      (Metric.ball x0 r) volume :=
    (integrable_gaussPos_mul_rpow_sub hq0.le hq3 x0).integrableOn
  have hwint : IntegrableOn (fun y : Pos => ‖x0 - y‖ ^ (-q))
      (Metric.ball x0 r) volume :=
    integrableOn_ball_rpow_norm_sub' hq3 x0 hr
  have hmono : (∫ y in Metric.ball x0 r, gaussPos y * ‖x0 - y‖ ^ (-q) ∂(volume : Measure Pos)) ≤
      ∫ y in Metric.ball x0 r, gaussPos 0 * ‖x0 - y‖ ^ (-q) ∂(volume : Measure Pos) := by
    refine setIntegral_mono_on hgint (hwint.const_mul (gaussPos 0)) measurableSet_ball ?_
    intro y hy
    exact mul_le_mul_of_nonneg_right (gaussPos_le_const y)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hch : (∫ y in Metric.ball x0 r, ‖x0 - y‖ ^ (-q) ∂(volume : Measure Pos)) =
      ∫ z in Metric.ball (0 : Pos) r, ‖z‖ ^ (-q) ∂(volume : Measure Pos) := by
    have hmp : MeasurePreserving (fun y : Pos => x0 - y) volume volume :=
      Measure.measurePreserving_sub_left volume x0
    have hemb : MeasurableEmbedding (fun y : Pos => x0 - y) :=
      Homeomorph.measurableEmbedding (Homeomorph.subLeft x0)
    have hpre : (fun y : Pos => x0 - y) ⁻¹' Metric.ball (0 : Pos) r = Metric.ball x0 r := by
      ext y
      simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    have h := hmp.setIntegral_preimage_emb hemb (fun z : Pos => ‖z‖ ^ (-q))
      (Metric.ball (0 : Pos) r)
    rw [hpre] at h
    exact h
  refine hmono.trans ?_
  rw [integral_const_mul, hch, integral_ball_rpow_norm hq0 hq3 hr]

end S5Counterexample
