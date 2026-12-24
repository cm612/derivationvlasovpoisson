module

public import RieszChaos.Proofs.Centring
public import RieszChaos.Proofs.SchurOperator
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Scalar Riesz convolution bounds (swarm m10, direction d4)

Weighted near/far estimates for the convolution of two Riesz kernels on
`Pos = ℝ³`, with a weight `w` satisfying the Schwartz-type decay
`w x ≤ Cw (1 + ‖x‖)^{-4}`.  The main result gives the endpoint/sharp
bound `∫ |x-X|^{-α} |x-X'|^{-α} w(x) dx ≤ C (1 + |X-X'|^{-1})` for
`1 < α ≤ 2`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace RieszChaos.SwarmM10

open RieszChaos
open RieszChaos.Proofs

/-! ## Basic norm identity and weighted potential -/

/-- Norm of the Riesz kernel equals the scalar power, including at `0`
where both sides vanish. -/
lemma norm_rieszKernel_eq (α : ℝ) (hα0 : α ≠ 0) (y : Pos) :
    ‖rieszKernel α y‖ = ‖y‖ ^ (-α) := by
  by_cases hy : y = 0
  · subst hy
    rw [rieszKernel_zero, norm_zero, Real.zero_rpow (neg_ne_zero.mpr hα0)]
  · exact norm_rieszKernel α hy

lemma integrableOn_rpow_norm_ball_one {α : ℝ} (hα : α < 3) :
    IntegrableOn (fun y : Pos => ‖y‖ ^ (-α)) (Metric.ball (0 : Pos) 1) volume := by
  refine MeasureTheory.integrableOn_ball_of_norm_le_rpow
    (μ := (volume : Measure Pos)) (f := fun y : Pos => ‖y‖ ^ (-α)) (C := 1)
    (α := α) (r := 1) ?_ ?_ ?_ ?_
  · rw [finrank_euclideanSpace_fin]; norm_num
  · simpa [finrank_euclideanSpace_fin] using hα
  · exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)]
      simp
  · exact (measurable_norm.pow_const (-α)).aestronglyMeasurable

lemma integrableOn_rpow_sub_ball {α : ℝ} (hα : α < 3) (Y : Pos) :
    IntegrableOn (fun x : Pos => ‖x - Y‖ ^ (-α)) (Metric.ball Y 1) volume := by
  have h0 := integrableOn_rpow_norm_ball_one (α := α) hα
  have hmp : MeasurePreserving (fun x : Pos => x - Y) volume volume :=
    measurePreserving_sub_right volume Y
  have hemb : MeasurableEmbedding (fun x : Pos => x - Y) :=
    (MeasurableEquiv.subRight Y).measurableEmbedding
  have hpre : (fun x : Pos => x - Y) ⁻¹' Metric.ball (0 : Pos) 1 = Metric.ball Y 1 := by
    ext x
    simp [Metric.mem_ball, dist_eq_norm]
  have hcomp : (fun y : Pos => ‖y‖ ^ (-α)) ∘ (fun x : Pos => x - Y)
      = fun x : Pos => ‖x - Y‖ ^ (-α) := rfl
  have := (hmp.integrableOn_comp_preimage hemb (f := fun y : Pos => ‖y‖ ^ (-α))
      (s := Metric.ball (0 : Pos) 1)).2 h0
  rwa [hcomp, hpre] at this

lemma integrable_indicator_compl_rpow {α : ℝ} (hα : 1 < α) :
    Integrable (fun y : Pos => (Metric.ball (0 : Pos) 1)ᶜ.indicator
      (fun y : Pos => ‖y‖ ^ (-(α + 4 : ℝ))) y) volume := by
  have hr : (Module.finrank ℝ Pos : ℝ) < α + 4 := by
    rw [finrank_euclideanSpace_fin]; norm_num; linarith [hα]
  have hbase : Integrable (fun y : Pos => (1 + ‖y‖) ^ (-(α + 4 : ℝ))) volume :=
    integrable_one_add_norm (μ := (volume : Measure Pos)) hr
  have hmaj : Integrable (fun y : Pos => (2 : ℝ) ^ (α + 4) *
      (1 + ‖y‖) ^ (-(α + 4 : ℝ))) volume :=
    hbase.const_mul ((2 : ℝ) ^ (α + 4))
  have hf_meas : AEStronglyMeasurable (fun y : Pos =>
      (Metric.ball (0 : Pos) 1)ᶜ.indicator (fun y : Pos => ‖y‖ ^ (-(α + 4 : ℝ))) y) volume :=
    ((measurable_norm.pow_const (-(α + 4 : ℝ))).indicator measurableSet_ball.compl).aestronglyMeasurable
  refine Integrable.mono' hmaj hf_meas (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ Metric.ball (0 : Pos) 1
  · rw [Set.indicator_of_notMem (by simpa using hy)]
    have hnn : 0 ≤ (2 : ℝ) ^ (α + 4) * (1 + ‖y‖) ^ (-(α + 4 : ℝ)) :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _)
    simpa using hnn
  · rw [Set.indicator_of_mem (by simpa using hy)]
    have hy1 : (1 : ℝ) ≤ ‖y‖ := by
      rw [Metric.mem_ball, dist_zero_right] at hy
      exact not_lt.1 hy
    have hnorm : ‖‖y‖ ^ (-(α + 4 : ℝ))‖ = ‖y‖ ^ (-(α + 4 : ℝ)) :=
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)
    rw [hnorm]
    have hle : 1 + ‖y‖ ≤ 2 * ‖y‖ := by linarith
    have hpos : 0 < 1 + ‖y‖ := by positivity
    have hneg : -(α + 4 : ℝ) ≤ 0 := by linarith
    have hrpow : (2 * ‖y‖) ^ (-(α + 4 : ℝ)) ≤ (1 + ‖y‖) ^ (-(α + 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hpos hle hneg
    have hmul := mul_le_mul_of_nonneg_left hrpow
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (α + 4))
    have hkey : (2 : ℝ) ^ (α + 4) * (2 * ‖y‖) ^ (-(α + 4 : ℝ)) = ‖y‖ ^ (-(α + 4 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) (norm_nonneg y)]
      have hpow : (2 : ℝ) ^ (α + 4) * (2 : ℝ) ^ (-(α + 4)) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
      calc (2 : ℝ) ^ (α + 4) * ((2 : ℝ) ^ (-(α + 4)) * ‖y‖ ^ (-(α + 4)))
          = ((2 : ℝ) ^ (α + 4) * (2 : ℝ) ^ (-(α + 4))) * ‖y‖ ^ (-(α + 4)) := by ring
        _ = 1 * ‖y‖ ^ (-(α + 4)) := by rw [hpow]
        _ = ‖y‖ ^ (-(α + 4)) := one_mul _
    rw [← hkey]
    exact hmul


/-! ## Translation helpers and integrability -/

lemma indicator_ball_sub_eq (Y : Pos) (f : Pos → ℝ) :
    (Metric.ball Y 1).indicator (fun x : Pos => f (x - Y)) =
      fun x : Pos => (Metric.ball (0 : Pos) 1).indicator f (x - Y) := by
  funext x
  have hiff : x ∈ Metric.ball Y 1 ↔ x - Y ∈ Metric.ball (0 : Pos) 1 := by
    simp [Metric.mem_ball, dist_eq_norm]
  by_cases hx : x ∈ Metric.ball Y 1
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.mp hx)]
  · have hx' : x - Y ∉ Metric.ball (0 : Pos) 1 := fun h => hx (hiff.mpr h)
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']

lemma indicator_compl_ball_sub_eq (Y : Pos) (f : Pos → ℝ) :
    (Metric.ball Y 1)ᶜ.indicator (fun x : Pos => f (x - Y)) =
      fun x : Pos => (Metric.ball (0 : Pos) 1)ᶜ.indicator f (x - Y) := by
  funext x
  have hiff : x ∈ (Metric.ball Y 1)ᶜ ↔ x - Y ∈ (Metric.ball (0 : Pos) 1)ᶜ := by
    simp [Metric.mem_ball, dist_eq_norm]
  by_cases hx : x ∈ (Metric.ball Y 1)ᶜ
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.mp hx)]
  · have hx' : x - Y ∉ (Metric.ball (0 : Pos) 1)ᶜ := fun h => hx (hiff.mpr h)
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']

lemma integral_indicator_ball_sub {α : ℝ} (Y : Pos) :
    ∫ x : Pos, (Metric.ball Y 1).indicator (fun x : Pos => ‖x - Y‖ ^ (-α)) x ∂volume =
      ∫ y : Pos, (Metric.ball (0 : Pos) 1).indicator (fun y : Pos => ‖y‖ ^ (-α)) y ∂volume := by
  have h := indicator_ball_sub_eq Y (fun y : Pos => ‖y‖ ^ (-α))
  rw [h]
  exact MeasureTheory.integral_sub_right_eq_self
    (fun y : Pos => (Metric.ball (0 : Pos) 1).indicator (fun y : Pos => ‖y‖ ^ (-α)) y) Y

lemma integral_indicator_compl_ball_sub {α : ℝ} (Y : Pos) :
    ∫ x : Pos, (Metric.ball Y 1)ᶜ.indicator (fun x : Pos => ‖x - Y‖ ^ (-(α + 4 : ℝ))) x ∂volume =
      ∫ y : Pos, (Metric.ball (0 : Pos) 1)ᶜ.indicator (fun y : Pos => ‖y‖ ^ (-(α + 4 : ℝ))) y ∂volume := by
  have h := indicator_compl_ball_sub_eq Y (fun y : Pos => ‖y‖ ^ (-(α + 4 : ℝ)))
  rw [h]
  exact MeasureTheory.integral_sub_right_eq_self
    (fun y : Pos => (Metric.ball (0 : Pos) 1)ᶜ.indicator (fun y : Pos => ‖y‖ ^ (-(α + 4 : ℝ))) y) Y

lemma integrable_indicator_ball_sub_rpow {α : ℝ} (hα : α < 3) (Y : Pos) :
    Integrable (fun x : Pos => (Metric.ball Y 1).indicator
      (fun x : Pos => ‖x - Y‖ ^ (-α)) x) volume :=
  (integrable_indicator_iff measurableSet_ball).2 (integrableOn_rpow_sub_ball hα Y)

lemma integrable_indicator_compl_ball_sub_rpow {α : ℝ} (hα : 1 < α) (Y : Pos) :
    Integrable (fun x : Pos => (Metric.ball Y 1)ᶜ.indicator
      (fun x : Pos => ‖x - Y‖ ^ (-(α + 4 : ℝ))) x) volume := by
  have h0 : IntegrableOn (fun y : Pos => ‖y‖ ^ (-(α + 4 : ℝ)))
      (Metric.ball (0 : Pos) 1)ᶜ volume :=
    (integrable_indicator_iff measurableSet_ball.compl).1 (integrable_indicator_compl_rpow hα)
  have hmp : MeasurePreserving (fun x : Pos => x - Y) volume volume :=
    measurePreserving_sub_right volume Y
  have hemb : MeasurableEmbedding (fun x : Pos => x - Y) :=
    (MeasurableEquiv.subRight Y).measurableEmbedding
  have hpre : (fun x : Pos => x - Y) ⁻¹' (Metric.ball (0 : Pos) 1)ᶜ =
      (Metric.ball Y 1)ᶜ := by
    ext x
    simp [Metric.mem_ball, dist_eq_norm]
  have h1 := (hmp.integrableOn_comp_preimage hemb (f := fun y : Pos => ‖y‖ ^ (-(α + 4 : ℝ)))
      (s := (Metric.ball (0 : Pos) 1)ᶜ)).2 h0
  have h1' : IntegrableOn (fun x : Pos => ‖x - Y‖ ^ (-(α + 4 : ℝ)))
      (Metric.ball Y 1)ᶜ volume := by
    have hcomp : (fun y : Pos => ‖y‖ ^ (-(α + 4 : ℝ))) ∘ (fun x : Pos => x - Y)
        = fun x : Pos => ‖x - Y‖ ^ (-(α + 4 : ℝ)) := rfl
    rwa [hcomp, hpre] at h1
  exact (integrable_indicator_iff measurableSet_ball.compl).2 h1'

lemma integrable_of_weight_le {Cw : ℝ} (_hCw : 0 ≤ Cw) {w : Pos → ℝ}
    (hw0 : ∀ x, 0 ≤ w x) (hw_meas : AEStronglyMeasurable w volume)
    (hw : ∀ x, w x ≤ Cw * (1 + ‖x‖) ^ (-(4 : ℝ))) :
    Integrable w volume := by
  have h4 : Integrable (fun x : Pos => (1 + ‖x‖) ^ (-(4 : ℝ))) volume := pr_ipow4_integrable
  have hmaj : Integrable (fun x : Pos => Cw * (1 + ‖x‖) ^ (-(4 : ℝ))) volume :=
    h4.const_mul Cw
  refine Integrable.mono' hmaj hw_meas (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (hw0 x)]
  exact hw x

/-! ## Weighted Riesz potential bound -/

theorem weighted_riesz_potential_le {α Cw : ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hCw : 0 ≤ Cw)
    {w : Pos → ℝ} (hw0 : ∀ x, 0 ≤ w x) (hw_meas : AEStronglyMeasurable w volume)
    (hw : ∀ x, w x ≤ Cw * (1 + ‖x‖) ^ (-(4 : ℝ))) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ Y : Pos,
      Integrable (fun x : Pos => ‖x - Y‖ ^ (-α) * w x) volume ∧
      ∫ x : Pos, ‖x - Y‖ ^ (-α) * w x ≤ J := by
  classical
  have hα3 : α < 3 := by linarith
  have hw_int : Integrable w volume := integrable_of_weight_le hCw hw0 hw_meas hw
  set Iball : ℝ := ∫ x : Pos,
    (Metric.ball (0 : Pos) 1).indicator (fun y : Pos => ‖y‖ ^ (-α)) x ∂volume with hIball
  set Jext : ℝ := ∫ y : Pos,
    (Metric.ball (0 : Pos) 1)ᶜ.indicator (fun y : Pos => ‖y‖ ^ (-(α + 4 : ℝ))) y ∂volume with hJext
  set M4 : ℝ := ∫ x : Pos, (1 + ‖x‖) ^ (-(4 : ℝ)) ∂volume with hM4
  refine ⟨Cw * (Iball + 16 * Jext + (3 : ℝ) ^ α * M4), ?_, fun Y => ?_⟩
  · have hI : 0 ≤ Iball := by
      rw [hIball]
      exact integral_nonneg fun x =>
        Set.indicator_nonneg (fun y _ => Real.rpow_nonneg (norm_nonneg y) _) x
    have hJ : 0 ≤ Jext := by
      rw [hJext]
      exact integral_nonneg fun y =>
        Set.indicator_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg z) _) y
    have hM : 0 ≤ M4 := by
      rw [hM4]
      exact integral_nonneg fun x => Real.rpow_nonneg (by positivity) _
    have h3 : 0 ≤ (3 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
    have hsum : 0 ≤ Iball + 16 * Jext + (3 : ℝ) ^ α * M4 := by
      have h16 : 0 ≤ 16 * Jext := by positivity
      have h3M : 0 ≤ (3 : ℝ) ^ α * M4 := mul_nonneg h3 hM
      linarith
    exact mul_nonneg hCw hsum
  · let f1 : Pos → ℝ := fun x =>
      (Metric.ball Y 1).indicator (fun x : Pos => ‖x - Y‖ ^ (-α)) x
    let f2 : Pos → ℝ := fun x =>
      (Metric.ball Y 1)ᶜ.indicator (fun x : Pos => ‖x - Y‖ ^ (-(α + 4 : ℝ))) x
    let f3 : Pos → ℝ := fun x => (1 + ‖x‖) ^ (-(4 : ℝ))
    let F : Pos → ℝ := fun x => Cw * (f1 x + 16 * f2 x + (3 : ℝ) ^ α * f3 x)
    have hf1 : Integrable f1 volume := integrable_indicator_ball_sub_rpow hα3 Y
    have hf2 : Integrable f2 volume := integrable_indicator_compl_ball_sub_rpow hα1 Y
    have hf3 : Integrable f3 volume := pr_ipow4_integrable
    have hFint : Integrable F volume := by
      have h := (hf1.add (hf2.const_mul 16)).add (hf3.const_mul ((3 : ℝ) ^ α))
      exact h.const_mul Cw
    have hpt : ∀ x : Pos, ‖x - Y‖ ^ (-α) * w x ≤ F x := by
      intro x
      have h4le : f3 x ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by norm_num)
      by_cases hx : x ∈ Metric.ball Y 1
      · have hf1x : f1 x = ‖x - Y‖ ^ (-α) := by
          simp [f1, Set.indicator_of_mem hx]
        have hf2x : f2 x = 0 := by
          have hx' : x ∉ (Metric.ball Y 1)ᶜ := fun h => h hx
          simp [f2, Set.indicator_of_notMem hx']
        change ‖x - Y‖ ^ (-α) * w x ≤ Cw * (f1 x + 16 * f2 x + (3 : ℝ) ^ α * f3 x)
        rw [hf1x, hf2x]
        -- pointwise
        have hwle : w x ≤ Cw := by
          calc w x ≤ Cw * f3 x := hw x
            _ ≤ Cw * 1 := mul_le_mul_of_nonneg_left h4le hCw
            _ = Cw := mul_one Cw
        have hnonneg3 : 0 ≤ (3 : ℝ) ^ α * f3 x :=
          mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _)
        show ‖x - Y‖ ^ (-α) * w x ≤ Cw * (‖x - Y‖ ^ (-α) + 16 * 0 + (3 : ℝ) ^ α * f3 x)
        have h1 : ‖x - Y‖ ^ (-α) * w x ≤ ‖x - Y‖ ^ (-α) * Cw :=
          mul_le_mul_of_nonneg_left hwle (Real.rpow_nonneg (norm_nonneg _) _)
        have h2 : 0 ≤ ‖x - Y‖ ^ (-α) * Cw :=
          mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hCw
        nlinarith [hnonneg3, h1, h2]
      · have hxc : x ∈ (Metric.ball Y 1)ᶜ := hx
        have hdist1 : (1 : ℝ) ≤ ‖x - Y‖ := by
          have hlt : ¬ dist x Y < 1 := by simpa [Metric.mem_ball] using hx
          rw [dist_eq_norm] at hlt
          exact not_lt.1 hlt
        have hdistpos : 0 < ‖x - Y‖ := by linarith
        have hf1x : f1 x = 0 := by
          simp [f1, Set.indicator_of_notMem hx]
        have hf2x : f2 x = ‖x - Y‖ ^ (-(α + 4 : ℝ)) := by
          simp [f2, Set.indicator_of_mem hxc]
        change ‖x - Y‖ ^ (-α) * w x ≤ Cw * (f1 x + 16 * f2 x + (3 : ℝ) ^ α * f3 x)
        rw [hf1x, hf2x]
        by_cases hhalf : ‖x‖ < ‖x - Y‖ / 2
        · -- near origin regime
          have hYhalf : (1 : ℝ) / 2 < ‖Y‖ := by
            have htri : ‖x - Y‖ ≤ ‖x‖ + ‖Y‖ := norm_sub_le x Y
            linarith
          have htri2 : ‖Y‖ ≤ ‖x - Y‖ + ‖x‖ := by
            calc ‖Y‖ = ‖(Y - x) + x‖ := by abel_nf
              _ ≤ ‖Y - x‖ + ‖x‖ := norm_add_le _ _
              _ = ‖x - Y‖ + ‖x‖ := by rw [norm_sub_rev]
          have hdist_lower : 2 * ‖Y‖ / 3 < ‖x - Y‖ := by linarith
          have hYpos : 0 < ‖Y‖ := by linarith
          have hpow_le : ‖x - Y‖ ^ (-α) ≤ (3 : ℝ) ^ α := by
            have hbase_pos : 0 < 2 * ‖Y‖ / 3 := by positivity
            have hstep : ‖x - Y‖ ^ (-α) ≤ (2 * ‖Y‖ / 3) ^ (-α) :=
              Real.rpow_le_rpow_of_nonpos hbase_pos hdist_lower.le (by linarith)
            have hrewrite : (2 * ‖Y‖ / 3) ^ (-α) = (3 : ℝ) ^ α * (2 * ‖Y‖) ^ (-α) := by
              rw [Real.div_rpow (by positivity : (0 : ℝ) ≤ 2 * ‖Y‖) (by norm_num : (0 : ℝ) ≤ 3)]
              rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), div_inv_eq_mul]
              field_simp
            have h2Y : (1 : ℝ) ≤ 2 * ‖Y‖ := by linarith
            have hdrop : (2 * ‖Y‖) ^ (-α) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos h2Y (by linarith)
            have h3nn : 0 ≤ (3 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
            have := mul_le_mul_of_nonneg_left hdrop h3nn
            rw [mul_one] at this
            exact hstep.trans (hrewrite.trans_le this)
          have hwle : w x ≤ Cw * (1 + ‖x‖) ^ (-(4 : ℝ)) := hw x
          have hprod : ‖x - Y‖ ^ (-α) * w x ≤ Cw * ((3 : ℝ) ^ α * f3 x) := by
            calc ‖x - Y‖ ^ (-α) * w x
                ≤ (3 : ℝ) ^ α * w x :=
                  mul_le_mul_of_nonneg_right hpow_le (hw0 x)
              _ ≤ (3 : ℝ) ^ α * (Cw * f3 x) :=
                  mul_le_mul_of_nonneg_left hwle (Real.rpow_nonneg (by norm_num) _)
              _ = Cw * ((3 : ℝ) ^ α * f3 x) := by ring
          have hnonneg16 : 0 ≤ 16 * ‖x - Y‖ ^ (-(α + 4 : ℝ)) :=
            mul_nonneg (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _)
          have hstep : Cw * ((3 : ℝ) ^ α * f3 x) ≤
              Cw * (0 + 16 * ‖x - Y‖ ^ (-(α + 4 : ℝ)) + (3 : ℝ) ^ α * f3 x) :=
            mul_le_mul_of_nonneg_left (by linarith) hCw
          exact hprod.trans hstep
        · -- away from origin regime
          have hge : ‖x - Y‖ / 2 ≤ ‖x‖ := le_of_not_gt hhalf
          have hadd_le : ‖x - Y‖ / 2 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
          have hposhalf : 0 < ‖x - Y‖ / 2 := by positivity
          have hpow4 : (1 + ‖x‖) ^ (-(4 : ℝ)) ≤ (‖x - Y‖ / 2) ^ (-(4 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hposhalf hadd_le (by norm_num)
          have h16 : (‖x - Y‖ / 2) ^ (-(4 : ℝ)) = 16 * ‖x - Y‖ ^ (-(4 : ℝ)) := by
            rw [show ‖x - Y‖ / 2 = ‖x - Y‖ * (2 : ℝ)⁻¹ by ring]
            rw [Real.mul_rpow (norm_nonneg _) (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
            have h2 : ((2 : ℝ)⁻¹) ^ (-(4 : ℝ)) = (16 : ℝ) := by
              rw [show -(4 : ℝ) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
              norm_num
            rw [h2]
            ring
          have hwle : w x ≤ Cw * (16 * ‖x - Y‖ ^ (-(4 : ℝ))) := by
            calc w x ≤ Cw * (1 + ‖x‖) ^ (-(4 : ℝ)) := hw x
              _ ≤ Cw * (‖x - Y‖ / 2) ^ (-(4 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hpow4 hCw
              _ = Cw * (16 * ‖x - Y‖ ^ (-(4 : ℝ))) := by rw [h16]
          have hexp : ‖x - Y‖ ^ (-α) * ‖x - Y‖ ^ (-(4 : ℝ)) =
              ‖x - Y‖ ^ (-(α + 4 : ℝ)) := by
            rw [← Real.rpow_add hdistpos]
            congr 1
            ring
          have hprod : ‖x - Y‖ ^ (-α) * w x ≤
              Cw * (16 * ‖x - Y‖ ^ (-(α + 4 : ℝ))) := by
            calc ‖x - Y‖ ^ (-α) * w x
                ≤ ‖x - Y‖ ^ (-α) * (Cw * (16 * ‖x - Y‖ ^ (-(4 : ℝ)))) :=
                  mul_le_mul_of_nonneg_left hwle (Real.rpow_nonneg (norm_nonneg _) _)
              _ = Cw * (16 * (‖x - Y‖ ^ (-α) * ‖x - Y‖ ^ (-(4 : ℝ)))) := by ring
              _ = Cw * (16 * ‖x - Y‖ ^ (-(α + 4 : ℝ))) := by rw [hexp]
          have hterm_nonneg : 0 ≤ (3 : ℝ) ^ α * f3 x :=
            mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _)
          have hrhs : Cw * (16 * ‖x - Y‖ ^ (-(α + 4 : ℝ))) ≤
              Cw * (0 + 16 * ‖x - Y‖ ^ (-(α + 4 : ℝ)) + (3 : ℝ) ^ α * f3 x) :=
            mul_le_mul_of_nonneg_left (by linarith) hCw
          exact hprod.trans hrhs
    have hLHSint : Integrable (fun x : Pos => ‖x - Y‖ ^ (-α) * w x) volume := by
      refine Integrable.mono' hFint ?_ (Filter.Eventually.of_forall fun x => ?_)
      · exact ((measurable_norm.comp (measurable_id.sub measurable_const)).pow_const (-α)).aestronglyMeasurable.mul hw_meas
      · rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hw0 x))]
        exact hpt x
    have hle : ∫ x : Pos, ‖x - Y‖ ^ (-α) * w x ≤ ∫ x : Pos, F x :=
      integral_mono hLHSint hFint hpt
    have hval : ∫ x : Pos, F x = Cw * (Iball + 16 * Jext + (3 : ℝ) ^ α * M4) := by
      have hF_eq : F = fun x => Cw * (f1 x + 16 * f2 x + (3 : ℝ) ^ α * f3 x) := rfl
      have hadd16 : Integrable (fun x => f1 x + 16 * f2 x) volume := hf1.add (hf2.const_mul 16)
      have hadd3 : Integrable (fun x => (3 : ℝ) ^ α * f3 x) volume :=
        hf3.const_mul ((3 : ℝ) ^ α)
      have hI : ∫ x : Pos, f1 x ∂volume = Iball := by
        rw [hIball]
        exact integral_indicator_ball_sub (α := α) Y
      have hJ : ∫ x : Pos, f2 x ∂volume = Jext := by
        rw [hJext]
        exact integral_indicator_compl_ball_sub (α := α) Y
      have hM : ∫ x : Pos, f3 x ∂volume = M4 := by rw [hM4]
      have hInt2 : ∫ x : Pos, 16 * f2 x ∂volume = 16 * Jext := by
        rw [integral_const_mul, hJ]
      have hInt3 : ∫ x : Pos, (3 : ℝ) ^ α * f3 x ∂volume = (3 : ℝ) ^ α * M4 := by
        rw [integral_const_mul, hM]
      have hsplit1 : ∫ x : Pos, f1 x + 16 * f2 x + (3 : ℝ) ^ α * f3 x ∂volume =
          (∫ x : Pos, f1 x + 16 * f2 x ∂volume) + ∫ x : Pos, (3 : ℝ) ^ α * f3 x ∂volume := by
        simpa [Pi.add_apply] using integral_add hadd16 hadd3
      have hsplit2 : ∫ x : Pos, f1 x + 16 * f2 x ∂volume =
          (∫ x : Pos, f1 x ∂volume) + ∫ x : Pos, 16 * f2 x ∂volume := by
        simpa [Pi.add_apply] using integral_add hf1 (hf2.const_mul 16)
      rw [hF_eq, integral_const_mul, hsplit1, hsplit2, hI, hInt2, hInt3]
    exact ⟨hLHSint, hle.trans_eq hval⟩

noncomputable def ballRpowIntegral (α : ℝ) : ℝ :=
  ∫ x : Pos, (Metric.ball (0 : Pos) 1).indicator (fun y : Pos => ‖y‖ ^ (-α)) x ∂volume

lemma ballRpowIntegral_nonneg (α : ℝ) : 0 ≤ ballRpowIntegral α := by
  unfold ballRpowIntegral
  exact integral_nonneg fun x =>
    Set.indicator_nonneg (fun y _ => Real.rpow_nonneg (norm_nonneg y) _) x


/-! ## Radial integrals on `Pos = ℝ³` -/

lemma pos_radial_integral (F : ℝ → ℝ) :
    ∫ x : Pos, F ‖x‖ ∂volume =
      (3 : ℝ) * (volume : Measure Pos).real (Metric.ball (0 : Pos) 1) *
        ∫ y in Ioi (0 : ℝ), y ^ (2 : ℝ) * F y ∂volume := by
  have h := MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure Pos)) F
  rw [h, finrank_euclideanSpace_fin]
  simp [smul_eq_mul, mul_comm, mul_left_comm]

lemma radial_annulus_Ioi_eq {β a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ y in Ioi (0 : ℝ), y ^ (2 : ℝ) *
      (Set.Icc a b).indicator (fun y : ℝ => y ^ (-β)) y ∂volume =
    ∫ y in a..b, y ^ (2 - β) ∂volume := by
  have hfun : (fun y : ℝ => (Ioi (0 : ℝ)).indicator
        (fun y : ℝ => y ^ (2 : ℝ) * (Set.Icc a b).indicator (fun y : ℝ => y ^ (-β)) y) y)
      = fun y : ℝ => (Set.Icc a b).indicator (fun y : ℝ => y ^ (2 - β)) y := by
    funext y
    by_cases hy0 : y ∈ Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hy0]
      have hypos : 0 < y := hy0
      by_cases hyb : y ∈ Set.Icc a b
      · rw [Set.indicator_of_mem hyb, Set.indicator_of_mem hyb]
        have hadd : y ^ (2 : ℝ) * y ^ (-β) = y ^ ((2 : ℝ) + (-β)) :=
          (Real.rpow_add hypos (2 : ℝ) (-β)).symm
        rw [hadd]
        congr 1
      · rw [Set.indicator_of_notMem hyb, Set.indicator_of_notMem hyb, mul_zero]
    · have hyb : y ∉ Set.Icc a b := by
        intro hmem
        exact hy0 (lt_of_lt_of_le ha hmem.1)
      rw [Set.indicator_of_notMem hy0, Set.indicator_of_notMem hyb]
  calc ∫ y in Ioi (0 : ℝ), y ^ (2 : ℝ) *
        (Set.Icc a b).indicator (fun y : ℝ => y ^ (-β)) y ∂volume
      = ∫ y : ℝ, (Ioi (0 : ℝ)).indicator
          (fun y : ℝ => y ^ (2 : ℝ) * (Set.Icc a b).indicator (fun y : ℝ => y ^ (-β)) y) y ∂volume := by
        rw [integral_indicator measurableSet_Ioi]
    _ = ∫ y : ℝ, (Set.Icc a b).indicator (fun y : ℝ => y ^ (2 - β)) y ∂volume := by
        rw [hfun]
    _ = ∫ y in Set.Icc a b, y ^ (2 - β) ∂volume := by
        rw [integral_indicator measurableSet_Icc]
    _ = ∫ y in a..b, y ^ (2 - β) ∂volume := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

lemma interval_inv_le_inv {d : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1 / 2) :
    ∫ y in (2 * d)..1, y ^ (-1 : ℝ) ∂volume ≤ d⁻¹ := by
  have h2d0 : 0 < 2 * d := by linarith
  have hrewrite : ∫ y in (2 * d)..1, y ^ (-1 : ℝ) ∂volume =
      ∫ y in (2 * d)..1, y⁻¹ ∂volume := by
    congr 1
    funext y
    rw [Real.rpow_neg_one]
  rw [hrewrite, integral_inv_of_pos h2d0 (by norm_num : (0 : ℝ) < 1)]
  have hpos : 0 < (2 * d)⁻¹ := inv_pos.mpr h2d0
  have hlog := Real.log_le_sub_one_of_pos hpos
  have hle1 : Real.log ((2 * d)⁻¹) ≤ (2 * d)⁻¹ := by linarith
  have h2 : (2 * d)⁻¹ ≤ d⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div]
    exact one_div_le_one_div_of_le hd0 (by linarith : d ≤ 2 * d)
  have hone : (1 : ℝ) / (2 * d) = (2 * d)⁻¹ := one_div _
  rw [hone]
  exact hle1.trans h2

lemma interval_rpow_pred_le_abs_inv {q d : ℝ} (hq1 : -1 ≤ q) (hq2 : q < 1) (hq0 : q ≠ 0)
    (hd0 : 0 < d) (hd1 : d ≤ 1 / 2) :
    ∫ y in (2 * d)..1, y ^ (q - 1) ∂volume ≤ |q|⁻¹ * d⁻¹ := by
  have h2d0 : 0 < 2 * d := by linarith
  have h2d1 : 2 * d ≤ 1 := by linarith
  have hnotmem : (0 : ℝ) ∉ Set.uIcc (2 * d) 1 :=
    notMem_uIcc_of_lt h2d0 (by norm_num)
  have hrne : q - 1 ≠ -1 := by
    intro h
    apply hq0
    linarith
  have hval : ∫ y in (2 * d)..1, y ^ (q - 1) ∂volume = (1 - (2 * d) ^ q) / q := by
    have h := integral_rpow (a := 2 * d) (b := 1) (r := q - 1) (Or.inr ⟨hrne, hnotmem⟩)
    have hq' : (q - 1) + 1 = q := by ring
    rw [h, hq', Real.one_rpow]
  rw [hval]
  have hdle1 : d ≤ 1 := by linarith
  rcases lt_or_gt_of_ne hq0 with hneg | hpos
  · -- q < 0
    have hposq : 0 < -q := by linarith
    have hlt1 : (1 : ℝ) ≤ (2 * d) ^ q := by
      have h := Real.rpow_le_rpow_of_nonpos h2d0 h2d1 hneg.le
      simpa using h
    have hrewrite : (1 - (2 * d) ^ q) / q = ((2 * d) ^ q - 1) / (-q) := by
      field_simp
      ring
    rw [hrewrite]
    have hbound1 : ((2 * d) ^ q - 1) / (-q) ≤ (2 * d) ^ q / (-q) := by
      apply div_le_div_of_nonneg_right _ hposq.le
      linarith
    have hcalc : (2 * d) ^ q = (2 : ℝ) ^ q * d ^ q :=
      Real.mul_rpow (by norm_num) hd0.le
    have h2q : (2 : ℝ) ^ q ≤ 1 := by
      have h := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 2) hneg.le
      simpa using h
    have hdq : d ^ q ≤ d⁻¹ := by
      have hq1' : 0 ≤ q + 1 := by linarith
      have hdpow : d ^ (q + 1) ≤ 1 := by
        have h := Real.rpow_le_rpow hd0.le hdle1 hq1'
        simpa using h
      have hmul : d ^ q * d ≤ 1 := by
        have hadd := Real.rpow_add hd0 q 1
        rw [Real.rpow_one] at hadd
        rw [← hadd]
        exact hdpow
      have := (le_div_iff₀ hd0).2 hmul
      simpa [one_div] using this
    have h2d : (2 * d) ^ q ≤ d⁻¹ := by
      rw [hcalc]
      calc (2 : ℝ) ^ q * d ^ q ≤ 1 * d ^ q :=
            mul_le_mul_of_nonneg_right h2q (Real.rpow_nonneg hd0.le q)
        _ = d ^ q := one_mul _
        _ ≤ d⁻¹ := hdq
    have hbound2 : (2 * d) ^ q / (-q) ≤ d⁻¹ / (-q) :=
      div_le_div_of_nonneg_right h2d hposq.le
    have habs : |q| = -q := abs_of_neg hneg
    calc ((2 * d) ^ q - 1) / (-q)
        ≤ (2 * d) ^ q / (-q) := hbound1
      _ ≤ d⁻¹ / (-q) := hbound2
      _ = |q|⁻¹ * d⁻¹ := by rw [habs]; ring
  · -- q > 0
    have hnonneg : 0 ≤ (2 * d) ^ q := Real.rpow_nonneg h2d0.le q
    have hnum : 1 - (2 * d) ^ q ≤ 1 := by linarith
    have hbound1 : (1 - (2 * d) ^ q) / q ≤ 1 / q :=
      div_le_div_of_nonneg_right hnum hpos.le
    have hd_inv_ge_one : (1 : ℝ) ≤ d⁻¹ := by
      have hnn : 0 ≤ d⁻¹ := inv_nonneg.mpr hd0.le
      have h1 : (1 : ℝ) = d * d⁻¹ := (mul_inv_cancel₀ hd0.ne').symm
      have h2 : d * d⁻¹ ≤ 1 * d⁻¹ := mul_le_mul_of_nonneg_right hdle1 hnn
      rw [h1]
      simpa using h2
    have hbound2 : 1 / q ≤ (1 / q) * d⁻¹ := by
      have hqinv : 0 ≤ 1 / q := div_nonneg zero_le_one hpos.le
      calc 1 / q = (1 / q) * 1 := (mul_one _).symm
        _ ≤ (1 / q) * d⁻¹ := mul_le_mul_of_nonneg_left hd_inv_ge_one hqinv
    have habs : |q|⁻¹ = 1 / q := by rw [abs_of_pos hpos, one_div]
    calc (1 - (2 * d) ^ q) / q
        ≤ 1 / q := hbound1
      _ ≤ (1 / q) * d⁻¹ := hbound2
      _ = |q|⁻¹ * d⁻¹ := by rw [habs]

lemma annulus_rpow_integral_le {α d : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (hd0 : 0 < d) (hd1 : d ≤ 1 / 2) :
    ∫ x : Pos, (Set.Icc (2 * d) 1).indicator (fun y : ℝ => y ^ (-(2 * α))) ‖x‖ ∂volume ≤
      (3 * (volume : Measure Pos).real (Metric.ball (0 : Pos) 1)) *
        (if α = 3 / 2 then (1 : ℝ) else |3 - 2 * α|⁻¹) * d⁻¹ := by
  have h2d0 : 0 < 2 * d := by linarith
  have h2d1 : 2 * d ≤ 1 := by linarith
  rw [pos_radial_integral]
  have hrad := radial_annulus_Ioi_eq (β := 2 * α) (a := 2 * d) (b := 1) h2d0 h2d1
  rw [hrad]
  have hexp : (2 : ℝ) - 2 * α = (3 - 2 * α) - 1 := by ring
  rw [hexp]
  have hV : 0 ≤ 3 * (volume : Measure Pos).real (Metric.ball (0 : Pos) 1) := by
    have := measureReal_nonneg (μ := (volume : Measure Pos)) (s := Metric.ball (0 : Pos) 1)
    positivity
  have hpart : ∫ y in (2 * d)..1, y ^ (3 - 2 * α - 1) ∂volume ≤
      (if α = 3 / 2 then (1 : ℝ) else |3 - 2 * α|⁻¹) * d⁻¹ := by
    by_cases hαeq : α = 3 / 2
    · have hq0 : (3 - 2 * α) = 0 := by rw [hαeq]; norm_num
      rw [hq0, if_pos hαeq, zero_sub]
      simpa using interval_inv_le_inv hd0 hd1
    · have hq0 : (3 - 2 * α) ≠ 0 := by
        intro h; apply hαeq; linarith
      have hq1 : -1 ≤ 3 - 2 * α := by linarith
      have hq2 : 3 - 2 * α < 1 := by linarith
      rw [if_neg hαeq]
      exact interval_rpow_pred_le_abs_inv hq1 hq2 hq0 hd0 hd1
  calc 3 * (volume : Measure Pos).real (Metric.ball (0 : Pos) 1) *
        ∫ y in (2 * d)..1, y ^ (3 - 2 * α - 1) ∂volume
      ≤ 3 * (volume : Measure Pos).real (Metric.ball (0 : Pos) 1) *
          ((if α = 3 / 2 then (1 : ℝ) else |3 - 2 * α|⁻¹) * d⁻¹) :=
        mul_le_mul_of_nonneg_left hpart hV
    _ = 3 * (volume : Measure Pos).real (Metric.ball (0 : Pos) 1) *
          (if α = 3 / 2 then (1 : ℝ) else |3 - 2 * α|⁻¹) * d⁻¹ := by ring


/-! ## Scaling of the ball integral and the sharp pointwise convolution bound -/

lemma ball_rpow_integral_eq {α r : ℝ} (hr : 0 < r) :
    ∫ x : Pos, (Metric.ball (0 : Pos) r).indicator (fun y : Pos => ‖y‖ ^ (-α)) x ∂volume =
      r ^ (3 - α) * ballRpowIntegral α := by
  let F : Pos → ℝ := fun y =>
    (Metric.ball (0 : Pos) 1).indicator (fun y : Pos => ‖y‖ ^ (-α)) y
  have hcomp := MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg
    (μ := (volume : Measure Pos)) (f := F) (R := r) hr.le
  rw [finrank_euclideanSpace_fin] at hcomp
  have hFcomp : (fun x : Pos => F (r⁻¹ • x)) =
      fun x : Pos => r ^ α *
        (Metric.ball (0 : Pos) r).indicator (fun y : Pos => ‖y‖ ^ (-α)) x := by
    funext x
    change (Metric.ball (0 : Pos) 1).indicator (fun y : Pos => ‖y‖ ^ (-α)) (r⁻¹ • x) =
      r ^ α * (Metric.ball (0 : Pos) r).indicator (fun y : Pos => ‖y‖ ^ (-α)) x
    by_cases hx : x ∈ Metric.ball (0 : Pos) r
    · have hxnorm : ‖x‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hx' : r⁻¹ • x ∈ Metric.ball (0 : Pos) 1 := by
        have hlt : ‖r⁻¹ • x‖ < 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
          have hmul := mul_lt_mul_of_pos_left hxnorm (inv_pos.mpr hr)
          simpa [inv_mul_cancel₀ hr.ne'] using hmul
        simpa [Metric.mem_ball, dist_eq_norm] using hlt
      rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      rw [Real.mul_rpow (inv_nonneg.mpr hr.le) (norm_nonneg x)]
      have hinv : (r⁻¹) ^ (-α) = r ^ α := by
        rw [Real.inv_rpow hr.le, Real.rpow_neg hr.le, inv_inv]
      rw [hinv]
    · have hxle : r ≤ ‖x‖ := by
        have h : ¬ ‖x‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
        exact le_of_not_gt h
      have hx' : r⁻¹ • x ∉ Metric.ball (0 : Pos) 1 := by
        intro h
        have hlt : ‖r⁻¹ • x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using h
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] at hlt
        have hge : (1 : ℝ) ≤ r⁻¹ * ‖x‖ := by
          have hmul := mul_le_mul_of_nonneg_left hxle (inv_nonneg.mpr hr.le)
          simpa [inv_mul_cancel₀ hr.ne'] using hmul
        linarith
      rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
      ring
  have h1 : ∫ x : Pos, F (r⁻¹ • x) ∂volume =
      r ^ α * ∫ x : Pos,
        (Metric.ball (0 : Pos) r).indicator (fun y : Pos => ‖y‖ ^ (-α)) x ∂volume := by
    rw [hFcomp, integral_const_mul]
  have h2 : ∫ x : Pos, F (r⁻¹ • x) ∂volume =
      r ^ (3 : ℕ) * ballRpowIntegral α := by
    have hcomp' : ∫ x : Pos, F (r⁻¹ • x) ∂volume =
        r ^ (3 : ℕ) * ∫ x : Pos, F x ∂volume := by
      simpa [smul_eq_mul] using hcomp
    rw [hcomp']
    rfl
  have hrα0 : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr α).ne'
  calc ∫ x : Pos, (Metric.ball (0 : Pos) r).indicator (fun y : Pos => ‖y‖ ^ (-α)) x ∂volume
      = (r ^ α)⁻¹ * (r ^ α * ∫ x : Pos,
          (Metric.ball (0 : Pos) r).indicator (fun y : Pos => ‖y‖ ^ (-α)) x ∂volume) := by
        field_simp
    _ = (r ^ α)⁻¹ * (r ^ (3 : ℕ) * ballRpowIntegral α) := by rw [← h1, h2]
    _ = r ^ (3 - α) * ballRpowIntegral α := by
        rw [← Real.rpow_natCast r 3, Real.rpow_sub hr (3 : ℝ) α, div_eq_mul_inv]
        ring_nf

lemma ball_rpow_integral_le {α d : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (hd0 : 0 < d) (hd1 : d ≤ 1 / 2) :
    ∫ x : Pos, (Metric.ball (0 : Pos) (d / 2)).indicator
      (fun y : Pos => ‖y‖ ^ (-α)) x ∂volume ≤ ballRpowIntegral α * d ^ (α - 1) := by
  rw [ball_rpow_integral_eq (by linarith : (0 : ℝ) < d / 2)]
  have hB : 0 ≤ ballRpowIntegral α := ballRpowIntegral_nonneg α
  have hbase1 : d / 2 ≤ 1 := by linarith
  have hbase0 : (0 : ℝ) < d / 2 := by linarith
  have hlowexp : α - 1 ≤ 3 - α := by linarith
  have h1 : (d / 2) ^ (3 - α) ≤ (d / 2) ^ (α - 1) :=
    Real.rpow_le_rpow_of_exponent_ge hbase0 hbase1 hlowexp
  have h2 : (d / 2) ^ (α - 1) ≤ d ^ (α - 1) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
  have hpow : (d / 2) ^ (3 - α) ≤ d ^ (α - 1) := h1.trans h2
  calc (d / 2) ^ (3 - α) * ballRpowIntegral α
      ≤ d ^ (α - 1) * ballRpowIntegral α := mul_le_mul_of_nonneg_right hpow hB
    _ = ballRpowIntegral α * d ^ (α - 1) := by ring

lemma rpow_conv_pointwise_le {α : ℝ} (hα : 0 < α) {X X' x : Pos} (hd : X ≠ X') :
    ‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α) ≤
      (2 : ℝ) ^ α * ‖X - X'‖ ^ (-α) *
        (‖x - X‖ ^ (-α) + ‖x - X'‖ ^ (-α)) := by
  let a : ℝ := ‖x - X‖
  let b : ℝ := ‖x - X'‖
  let d : ℝ := ‖X - X'‖
  have hαne : -α ≠ 0 := by linarith
  have hdpos : 0 < d := by
    apply norm_pos_iff.mpr
    exact sub_ne_zero.mpr hd
  have hRHS_nonneg : 0 ≤ (2 : ℝ) ^ α * d ^ (-α) * (a ^ (-α) + b ^ (-α)) := by
    have h1 : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
    have h2 : 0 ≤ d ^ (-α) := Real.rpow_nonneg hdpos.le _
    have h3 : 0 ≤ a ^ (-α) := Real.rpow_nonneg (norm_nonneg _) _
    have h4 : 0 ≤ b ^ (-α) := Real.rpow_nonneg (norm_nonneg _) _
    positivity
  by_cases ha : a = 0
  · have hazero : a ^ (-α) = 0 := by rw [ha, Real.zero_rpow hαne]
    rw [show ‖x - X‖ ^ (-α) = 0 from hazero, zero_mul]
    have h1 : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
    have h2 : 0 ≤ ‖X - X'‖ ^ (-α) := Real.rpow_nonneg hdpos.le _
    have h3 : 0 ≤ ‖x - X'‖ ^ (-α) := Real.rpow_nonneg (norm_nonneg _) _
    exact mul_nonneg (mul_nonneg h1 h2) (by simpa using h3)
  by_cases hb : b = 0
  · have hbzero : b ^ (-α) = 0 := by rw [hb, Real.zero_rpow hαne]
    rw [show ‖x - X'‖ ^ (-α) = 0 from hbzero, mul_zero]
    have h1 : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
    have h2 : 0 ≤ ‖X - X'‖ ^ (-α) := Real.rpow_nonneg hdpos.le _
    have h3 : 0 ≤ ‖x - X‖ ^ (-α) := Real.rpow_nonneg (norm_nonneg _) _
    exact mul_nonneg (mul_nonneg h1 h2) (by simpa using h3)
  have hapos : 0 < a := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha)
  have hbpos : 0 < b := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hb)
  have htri : d ≤ a + b := by
    have hsub : X - X' = (X - x) + (x - X') := by abel
    calc d = ‖(X - x) + (x - X')‖ := by rw [← hsub]
      _ ≤ ‖X - x‖ + ‖x - X'‖ := norm_add_le _ _
      _ = a + b := by rw [norm_sub_rev]
  have hmax : d / 2 ≤ max a b := by
    have h1 : a ≤ max a b := le_max_left a b
    have h2 : b ≤ max a b := le_max_right a b
    linarith
  have hmaxle : (max a b) ^ α ≤ a ^ α + b ^ α := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]
      exact le_add_of_nonneg_left (Real.rpow_nonneg hapos.le α)
    · rw [max_eq_left hba]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hbpos.le α)
  have hstep : (d / 2) ^ α ≤ a ^ α + b ^ α :=
    (Real.rpow_le_rpow (by positivity) hmax hα.le).trans hmaxle
  have hdα_le : d ^ α ≤ (2 : ℝ) ^ α * (a ^ α + b ^ α) := by
    have hrewrite : d ^ α = (2 : ℝ) ^ α * (d / 2) ^ α := by
      rw [Real.div_rpow hdpos.le (by norm_num : (0 : ℝ) ≤ 2)]
      have h2α : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) α).ne'
      field_simp [h2α]
    rw [hrewrite]
    exact mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg (by norm_num) _)
  have hd_invα : d ^ (-α) * d ^ α = 1 := by
    rw [← Real.rpow_add hdpos, neg_add_cancel, Real.rpow_zero]
  have hmain : (1 : ℝ) ≤ (2 : ℝ) ^ α * d ^ (-α) * (a ^ α + b ^ α) := by
    have hmult := mul_le_mul_of_nonneg_left hdα_le (Real.rpow_nonneg hdpos.le (-α))
    have hleft : d ^ (-α) * d ^ α = 1 := hd_invα
    rw [hleft] at hmult
    calc (1 : ℝ) = 1 := rfl
      _ ≤ d ^ (-α) * ((2 : ℝ) ^ α * (a ^ α + b ^ α)) := hmult
      _ = (2 : ℝ) ^ α * d ^ (-α) * (a ^ α + b ^ α) := by ring
  have ha_inv : a ^ (-α) * a ^ α = 1 := by
    rw [← Real.rpow_add hapos, neg_add_cancel, Real.rpow_zero]
  have hb_inv : b ^ (-α) * b ^ α = 1 := by
    rw [← Real.rpow_add hbpos, neg_add_cancel, Real.rpow_zero]
  have hab_nonneg : 0 ≤ a ^ (-α) * b ^ (-α) :=
    mul_nonneg (Real.rpow_nonneg hapos.le _) (Real.rpow_nonneg hbpos.le _)
  have hmul := mul_le_mul_of_nonneg_left hmain hab_nonneg
  have hprod : a ^ (-α) * b ^ (-α) * (a ^ α + b ^ α) = a ^ (-α) + b ^ (-α) := by
    rw [mul_add]
    have e1 : a ^ (-α) * b ^ (-α) * a ^ α = b ^ (-α) := by
      calc a ^ (-α) * b ^ (-α) * a ^ α = b ^ (-α) * (a ^ (-α) * a ^ α) := by ring
        _ = b ^ (-α) * 1 := by rw [ha_inv]
        _ = b ^ (-α) := mul_one _
    have e2 : a ^ (-α) * b ^ (-α) * b ^ α = a ^ (-α) := by
      calc a ^ (-α) * b ^ (-α) * b ^ α = a ^ (-α) * (b ^ (-α) * b ^ α) := by ring
        _ = a ^ (-α) * 1 := by rw [hb_inv]
        _ = a ^ (-α) := mul_one _
    rw [e1, e2, add_comm]
  calc a ^ (-α) * b ^ (-α)
      = a ^ (-α) * b ^ (-α) * 1 := (mul_one _).symm
    _ ≤ a ^ (-α) * b ^ (-α) * ((2 : ℝ) ^ α * d ^ (-α) * (a ^ α + b ^ α)) := hmul
    _ = (2 : ℝ) ^ α * d ^ (-α) * (a ^ (-α) * b ^ (-α) * (a ^ α + b ^ α)) := by ring
    _ = (2 : ℝ) ^ α * d ^ (-α) * (a ^ (-α) + b ^ (-α)) := by rw [hprod]


/-! ## Helper identities and measures of balls -/

lemma div_two_rpow_neg {α d : ℝ} (hα : 0 < α) (hd : 0 < d) :
    (d / 2) ^ (-α) = (2 : ℝ) ^ α * d ^ (-α) := by
  have hd2 : d / 2 = d * (2 : ℝ)⁻¹ := by ring
  rw [hd2, Real.mul_rpow hd.le (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
  have h2 : ((2 : ℝ)⁻¹) ^ (-α) = (2 : ℝ) ^ α := by
    rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      neg_neg]
  rw [h2]
  ring

lemma two_rpow_mul_self (α : ℝ) :
    (2 : ℝ) ^ α * (2 : ℝ) ^ α = (4 : ℝ) ^ α := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]

lemma neg_two_rpow_self {α d : ℝ} (hd : 0 < d) :
    d ^ (-α) * d ^ (-α) = d ^ (-(2 * α)) := by
  rw [← Real.rpow_add hd]
  congr 1
  ring

lemma integrable_ball_indicator_one (X : Pos) (r : ℝ) :
    Integrable (fun x : Pos =>
      (Metric.ball X r).indicator (fun _ : Pos => (1 : ℝ)) x) volume := by
  refine (integrable_indicator_iff measurableSet_ball).2 ?_
  exact MeasureTheory.integrableOn_const (μ := (volume : Measure Pos))
    (s := Metric.ball X r) (C := (1 : ℝ))
    (MeasureTheory.measure_ball_lt_top.ne) (by simp)

lemma volume_real_ball_eq (X : Pos) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure Pos).real (Metric.ball X r) =
      r ^ (3 : ℕ) * (volume : Measure Pos).real (Metric.ball (0 : Pos) 1) := by
  have h := MeasureTheory.Measure.addHaar_ball (μ := (volume : Measure Pos)) X (r := r) hr
  rw [finrank_euclideanSpace_fin] at h
  rw [MeasureTheory.measureReal_def, h, MeasureTheory.measureReal_def,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr 3)]

lemma annulus_rpow_integral_translated {α d : ℝ} (X : Pos) :
    ∫ x : Pos, (Set.Icc (2 * d) 1).indicator
      (fun r : ℝ => r ^ (-(2 * α))) ‖x - X‖ ∂volume =
    ∫ x : Pos, (Set.Icc (2 * d) 1).indicator
      (fun r : ℝ => r ^ (-(2 * α))) ‖x‖ ∂volume := by
  let F : Pos → ℝ := fun y =>
    (Set.Icc (2 * d) 1).indicator (fun r : ℝ => r ^ (-(2 * α))) ‖y‖
  have hfun : (fun x : Pos => (Set.Icc (2 * d) 1).indicator
        (fun r : ℝ => r ^ (-(2 * α))) ‖x - X‖) = fun x : Pos => F (x - X) := rfl
  rw [hfun]
  exact MeasureTheory.integral_sub_right_eq_self F X


lemma integrableOn_rpow_norm_ball {α r : ℝ} (hα : α < 3) :
    IntegrableOn (fun y : Pos => ‖y‖ ^ (-α)) (Metric.ball (0 : Pos) r) volume := by
  refine MeasureTheory.integrableOn_ball_of_norm_le_rpow
    (μ := (volume : Measure Pos)) (f := fun y : Pos => ‖y‖ ^ (-α)) (C := 1)
    (α := α) (r := r) ?_ ?_ ?_ ?_
  · rw [finrank_euclideanSpace_fin]; norm_num
  · simpa [finrank_euclideanSpace_fin] using hα
  · exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)]
      simp
  · exact (measurable_norm.pow_const (-α)).aestronglyMeasurable

lemma indicator_ball_sub_eq_radius (Y : Pos) (r : ℝ) (f : Pos → ℝ) :
    (Metric.ball Y r).indicator (fun x : Pos => f (x - Y)) =
      fun x : Pos => (Metric.ball (0 : Pos) r).indicator f (x - Y) := by
  funext x
  have hiff : x ∈ Metric.ball Y r ↔ x - Y ∈ Metric.ball (0 : Pos) r := by
    simp [Metric.mem_ball, dist_eq_norm]
  by_cases hx : x ∈ Metric.ball Y r
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.mp hx)]
  · have hx' : x - Y ∉ Metric.ball (0 : Pos) r := fun h => hx (hiff.mpr h)
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']

lemma integral_indicator_ball_sub_radius {α : ℝ} (Y : Pos) (r : ℝ) :
    ∫ x : Pos, (Metric.ball Y r).indicator (fun x : Pos => ‖x - Y‖ ^ (-α)) x ∂volume =
      ∫ y : Pos, (Metric.ball (0 : Pos) r).indicator (fun y : Pos => ‖y‖ ^ (-α)) y ∂volume := by
  have h := indicator_ball_sub_eq_radius Y r (fun y : Pos => ‖y‖ ^ (-α))
  rw [h]
  exact MeasureTheory.integral_sub_right_eq_self
    (fun y : Pos => (Metric.ball (0 : Pos) r).indicator (fun y : Pos => ‖y‖ ^ (-α)) y) Y

lemma integrableOn_rpow_sub_ball_radius {α r : ℝ} (hα : α < 3) (Y : Pos) :
    IntegrableOn (fun x : Pos => ‖x - Y‖ ^ (-α)) (Metric.ball Y r) volume := by
  have h0 := integrableOn_rpow_norm_ball (α := α) (r := r) hα
  have hmp : MeasurePreserving (fun x : Pos => x - Y) volume volume :=
    measurePreserving_sub_right volume Y
  have hemb : MeasurableEmbedding (fun x : Pos => x - Y) :=
    (MeasurableEquiv.subRight Y).measurableEmbedding
  have hpre : (fun x : Pos => x - Y) ⁻¹' Metric.ball (0 : Pos) r = Metric.ball Y r := by
    ext x
    simp [Metric.mem_ball, dist_eq_norm]
  have hcomp : (fun y : Pos => ‖y‖ ^ (-α)) ∘ (fun x : Pos => x - Y)
      = fun x : Pos => ‖x - Y‖ ^ (-α) := rfl
  have h1 := (hmp.integrableOn_comp_preimage hemb (f := fun y : Pos => ‖y‖ ^ (-α))
      (s := Metric.ball (0 : Pos) r)).2 h0
  rwa [hcomp, hpre] at h1


lemma weighted_riesz_conv_far {α J : ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2)
    {w : Pos → ℝ} (hw0 : ∀ x, 0 ≤ w x) (hw_meas : AEStronglyMeasurable w volume)
    {X X' : Pos} (hd : X ≠ X') (hdhalf : (1 / 2 : ℝ) ≤ ‖X - X'‖)
    (hJ : ∀ Y : Pos,
      Integrable (fun x : Pos => ‖x - Y‖ ^ (-α) * w x) volume ∧
      ∫ x : Pos, ‖x - Y‖ ^ (-α) * w x ≤ J) :
    ∫ x : Pos, (‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α)) * w x ≤
      (2 : ℝ) ^ (α + 3) * J * (1 + ‖X - X'‖⁻¹) := by
  have hαpos : 0 < α := by linarith
  let d : ℝ := ‖X - X'‖
  have hdpos : 0 < d := by
    apply norm_pos_iff.mpr
    exact sub_ne_zero.mpr hd
  let a : Pos → ℝ := fun x => ‖x - X‖ ^ (-α)
  let b : Pos → ℝ := fun x => ‖x - X'‖ ^ (-α)
  let g : Pos → ℝ := fun x => (‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α)) * w x
  let M : Pos → ℝ := fun x => (2 : ℝ) ^ α * d ^ (-α) * (a x * w x + b x * w x)
  have hcoef : 0 ≤ (2 : ℝ) ^ α * d ^ (-α) :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hdpos.le _)
  have hintA : Integrable (fun x : Pos => a x * w x) volume := (hJ X).1
  have hintB : Integrable (fun x : Pos => b x * w x) volume := (hJ X').1
  have hintM : Integrable M volume := by
    have h := (hintA.add hintB).const_mul ((2 : ℝ) ^ α * d ^ (-α))
    simpa [M, Pi.add_apply, mul_add] using h
  have hg_meas : AEStronglyMeasurable g volume := by
    have hm1 : AEStronglyMeasurable (fun x : Pos => ‖x - X‖ ^ (-α)) volume :=
      ((measurable_norm.comp (measurable_id.sub measurable_const)).pow_const (-α)).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun x : Pos => ‖x - X'‖ ^ (-α)) volume :=
      ((measurable_norm.comp (measurable_id.sub measurable_const)).pow_const (-α)).aestronglyMeasurable
    exact (hm1.mul hm2).mul hw_meas
  have hpt : ∀ x : Pos, ‖g x‖ ≤ M x := by
    intro x
    have hnn : 0 ≤ (‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α)) * w x :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)) (hw0 x)
    rw [Real.norm_of_nonneg hnn]
    have hpw := rpow_conv_pointwise_le hαpos hd (x := x)
    have hmult := mul_le_mul_of_nonneg_right hpw (hw0 x)
    calc (‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α)) * w x
        ≤ ((2 : ℝ) ^ α * ‖X - X'‖ ^ (-α) *
            (‖x - X‖ ^ (-α) + ‖x - X'‖ ^ (-α))) * w x := hmult
      _ = M x := by
          simp only [M, a, b, d]
          ring
  have hg_int : Integrable g volume :=
    hintM.mono' hg_meas (Filter.Eventually.of_forall hpt)
  have hle_int : ∫ x : Pos, g x ≤ ∫ x : Pos, M x :=
    integral_mono hg_int hintM (fun x => (Real.le_norm_self (g x)).trans (hpt x))
  have hMval : ∫ x : Pos, M x =
      (2 : ℝ) ^ α * d ^ (-α) *
        ((∫ x : Pos, a x * w x ∂volume) + ∫ x : Pos, b x * w x ∂volume) := by
    have hfun : M = fun x => (2 : ℝ) ^ α * d ^ (-α) * (a x * w x + b x * w x) := rfl
    rw [hfun, integral_const_mul, integral_add hintA hintB]
  have hMbound : ∫ x : Pos, M x ≤ (2 : ℝ) ^ α * d ^ (-α) * (J + J) := by
    rw [hMval]
    exact mul_le_mul_of_nonneg_left (add_le_add (hJ X).2 (hJ X').2) hcoef
  have hdα_le : d ^ (-α) ≤ (2 : ℝ) ^ α := by
    have h := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2⁻¹)
      (by simpa [d] using hdhalf) (by linarith : -α ≤ 0)
    have h2inv : (2⁻¹ : ℝ) ^ (-α) = (2 : ℝ) ^ α := by
      rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv]
    rwa [h2inv] at h
  have hcoeff_le : (2 : ℝ) ^ α * d ^ (-α) ≤ (2 : ℝ) ^ (2 * α) := by
    calc (2 : ℝ) ^ α * d ^ (-α)
        ≤ (2 : ℝ) ^ α * (2 : ℝ) ^ α :=
          mul_le_mul_of_nonneg_left hdα_le (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (2 * α) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1
          ring
  have hJ0 : 0 ≤ J := by
    have := (hJ X).2
    have hnonneg : 0 ≤ ∫ x : Pos, ‖x - X‖ ^ (-α) * w x ∂volume :=
      integral_nonneg fun x => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hw0 x)
    linarith
  have hfar_exp : (2 : ℝ) ^ (2 * α) * (2 * J) ≤ (2 : ℝ) ^ (α + 3) * J := by
    have h1 : (2 : ℝ) ^ (2 * α) * 2 = (2 : ℝ) ^ (2 * α + 1) := by
      have hadd := Real.rpow_add (by norm_num : (0 : ℝ) < 2) (2 * α) 1
      rw [Real.rpow_one] at hadd
      exact hadd.symm
    have hle_exp : (2 : ℝ) ^ (2 * α + 1) ≤ (2 : ℝ) ^ (α + 3) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
    have hJ' := mul_le_mul_of_nonneg_right hle_exp hJ0
    calc (2 : ℝ) ^ (2 * α) * (2 * J)
        = ((2 : ℝ) ^ (2 * α) * 2) * J := by ring
      _ = (2 : ℝ) ^ (2 * α + 1) * J := by rw [h1]
      _ ≤ (2 : ℝ) ^ (α + 3) * J := hJ'
  have h2 : ∫ x : Pos, M x ≤ (2 : ℝ) ^ (α + 3) * J := by
    have h2J : 0 ≤ 2 * J := by linarith
    calc ∫ x : Pos, M x
        ≤ (2 : ℝ) ^ α * d ^ (-α) * (J + J) := hMbound
      _ = ((2 : ℝ) ^ α * d ^ (-α)) * (2 * J) := by ring
      _ ≤ (2 : ℝ) ^ (2 * α) * (2 * J) :=
          mul_le_mul_of_nonneg_right hcoeff_le h2J
      _ ≤ (2 : ℝ) ^ (α + 3) * J := hfar_exp
  have hone : (1 : ℝ) ≤ 1 + ‖X - X'‖⁻¹ := by
    have := inv_nonneg.mpr (norm_nonneg (X - X')); linarith
  have hC0 : 0 ≤ (2 : ℝ) ^ (α + 3) * J :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) hJ0
  calc ∫ x : Pos, (‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α)) * w x
      ≤ (2 : ℝ) ^ (α + 3) * J := hle_int.trans h2
    _ ≤ (2 : ℝ) ^ (α + 3) * J * (1 + ‖X - X'‖⁻¹) := by
        have h := mul_le_mul_of_nonneg_left hone hC0
        simpa using h


lemma ball_weighted_bound {α Cw d : ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hCw : 0 ≤ Cw)
    {w : Pos → ℝ} (hw0 : ∀ x, 0 ≤ w x) (hwCw : ∀ x, w x ≤ Cw)
    {Y : Pos} (hdpos : 0 < d) (hdle : d ≤ 1 / 2)
    (hY : Integrable (fun x : Pos => ‖x - Y‖ ^ (-α) * w x) volume) :
    ∫ x : Pos, (Metric.ball Y (d / 2)).indicator
      (fun x : Pos => (2 : ℝ) ^ α * d ^ (-α) * (‖x - Y‖ ^ (-α) * w x)) x ∂volume ≤
      (2 : ℝ) ^ α * Cw * ballRpowIntegral α * d⁻¹ := by
  have hα3 : α < 3 := by linarith
  let core : Pos → ℝ := fun x =>
    (2 : ℝ) ^ α * d ^ (-α) * (‖x - Y‖ ^ (-α) * w x)
  let Hloc : Pos → ℝ := (Metric.ball Y (d / 2)).indicator core
  have hcore_int : Integrable core volume := by
    have h := hY.const_mul ((2 : ℝ) ^ α * d ^ (-α))
    simpa [core, mul_assoc] using h
  have hHloc_int : Integrable Hloc volume := hcore_int.indicator measurableSet_ball
  let G : Pos → ℝ := fun x => ((2 : ℝ) ^ α * d ^ (-α) * Cw) *
    ((Metric.ball Y (d / 2)).indicator (fun y : Pos => ‖y - Y‖ ^ (-α)) x)
  have hbase_int : Integrable (fun x : Pos =>
      (Metric.ball Y (d / 2)).indicator (fun y : Pos => ‖y - Y‖ ^ (-α)) x) volume :=
    (integrable_indicator_iff measurableSet_ball).2
      (integrableOn_rpow_sub_ball_radius hα3 Y)
  have hG_int : Integrable G volume := hbase_int.const_mul _
  have hle : ∀ x : Pos, Hloc x ≤ G x := by
    intro x
    by_cases hx : x ∈ Metric.ball Y (d / 2)
    · have hHx : Hloc x = core x := Set.indicator_of_mem hx core
      have hind : (Metric.ball Y (d / 2)).indicator (fun y : Pos => ‖y - Y‖ ^ (-α)) x =
          ‖x - Y‖ ^ (-α) := Set.indicator_of_mem hx _
      have hwle : w x ≤ Cw := hwCw x
      have hcoef0 : 0 ≤ (2 : ℝ) ^ α * d ^ (-α) :=
        mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hdpos.le _)
      have h1 : (2 : ℝ) ^ α * d ^ (-α) * (‖x - Y‖ ^ (-α) * w x) ≤
          (2 : ℝ) ^ α * d ^ (-α) * (‖x - Y‖ ^ (-α) * Cw) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hwle (Real.rpow_nonneg (norm_nonneg _) _)) hcoef0
      rw [hHx]
      simp only [G, hind]
      calc core x = (2 : ℝ) ^ α * d ^ (-α) * (‖x - Y‖ ^ (-α) * w x) := rfl
        _ ≤ (2 : ℝ) ^ α * d ^ (-α) * (‖x - Y‖ ^ (-α) * Cw) := h1
        _ = (2 : ℝ) ^ α * d ^ (-α) * Cw * ‖x - Y‖ ^ (-α) := by ring
    · have hHx : Hloc x = 0 := Set.indicator_of_notMem hx core
      have hind : (Metric.ball Y (d / 2)).indicator (fun y : Pos => ‖y - Y‖ ^ (-α)) x = 0 :=
        Set.indicator_of_notMem hx _
      rw [hHx]
      simp [G, hind]
  have hle_int : ∫ x : Pos, Hloc x ∂volume ≤ ∫ x : Pos, G x ∂volume :=
    integral_mono hHloc_int hG_int hle
  have hG_val' : ∫ x : Pos, G x ∂volume =
      ((2 : ℝ) ^ α * d ^ (-α) * Cw) *
        ∫ x : Pos, (Metric.ball Y (d / 2)).indicator
          (fun y : Pos => ‖y - Y‖ ^ (-α)) x ∂volume := by
    have hG_eq : G = fun x => ((2 : ℝ) ^ α * d ^ (-α) * Cw) *
        (Metric.ball Y (d / 2)).indicator (fun y : Pos => ‖y - Y‖ ^ (-α)) x := rfl
    rw [hG_eq, integral_const_mul]
  have hbase_bound : ∫ x : Pos, (Metric.ball Y (d / 2)).indicator
      (fun y : Pos => ‖y - Y‖ ^ (-α)) x ∂volume ≤ ballRpowIntegral α * d ^ (α - 1) := by
    rw [integral_indicator_ball_sub_radius Y (d / 2) (α := α)]
    exact ball_rpow_integral_le hα1 hα2 hdpos hdle
  have hcoef_nonneg : 0 ≤ (2 : ℝ) ^ α * d ^ (-α) * Cw := by
    have h1 : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
    have h2 : 0 ≤ d ^ (-α) := Real.rpow_nonneg hdpos.le _
    exact mul_nonneg (mul_nonneg h1 h2) hCw
  have hG_bound : ∫ x : Pos, G x ∂volume ≤
      ((2 : ℝ) ^ α * d ^ (-α) * Cw) * (ballRpowIntegral α * d ^ (α - 1)) := by
    rw [hG_val']
    exact mul_le_mul_of_nonneg_left hbase_bound hcoef_nonneg
  have hsimp : ((2 : ℝ) ^ α * d ^ (-α) * Cw) * (ballRpowIntegral α * d ^ (α - 1)) =
      (2 : ℝ) ^ α * Cw * ballRpowIntegral α * d⁻¹ := by
    have hd_pow : d ^ (-α) * d ^ (α - 1) = d⁻¹ := by
      rw [← Real.rpow_add hdpos, show -α + (α - 1) = (-1 : ℝ) by ring,
        Real.rpow_neg_one]
    calc ((2 : ℝ) ^ α * d ^ (-α) * Cw) * (ballRpowIntegral α * d ^ (α - 1))
        = ((2 : ℝ) ^ α * Cw * ballRpowIntegral α) * (d ^ (-α) * d ^ (α - 1)) := by ring
      _ = ((2 : ℝ) ^ α * Cw * ballRpowIntegral α) * d⁻¹ := by rw [hd_pow]
      _ = (2 : ℝ) ^ α * Cw * ballRpowIntegral α * d⁻¹ := by ring
  calc ∫ x : Pos, Hloc x ∂volume
      ≤ ∫ x : Pos, G x ∂volume := hle_int
    _ ≤ ((2 : ℝ) ^ α * d ^ (-α) * Cw) * (ballRpowIntegral α * d ^ (α - 1)) := hG_bound
    _ = (2 : ℝ) ^ α * Cw * ballRpowIntegral α * d⁻¹ := hsimp


noncomputable def weight4Integral : ℝ :=
  ∫ x : Pos, (1 + ‖x‖) ^ (-(4 : ℝ)) ∂volume

noncomputable def ballVolume : ℝ :=
  (volume : Measure Pos).real (Metric.ball (0 : Pos) 1)

noncomputable def facC (α : ℝ) : ℝ :=
  if α = 3 / 2 then (1 : ℝ) else |3 - 2 * α|⁻¹

noncomputable def nearConst (α Cw : ℝ) : ℝ :=
  2 * (2 : ℝ) ^ α * Cw * ballRpowIntegral α
    + (2 : ℝ) ^ α * Cw * weight4Integral
    + (2 : ℝ) ^ α * Cw * (3 * ballVolume * facC α)
    + (4 : ℝ) ^ α * 8 * ballVolume * Cw

lemma weight4Integral_nonneg : 0 ≤ weight4Integral := by
  unfold weight4Integral
  exact integral_nonneg fun x => Real.rpow_nonneg (by positivity) _

lemma ballVolume_nonneg : 0 ≤ ballVolume := by
  unfold ballVolume
  exact measureReal_nonneg

lemma facC_nonneg (α : ℝ) : 0 ≤ facC α := by
  unfold facC
  split_ifs with h
  · norm_num
  · exact inv_nonneg.mpr (abs_nonneg _)

lemma nearConst_nonneg {α Cw : ℝ} (hCw : 0 ≤ Cw) : 0 ≤ nearConst α Cw := by
  have hB0 : 0 ≤ ballRpowIntegral α := ballRpowIntegral_nonneg α
  have hM0 : 0 ≤ weight4Integral := weight4Integral_nonneg
  have hV0 : 0 ≤ ballVolume := ballVolume_nonneg
  have hF0 : 0 ≤ facC α := facC_nonneg α
  have h2α0 : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
  have h4α0 : 0 ≤ (4 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
  unfold nearConst
  have t1 : 0 ≤ 2 * (2 : ℝ) ^ α * Cw * ballRpowIntegral α := by positivity
  have t2 : 0 ≤ (2 : ℝ) ^ α * Cw * weight4Integral := by positivity
  have t3 : 0 ≤ (2 : ℝ) ^ α * Cw * (3 * ballVolume * facC α) := by
    have : 0 ≤ 3 * ballVolume * facC α := by positivity
    positivity
  have t4 : 0 ≤ (4 : ℝ) ^ α * 8 * ballVolume * Cw := by positivity
  linarith

lemma weighted_riesz_conv_near {α Cw : ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hCw : 0 ≤ Cw)
    {w : Pos → ℝ} (hw0 : ∀ x, 0 ≤ w x) (hw_meas : AEStronglyMeasurable w volume)
    (hw : ∀ x, w x ≤ Cw * (1 + ‖x‖) ^ (-(4 : ℝ)))
    {X X' : Pos} (hd : X ≠ X') (hdle : ‖X - X'‖ ≤ 1 / 2)
    (hJ : ∀ Y : Pos, Integrable (fun x : Pos => ‖x - Y‖ ^ (-α) * w x) volume) :
    ∫ x : Pos, (‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α)) * w x ≤
      nearConst α Cw * ‖X - X'‖⁻¹ := by
  classical
  have hαpos : 0 < α := by linarith
  let d : ℝ := ‖X - X'‖
  have hdpos : 0 < d := by
    apply norm_pos_iff.mpr
    exact sub_ne_zero.mpr hd
  have hdle1 : d ≤ 1 := by linarith
  have hw_int : Integrable w volume := integrable_of_weight_le hCw hw0 hw_meas hw
  have hwCw : ∀ x : Pos, w x ≤ Cw := by
    intro x
    have h4le : (1 + ‖x‖) ^ (-(4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by norm_num)
    calc w x ≤ Cw * (1 + ‖x‖) ^ (-(4 : ℝ)) := hw x
      _ ≤ Cw * 1 := mul_le_mul_of_nonneg_left h4le hCw
      _ = Cw := mul_one Cw
  let A1 : Set Pos := Metric.ball X (d / 2)
  let A2 : Set Pos := Metric.ball X' (d / 2)
  let S1 : Set Pos := {x : Pos | 1 ≤ ‖x - X‖}
  let S2 : Set Pos := {x : Pos | 2 * d ≤ ‖x - X‖ ∧ ‖x - X‖ ≤ 1}
  let B2 : Set Pos := Metric.ball X (2 * d)
  have hnorm_meas : Measurable (fun x : Pos => ‖x - X‖) :=
    measurable_norm.comp (measurable_id.sub measurable_const)
  have hnorm'_meas : Measurable (fun x : Pos => ‖x - X'‖) :=
    measurable_norm.comp (measurable_id.sub measurable_const)
  have hS1m : MeasurableSet S1 := measurableSet_le measurable_const hnorm_meas
  have hS2m : MeasurableSet S2 :=
    (measurableSet_le measurable_const hnorm_meas).inter
      (measurableSet_le hnorm_meas measurable_const)
  let core1 : Pos → ℝ := fun x =>
    (2 : ℝ) ^ α * d ^ (-α) * (‖x - X‖ ^ (-α) * w x)
  let core2 : Pos → ℝ := fun x =>
    (2 : ℝ) ^ α * d ^ (-α) * (‖x - X'‖ ^ (-α) * w x)
  let coreS1 : Pos → ℝ := fun x =>
    (2 : ℝ) ^ α * (‖x - X‖ ^ (-(2 * α)) * w x)
  let coreS2 : Pos → ℝ := fun x =>
    (2 : ℝ) ^ α * Cw * ‖x - X‖ ^ (-(2 * α))
  let coreB2 : Pos → ℝ := fun _ =>
    (4 : ℝ) ^ α * d ^ (-(2 * α)) * Cw
  let H1 : Pos → ℝ := A1.indicator core1
  let H2 : Pos → ℝ := A2.indicator core2
  let HS1 : Pos → ℝ := S1.indicator coreS1
  let HS2 : Pos → ℝ := S2.indicator coreS2
  let HB2 : Pos → ℝ := B2.indicator coreB2
  let H : Pos → ℝ := H1 + H2 + HS1 + HS2 + HB2
  have hH_expand : ∀ x : Pos, H x = H1 x + H2 x + HS1 x + HS2 x + HB2 x := by
    intro x
    simp only [H, Pi.add_apply]
  have hH1_int : Integrable H1 volume := by
    have hcore : Integrable (fun x : Pos =>
        ((2 : ℝ) ^ α * d ^ (-α)) * (‖x - X‖ ^ (-α) * w x)) volume :=
      (hJ X).const_mul ((2 : ℝ) ^ α * d ^ (-α))
    have h : Integrable (fun x : Pos => (Metric.ball X (d / 2)).indicator
        (fun y : Pos => ((2 : ℝ) ^ α * d ^ (-α)) * (‖y - X‖ ^ (-α) * w y)) x) volume :=
      hcore.indicator (s := Metric.ball X (d / 2)) measurableSet_ball
    simpa [H1, core1, A1] using h
  have hH2_int : Integrable H2 volume := by
    have hcore : Integrable (fun x : Pos =>
        ((2 : ℝ) ^ α * d ^ (-α)) * (‖x - X'‖ ^ (-α) * w x)) volume :=
      (hJ X').const_mul ((2 : ℝ) ^ α * d ^ (-α))
    have h : Integrable (fun x : Pos => (Metric.ball X' (d / 2)).indicator
        (fun y : Pos => ((2 : ℝ) ^ α * d ^ (-α)) * (‖y - X'‖ ^ (-α) * w y)) x) volume :=
      hcore.indicator (s := Metric.ball X' (d / 2)) measurableSet_ball
    simpa [H2, core2, A2] using h
  -- HS1 integrability and bound
  have hHS1_meas : AEStronglyMeasurable HS1 volume := by
    have hc : AEStronglyMeasurable coreS1 volume := by
      have hm : AEStronglyMeasurable (fun x : Pos => ‖x - X‖ ^ (-(2 * α))) volume :=
        (hnorm_meas.pow_const (-(2 * α))).aestronglyMeasurable
      exact (hm.mul hw_meas).const_mul _
    exact hc.indicator hS1m
  have hHS1_le_fun : ∀ x : Pos, HS1 x ≤ (2 : ℝ) ^ α * w x := by
    intro x
    by_cases hx : x ∈ S1
    · have hSval : HS1 x = coreS1 x := Set.indicator_of_mem hx coreS1
      rw [hSval]
      have hxle : (1 : ℝ) ≤ ‖x - X‖ := hx
      have hpow : ‖x - X‖ ^ (-(2 * α)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hxle (by linarith)
      have hstep : ‖x - X‖ ^ (-(2 * α)) * w x ≤ w x := by
        simpa using mul_le_mul_of_nonneg_right hpow (hw0 x)
      have h2α0 : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
      calc coreS1 x = (2 : ℝ) ^ α * (‖x - X‖ ^ (-(2 * α)) * w x) := rfl
        _ ≤ (2 : ℝ) ^ α * w x := mul_le_mul_of_nonneg_left hstep h2α0
    · have hSval : HS1 x = 0 := Set.indicator_of_notMem hx coreS1
      rw [hSval]
      exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hw0 x)
  have hHS1_int : Integrable HS1 volume := by
    refine Integrable.mono' (hw_int.const_mul ((2 : ℝ) ^ α)) hHS1_meas
      (Filter.Eventually.of_forall fun x => ?_)
    have hnn : 0 ≤ HS1 x := by
      by_cases hx : x ∈ S1
      · have hSval : HS1 x = coreS1 x := Set.indicator_of_mem hx coreS1
        rw [hSval]
        exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
          (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hw0 x))
      · have hSval : HS1 x = 0 := Set.indicator_of_notMem hx coreS1
        rw [hSval]
    rw [Real.norm_of_nonneg hnn]
    exact hHS1_le_fun x
  -- HS2 integrability
  let K2 : ℝ := (2 : ℝ) ^ α * Cw * (2 * d) ^ (-(2 * α))
  have hK2_nonneg : 0 ≤ K2 := by
    have h1 : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
    have h2 : 0 ≤ (2 * d) ^ (-(2 * α)) := Real.rpow_nonneg (by positivity) _
    positivity
  have hHS2_meas : AEStronglyMeasurable HS2 volume := by
    have hc : AEStronglyMeasurable coreS2 volume := by
      have hm : AEStronglyMeasurable (fun x : Pos => ‖x - X‖ ^ (-(2 * α))) volume :=
        (hnorm_meas.pow_const (-(2 * α))).aestronglyMeasurable
      exact hm.const_mul _
    exact hc.indicator hS2m
  have hHS2_int : Integrable HS2 volume := by
    have hmaj : Integrable (fun x : Pos =>
        K2 * (Metric.ball X 2).indicator (fun _ : Pos => (1 : ℝ)) x) volume :=
      (integrable_ball_indicator_one X 2).const_mul K2
    refine Integrable.mono' hmaj hHS2_meas (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ S2
    · have hxge : 2 * d ≤ ‖x - X‖ := hx.1
      have hxle : ‖x - X‖ ≤ 1 := hx.2
      have hxball : x ∈ Metric.ball X 2 := by
        rw [Metric.mem_ball, dist_eq_norm]
        linarith [norm_nonneg (x - X)]
      have hcore_nonneg : 0 ≤ coreS2 x := by
        have h1 : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
        have h2 : 0 ≤ ‖x - X‖ ^ (-(2 * α)) := Real.rpow_nonneg (norm_nonneg _) _
        exact mul_nonneg (mul_nonneg h1 hCw) h2
      have hSval : HS2 x = coreS2 x := Set.indicator_of_mem hx coreS2
      rw [hSval, Real.norm_of_nonneg hcore_nonneg]
      have hpow : ‖x - X‖ ^ (-(2 * α)) ≤ (2 * d) ^ (-(2 * α)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hxge (by linarith)
      have hstep : (2 : ℝ) ^ α * Cw * ‖x - X‖ ^ (-(2 * α)) ≤ K2 := by
        have h1 : (2 : ℝ) ^ α * Cw * ‖x - X‖ ^ (-(2 * α)) ≤
            (2 : ℝ) ^ α * Cw * (2 * d) ^ (-(2 * α)) :=
          mul_le_mul_of_nonneg_left hpow
            (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hCw)
        simpa [K2, mul_assoc] using h1
      have hind : (Metric.ball X 2).indicator (fun _ : Pos => (1 : ℝ)) x = 1 :=
        Set.indicator_of_mem hxball _
      rw [hind, mul_one]
      exact hstep
    · have hSval : HS2 x = 0 := Set.indicator_of_notMem hx coreS2
      rw [hSval, norm_zero]
      have hind : (0 : ℝ) ≤ (Metric.ball X 2).indicator (fun _ : Pos => (1 : ℝ)) x :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) x
      exact mul_nonneg hK2_nonneg hind
  -- HB2 integrability
  let KB : ℝ := (4 : ℝ) ^ α * d ^ (-(2 * α)) * Cw
  have hKB_nonneg : 0 ≤ KB := by
    have h1 : 0 ≤ (4 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
    have h2 : 0 ≤ d ^ (-(2 * α)) := Real.rpow_nonneg hdpos.le _
    exact mul_nonneg (mul_nonneg h1 h2) hCw
  have hHB2_eq_fun : HB2 = fun x : Pos => KB *
      (Metric.ball X (2 * d)).indicator (fun _ : Pos => (1 : ℝ)) x := by
    funext x
    by_cases hx : x ∈ B2
    · have hx' : x ∈ Metric.ball X (2 * d) := hx
      simp [HB2, coreB2, KB, B2, hx', Set.indicator_of_mem hx']
    · have hx' : x ∉ Metric.ball X (2 * d) := hx
      simp [HB2, coreB2, B2, hx', Set.indicator_of_notMem hx']
  have hHB2_int : Integrable HB2 volume := by
    rw [hHB2_eq_fun]
    exact (integrable_ball_indicator_one X (2 * d)).const_mul KB
  -- H integrable
  have hH_int : Integrable H volume := by
    have h := (((hH1_int.add hH2_int).add hHS1_int).add hHS2_int).add hHB2_int
    have h_eq : H = H1 + H2 + HS1 + HS2 + HB2 := rfl
    rw [h_eq]
    exact h
  -- pointwise majorant
  have hterm_nonneg : ∀ (S : Set Pos) (f : Pos → ℝ) (x : Pos),
      (∀ z ∈ S, 0 ≤ f z) → 0 ≤ S.indicator f x := fun S f x hf =>
    Set.indicator_nonneg hf x
  have hH1_nn : ∀ x : Pos, 0 ≤ H1 x := fun x =>
    hterm_nonneg A1 core1 x (fun z _ =>
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_nonneg hdpos.le _))
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hw0 z)))
  have hH2_nn : ∀ x : Pos, 0 ≤ H2 x := fun x =>
    hterm_nonneg A2 core2 x (fun z _ =>
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_nonneg hdpos.le _))
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hw0 z)))
  have hHS1_nn : ∀ x : Pos, 0 ≤ HS1 x := fun x =>
    hterm_nonneg S1 coreS1 x (fun z _ =>
      mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hw0 z)))
  have hHS2_nn : ∀ x : Pos, 0 ≤ HS2 x := fun x =>
    hterm_nonneg S2 coreS2 x (fun z _ =>
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hCw)
        (Real.rpow_nonneg (norm_nonneg _) _))
  have hHB2_nn : ∀ x : Pos, 0 ≤ HB2 x := fun x =>
    hterm_nonneg B2 coreB2 x (fun z _ => hKB_nonneg)
  have hpt : ∀ x : Pos,
      (‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α)) * w x ≤ H x := by
    intro x
    have htri : d ≤ ‖x - X‖ + ‖x - X'‖ := by
      have hsub : X - X' = (X - x) + (x - X') := by abel
      calc d = ‖X - X'‖ := rfl
        _ = ‖(X - x) + (x - X')‖ := by rw [← hsub]
        _ ≤ ‖X - x‖ + ‖x - X'‖ := norm_add_le _ _
        _ = ‖x - X‖ + ‖x - X'‖ := by rw [norm_sub_rev]
    by_cases hxA1 : x ∈ A1
    · have hxa : ‖x - X‖ < d / 2 := by
        simpa [A1, Metric.mem_ball, dist_eq_norm] using hxA1
      have hbge : d / 2 < ‖x - X'‖ := by linarith
      have hbpow : ‖x - X'‖ ^ (-α) ≤ (d / 2) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (by linarith : 0 < d / 2) hbge.le (by linarith)
      have hb2 : (d / 2) ^ (-α) = (2 : ℝ) ^ α * d ^ (-α) :=
        div_two_rpow_neg hαpos hdpos
      have hH1x : H1 x = core1 x := Set.indicator_of_mem hxA1 core1
      have hgmul : (‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α)) * w x ≤ core1 x := by
        have h1 : ‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α) ≤
            ‖x - X‖ ^ (-α) * ((2 : ℝ) ^ α * d ^ (-α)) := by
          have hmul := mul_le_mul_of_nonneg_left (hb2 ▸ hbpow)
            (Real.rpow_nonneg (norm_nonneg (x - X)) (-α))
          simpa [mul_comm] using hmul
        calc (‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α)) * w x
            ≤ (‖x - X‖ ^ (-α) * ((2 : ℝ) ^ α * d ^ (-α))) * w x :=
              mul_le_mul_of_nonneg_right h1 (hw0 x)
          _ = core1 x := by
              simp only [core1]
              ring
      calc (‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α)) * w x
          ≤ core1 x := hgmul
        _ = H1 x := hH1x.symm
        _ ≤ H x := by
            rw [hH_expand x]
            linarith [hH2_nn x, hHS1_nn x, hHS2_nn x, hHB2_nn x]
    · by_cases hxA2 : x ∈ A2
      · have hxb : ‖x - X'‖ < d / 2 := by
          simpa [A2, Metric.mem_ball, dist_eq_norm] using hxA2
        have htri' : d ≤ ‖x - X'‖ + ‖x - X‖ := by linarith [htri]
        have hage : d / 2 < ‖x - X‖ := by linarith
        have hapow : ‖x - X‖ ^ (-α) ≤ (d / 2) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos (by linarith : 0 < d / 2) hage.le (by linarith)
        have ha2 : (d / 2) ^ (-α) = (2 : ℝ) ^ α * d ^ (-α) :=
          div_two_rpow_neg hαpos hdpos
        have hH2x : H2 x = core2 x := Set.indicator_of_mem hxA2 core2
        have hgmul : (‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α)) * w x ≤ core2 x := by
          have h1 : ‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α) ≤
              ((2 : ℝ) ^ α * d ^ (-α)) * ‖x - X'‖ ^ (-α) := by
            have hmul := mul_le_mul_of_nonneg_right (ha2 ▸ hapow)
              (Real.rpow_nonneg (norm_nonneg (x - X')) (-α))
            simpa [mul_comm] using hmul
          calc (‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α)) * w x
              ≤ (((2 : ℝ) ^ α * d ^ (-α)) * ‖x - X'‖ ^ (-α)) * w x :=
                mul_le_mul_of_nonneg_right h1 (hw0 x)
            _ = core2 x := by
                simp only [core2]
                ring
        calc (‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α)) * w x
            ≤ core2 x := hgmul
          _ = H2 x := hH2x.symm
          _ ≤ H x := by
              rw [hH_expand x]
              linarith [hH1_nn x, hHS1_nn x, hHS2_nn x, hHB2_nn x]
      · have hag : d / 2 ≤ ‖x - X‖ := by
          have h : ¬ ‖x - X‖ < d / 2 := by
            simpa [A1, Metric.mem_ball, dist_eq_norm] using hxA1
          exact le_of_not_gt h
        have hbg : d / 2 ≤ ‖x - X'‖ := by
          have h : ¬ ‖x - X'‖ < d / 2 := by
            simpa [A2, Metric.mem_ball, dist_eq_norm] using hxA2
          exact le_of_not_gt h
        by_cases hsmall : ‖x - X‖ < 2 * d
        · have hxball : x ∈ B2 := by
            simp only [B2, Metric.mem_ball, dist_eq_norm]
            exact hsmall
          have hHB2x : HB2 x = coreB2 x := Set.indicator_of_mem hxball coreB2
          have hd2pos : 0 < d / 2 := by linarith
          have hapow : ‖x - X‖ ^ (-α) ≤ (2 : ℝ) ^ α * d ^ (-α) := by
            have h := Real.rpow_le_rpow_of_nonpos hd2pos hag (by linarith : -α ≤ 0)
            have heq := div_two_rpow_neg hαpos hdpos
            simpa [heq] using h
          have hbpow : ‖x - X'‖ ^ (-α) ≤ (2 : ℝ) ^ α * d ^ (-α) := by
            have h := Real.rpow_le_rpow_of_nonpos hd2pos hbg (by linarith : -α ≤ 0)
            have heq := div_two_rpow_neg hαpos hdpos
            simpa [heq] using h
          have hprod : ‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α) ≤
              (4 : ℝ) ^ α * d ^ (-(2 * α)) := by
            have hmn := mul_le_mul hapow hbpow
              (Real.rpow_nonneg (norm_nonneg _) _)
              (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
                (Real.rpow_nonneg hdpos.le _))
            calc ‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α)
                ≤ ((2 : ℝ) ^ α * d ^ (-α)) * ((2 : ℝ) ^ α * d ^ (-α)) := hmn
              _ = ((2 : ℝ) ^ α * (2 : ℝ) ^ α) * (d ^ (-α) * d ^ (-α)) := by ring
              _ = (4 : ℝ) ^ α * d ^ (-(2 * α)) := by
                  rw [two_rpow_mul_self, neg_two_rpow_self hdpos]
          have hg_le : (‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α)) * w x ≤
              (4 : ℝ) ^ α * d ^ (-(2 * α)) * Cw := by
            calc (‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α)) * w x
                ≤ (4 : ℝ) ^ α * d ^ (-(2 * α)) * w x :=
                  mul_le_mul_of_nonneg_right hprod (hw0 x)
              _ ≤ (4 : ℝ) ^ α * d ^ (-(2 * α)) * Cw :=
                  mul_le_mul_of_nonneg_left (hwCw x)
                    (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
                      (Real.rpow_nonneg hdpos.le _))
          calc (‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α)) * w x
              ≤ coreB2 x := by simpa [coreB2, mul_assoc] using hg_le
            _ = HB2 x := hHB2x.symm
            _ ≤ H x := by
                rw [hH_expand x]
                linarith [hH1_nn x, hH2_nn x, hHS1_nn x, hHS2_nn x]
        · have ha_ge : 2 * d ≤ ‖x - X‖ := le_of_not_gt hsmall
          have htri_b : ‖x - X‖ ≤ ‖x - X'‖ + d := by
            have hsub : x - X = (x - X') + (X' - X) := by abel
            calc ‖x - X‖ = ‖(x - X') + (X' - X)‖ := by rw [← hsub]
              _ ≤ ‖x - X'‖ + ‖X' - X‖ := norm_add_le _ _
              _ = ‖x - X'‖ + d := by simp [d, norm_sub_rev]
          have hb_ge_half : ‖x - X‖ / 2 ≤ ‖x - X'‖ := by linarith
          have hbpow : ‖x - X'‖ ^ (-α) ≤ (2 : ℝ) ^ α * ‖x - X‖ ^ (-α) := by
            have hxpos : 0 < ‖x - X‖ := by linarith
            have hhalfpos : 0 < ‖x - X‖ / 2 := by linarith
            have h := Real.rpow_le_rpow_of_nonpos hhalfpos hb_ge_half (by linarith : -α ≤ 0)
            have heq : (‖x - X‖ / 2) ^ (-α) = (2 : ℝ) ^ α * ‖x - X‖ ^ (-α) :=
              div_two_rpow_neg hαpos (by linarith : 0 < ‖x - X‖)
            simpa [heq] using h
          have hprod : ‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α) ≤
              (2 : ℝ) ^ α * ‖x - X‖ ^ (-(2 * α)) := by
            calc ‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α)
                ≤ ‖x - X‖ ^ (-α) * ((2 : ℝ) ^ α * ‖x - X‖ ^ (-α)) :=
                  mul_le_mul_of_nonneg_left hbpow (Real.rpow_nonneg (norm_nonneg _) _)
              _ = (2 : ℝ) ^ α * (‖x - X‖ ^ (-α) * ‖x - X‖ ^ (-α)) := by ring
              _ = (2 : ℝ) ^ α * ‖x - X‖ ^ (-(2 * α)) := by
                  rw [neg_two_rpow_self (by linarith : 0 < ‖x - X‖)]
          have hg_le : (‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α)) * w x ≤
              (2 : ℝ) ^ α * (‖x - X‖ ^ (-(2 * α)) * w x) := by
            calc (‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α)) * w x
                ≤ ((2 : ℝ) ^ α * ‖x - X‖ ^ (-(2 * α))) * w x :=
                  mul_le_mul_of_nonneg_right hprod (hw0 x)
              _ = (2 : ℝ) ^ α * (‖x - X‖ ^ (-(2 * α)) * w x) := by ring
          by_cases hlarge : 1 ≤ ‖x - X‖
          · have hxS1 : x ∈ S1 := hlarge
            have hHS1x : HS1 x = coreS1 x := Set.indicator_of_mem hxS1 coreS1
            calc (‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α)) * w x
                ≤ coreS1 x := by simpa [coreS1] using hg_le
              _ = HS1 x := hHS1x.symm
              _ ≤ H x := by
                  rw [hH_expand x]
                  linarith [hH1_nn x, hH2_nn x, hHS2_nn x, hHB2_nn x]
          · have hxle1 : ‖x - X‖ ≤ 1 := le_of_not_ge hlarge
            have hxS2 : x ∈ S2 := ⟨ha_ge, hxle1⟩
            have hHS2x : HS2 x = coreS2 x := Set.indicator_of_mem hxS2 coreS2
            have hcmp : (2 : ℝ) ^ α * (‖x - X‖ ^ (-(2 * α)) * w x) ≤
                (2 : ℝ) ^ α * Cw * ‖x - X‖ ^ (-(2 * α)) := by
              have hwle : w x ≤ Cw := hwCw x
              have h1 : (2 : ℝ) ^ α * (‖x - X‖ ^ (-(2 * α)) * w x) ≤
                  (2 : ℝ) ^ α * (‖x - X‖ ^ (-(2 * α)) * Cw) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hwle (Real.rpow_nonneg (norm_nonneg _) _))
                  (Real.rpow_nonneg (by norm_num) _)
              calc (2 : ℝ) ^ α * (‖x - X‖ ^ (-(2 * α)) * w x)
                  ≤ (2 : ℝ) ^ α * (‖x - X‖ ^ (-(2 * α)) * Cw) := h1
                _ = (2 : ℝ) ^ α * Cw * ‖x - X‖ ^ (-(2 * α)) := by ring
            calc (‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α)) * w x
                ≤ coreS2 x := by simpa [coreS2] using hg_le.trans hcmp
              _ = HS2 x := hHS2x.symm
              _ ≤ H x := by
                  rw [hH_expand x]
                  linarith [hH1_nn x, hH2_nn x, hHS1_nn x, hHB2_nn x]
  -- integrability of g and comparison
  let g : Pos → ℝ := fun x => (‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α)) * w x
  have hg_meas : AEStronglyMeasurable g volume := by
    have hm1 : AEStronglyMeasurable (fun x : Pos => ‖x - X‖ ^ (-α)) volume :=
      (hnorm_meas.pow_const (-α)).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun x : Pos => ‖x - X'‖ ^ (-α)) volume :=
      (hnorm'_meas.pow_const (-α)).aestronglyMeasurable
    exact (hm1.mul hm2).mul hw_meas
  have hg_nonneg : ∀ x : Pos, 0 ≤ g x := fun x =>
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) (hw0 x)
  have hg_int : Integrable g volume :=
    hH_int.mono' hg_meas (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hg_nonneg x)]
      exact hpt x)
  have hle : ∫ x : Pos, g x ≤ ∫ x : Pos, H x :=
    integral_mono hg_int hH_int hpt
  -- constants and piece bounds
  let V : ℝ := (volume : Measure Pos).real (Metric.ball (0 : Pos) 1)
  let M4 : ℝ := ∫ x : Pos, (1 + ‖x‖) ^ (-(4 : ℝ)) ∂volume
  let Cfac : ℝ := if α = 3 / 2 then (1 : ℝ) else |3 - 2 * α|⁻¹
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hM4_nonneg : 0 ≤ M4 := by
    apply integral_nonneg
    intro x
    exact Real.rpow_nonneg (by positivity) _
  have hCfac0 : 0 ≤ Cfac := by
    dsimp [Cfac]
    split_ifs with h
    · norm_num
    · exact inv_nonneg.mpr (abs_nonneg _)
  have hH1_bound : ∫ x : Pos, H1 x ∂volume ≤
      (2 : ℝ) ^ α * Cw * ballRpowIntegral α * d⁻¹ := by
    have h := ball_weighted_bound hα1 hα2 hCw hw0 hwCw hdpos hdle (hJ X)
    simpa [H1, core1, A1] using h
  have hH2_bound : ∫ x : Pos, H2 x ∂volume ≤
      (2 : ℝ) ^ α * Cw * ballRpowIntegral α * d⁻¹ := by
    have h := ball_weighted_bound hα1 hα2 hCw hw0 hwCw hdpos hdle (hJ X')
    simpa [H2, core2, A2] using h
  have h4int : Integrable (fun x : Pos => (1 + ‖x‖) ^ (-(4 : ℝ))) volume := pr_ipow4_integrable
  have hw_int_le : ∫ x : Pos, w x ∂volume ≤ Cw * M4 := by
    have hmono := integral_mono hw_int (h4int.const_mul Cw) hw
    rw [integral_const_mul] at hmono
    exact hmono
  have hHS1_bound : ∫ x : Pos, HS1 x ∂volume ≤ (2 : ℝ) ^ α * Cw * M4 := by
    have h1 := integral_mono hHS1_int (hw_int.const_mul ((2 : ℝ) ^ α)) hHS1_le_fun
    rw [integral_const_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left hw_int_le
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) α)
    calc ∫ x : Pos, HS1 x ∂volume
        ≤ (2 : ℝ) ^ α * ∫ x : Pos, w x ∂volume := h1
      _ ≤ (2 : ℝ) ^ α * (Cw * M4) := h2
      _ = (2 : ℝ) ^ α * Cw * M4 := by ring
  have hHS2_eq_fun : HS2 = fun x : Pos => (2 : ℝ) ^ α * Cw *
      (Set.Icc (2 * d) 1).indicator (fun r : ℝ => r ^ (-(2 * α))) ‖x - X‖ := by
    funext x
    have hiff : x ∈ S2 ↔ ‖x - X‖ ∈ Set.Icc (2 * d) 1 := Iff.rfl
    by_cases hx : x ∈ S2
    · have hxI : ‖x - X‖ ∈ Set.Icc (2 * d) 1 := hiff.mp hx
      rw [show HS2 x = coreS2 x from Set.indicator_of_mem hx coreS2,
        Set.indicator_of_mem hxI]
    · have hxI : ‖x - X‖ ∉ Set.Icc (2 * d) 1 := fun h => hx (hiff.mpr h)
      rw [show HS2 x = 0 from Set.indicator_of_notMem hx coreS2,
        Set.indicator_of_notMem hxI, mul_zero]
  have hHS2_bound : ∫ x : Pos, HS2 x ∂volume ≤
      (2 : ℝ) ^ α * Cw * (3 * V * Cfac) * d⁻¹ := by
    have hann := annulus_rpow_integral_le (α := α) (d := d) hα1 hα2 hdpos hdle
    have hann' : ∫ x : Pos, (Set.Icc (2 * d) 1).indicator
        (fun r : ℝ => r ^ (-(2 * α))) ‖x‖ ∂volume ≤ (3 * V * Cfac) * d⁻¹ := by
      simpa [V, Cfac, mul_assoc] using hann
    have htrans := annulus_rpow_integral_translated (α := α) (d := d) X
    have hval : ∫ x : Pos, HS2 x ∂volume =
        (2 : ℝ) ^ α * Cw * ∫ x : Pos, (Set.Icc (2 * d) 1).indicator
          (fun r : ℝ => r ^ (-(2 * α))) ‖x‖ ∂volume := by
      rw [hHS2_eq_fun, integral_const_mul, htrans]
    rw [hval]
    have hcoef0 : 0 ≤ (2 : ℝ) ^ α * Cw :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) hCw
    calc (2 : ℝ) ^ α * Cw * ∫ x : Pos, (Set.Icc (2 * d) 1).indicator
          (fun r : ℝ => r ^ (-(2 * α))) ‖x‖ ∂volume
        ≤ (2 : ℝ) ^ α * Cw * ((3 * V * Cfac) * d⁻¹) :=
          mul_le_mul_of_nonneg_left hann' hcoef0
      _ = (2 : ℝ) ^ α * Cw * (3 * V * Cfac) * d⁻¹ := by ring
  have hHB2_bound : ∫ x : Pos, HB2 x ∂volume ≤ (4 : ℝ) ^ α * 8 * V * Cw * d⁻¹ := by
    have hval : ∫ x : Pos, HB2 x ∂volume =
        KB * (volume : Measure Pos).real (Metric.ball X (2 * d)) := by
      rw [hHB2_eq_fun, integral_const_mul]
      rw [MeasureTheory.integral_indicator_const (1 : ℝ) measurableSet_ball]
      simp [smul_eq_mul]
    rw [hval]
    have hvol : (volume : Measure Pos).real (Metric.ball X (2 * d)) =
        (2 * d) ^ (3 : ℕ) * V := by
      simpa [V] using volume_real_ball_eq X (by linarith : (0 : ℝ) ≤ 2 * d)
    rw [hvol]
    have hdpow_eq : d ^ (-(2 * α)) * d ^ (3 : ℕ) = d ^ (3 - 2 * α) := by
      rw [← Real.rpow_natCast d 3, ← Real.rpow_add hdpos]
      congr 1
      ring
    have hdpow_le : d ^ (3 - 2 * α) ≤ d⁻¹ := by
      have h := Real.rpow_le_rpow_of_exponent_ge hdpos hdle1
        (by linarith : (-1 : ℝ) ≤ 3 - 2 * α)
      simpa [Real.rpow_neg_one] using h
    have hKB_eq : KB * ((2 * d) ^ (3 : ℕ) * V) =
        (4 : ℝ) ^ α * 8 * V * Cw * (d ^ (-(2 * α)) * d ^ (3 : ℕ)) := by
      simp only [KB]
      rw [mul_pow]
      norm_num
      ring
    calc KB * ((2 * d) ^ (3 : ℕ) * V)
        = (4 : ℝ) ^ α * 8 * V * Cw * (d ^ (-(2 * α)) * d ^ (3 : ℕ)) := hKB_eq
      _ = (4 : ℝ) ^ α * 8 * V * Cw * d ^ (3 - 2 * α) := by rw [hdpow_eq]
      _ ≤ (4 : ℝ) ^ α * 8 * V * Cw * d⁻¹ := by
          have hconst0 : 0 ≤ (4 : ℝ) ^ α * 8 * V * Cw := by
            have h1 : 0 ≤ (4 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
            positivity
          exact mul_le_mul_of_nonneg_left hdpow_le hconst0
  -- assemble
  let Cnear : ℝ := 2 * (2 : ℝ) ^ α * Cw * ballRpowIntegral α
    + (2 : ℝ) ^ α * Cw * M4
    + (2 : ℝ) ^ α * Cw * (3 * V * Cfac)
    + (4 : ℝ) ^ α * 8 * V * Cw
  have hCnear0 : 0 ≤ Cnear := by
    have hB0 : 0 ≤ ballRpowIntegral α := ballRpowIntegral_nonneg α
    have h2α0 : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
    have h4α0 : 0 ≤ (4 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
    dsimp [Cnear]
    have t1 : 0 ≤ 2 * (2 : ℝ) ^ α * Cw * ballRpowIntegral α := by positivity
    have t2 : 0 ≤ (2 : ℝ) ^ α * Cw * M4 := by positivity
    have t3 : 0 ≤ (2 : ℝ) ^ α * Cw * (3 * V * Cfac) := by
      have : 0 ≤ 3 * V * Cfac := by positivity
      positivity
    have t4 : 0 ≤ (4 : ℝ) ^ α * 8 * V * Cw := by positivity
    linarith
  have hd_inv_ge_one : (1 : ℝ) ≤ d⁻¹ := by
    have hnn : 0 ≤ d⁻¹ := inv_nonneg.mpr hdpos.le
    have h1 : (1 : ℝ) = d * d⁻¹ := (mul_inv_cancel₀ hdpos.ne').symm
    have h2 : d * d⁻¹ ≤ 1 * d⁻¹ := mul_le_mul_of_nonneg_right hdle1 hnn
    rw [h1]
    simpa using h2
  have hH_sum : ∫ x : Pos, H x ∂volume =
      (∫ x : Pos, H1 x ∂volume) + (∫ x : Pos, H2 x ∂volume) +
        (∫ x : Pos, HS1 x ∂volume) + (∫ x : Pos, HS2 x ∂volume) +
        (∫ x : Pos, HB2 x ∂volume) := by
    have h12 : Integrable (fun x => H1 x + H2 x) volume := hH1_int.add hH2_int
    have h123 : Integrable (fun x => (H1 x + H2 x) + HS1 x) volume := h12.add hHS1_int
    have h1234 : Integrable (fun x => ((H1 x + H2 x) + HS1 x) + HS2 x) volume :=
      h123.add hHS2_int
    have i12 : ∫ x : Pos, (H1 x + H2 x) ∂volume =
        (∫ x : Pos, H1 x ∂volume) + ∫ x : Pos, H2 x ∂volume := by
      simpa [Pi.add_apply] using integral_add hH1_int hH2_int
    have i123 : ∫ x : Pos, ((H1 x + H2 x) + HS1 x) ∂volume =
        (∫ x : Pos, (H1 x + H2 x) ∂volume) + ∫ x : Pos, HS1 x ∂volume := by
      simpa [Pi.add_apply] using integral_add h12 hHS1_int
    have i1234 : ∫ x : Pos, (((H1 x + H2 x) + HS1 x) + HS2 x) ∂volume =
        (∫ x : Pos, ((H1 x + H2 x) + HS1 x) ∂volume) + ∫ x : Pos, HS2 x ∂volume := by
      simpa [Pi.add_apply] using integral_add h123 hHS2_int
    have iH : ∫ x : Pos, H x ∂volume =
        ∫ x : Pos, ((((H1 x + H2 x) + HS1 x) + HS2 x) + HB2 x) ∂volume := rfl
    have iHB : ∫ x : Pos, ((((H1 x + H2 x) + HS1 x) + HS2 x) + HB2 x) ∂volume =
        (∫ x : Pos, (((H1 x + H2 x) + HS1 x) + HS2 x) ∂volume) +
          ∫ x : Pos, HB2 x ∂volume := by
      simpa [Pi.add_apply] using integral_add h1234 hHB2_int
    rw [iH, iHB, i1234, i123, i12]
  have hH_bound : ∫ x : Pos, H x ∂volume ≤ Cnear * d⁻¹ := by
    rw [hH_sum]
    have hHS1_scaled : (2 : ℝ) ^ α * Cw * M4 ≤ (2 : ℝ) ^ α * Cw * M4 * d⁻¹ := by
      have hcoef0 : 0 ≤ (2 : ℝ) ^ α * Cw * M4 := by
        have h2α0 : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
        positivity
      calc (2 : ℝ) ^ α * Cw * M4 = (2 : ℝ) ^ α * Cw * M4 * 1 := (mul_one _).symm
        _ ≤ (2 : ℝ) ^ α * Cw * M4 * d⁻¹ :=
            mul_le_mul_of_nonneg_left hd_inv_ge_one hcoef0
    have hHS1b' : ∫ x : Pos, HS1 x ∂volume ≤
        ((2 : ℝ) ^ α * Cw * M4) * d⁻¹ := hHS1_bound.trans hHS1_scaled
    have hstep1 := add_le_add hH1_bound hH2_bound
    have hstep2 := add_le_add hstep1 hHS1b'
    have hstep3 := add_le_add hstep2 hHS2_bound
    have h4 := add_le_add hstep3 hHB2_bound
    have hsum_le :
        (∫ x : Pos, H1 x ∂volume) + (∫ x : Pos, H2 x ∂volume) +
          (∫ x : Pos, HS1 x ∂volume) + (∫ x : Pos, HS2 x ∂volume) +
          (∫ x : Pos, HB2 x ∂volume) ≤
        ((2 : ℝ) ^ α * Cw * ballRpowIntegral α) * d⁻¹ +
          ((2 : ℝ) ^ α * Cw * ballRpowIntegral α) * d⁻¹ +
          ((2 : ℝ) ^ α * Cw * M4) * d⁻¹ +
          ((2 : ℝ) ^ α * Cw * (3 * V * Cfac)) * d⁻¹ +
          ((4 : ℝ) ^ α * 8 * V * Cw) * d⁻¹ := by
      simpa [add_assoc] using h4
    have hcombine :
        ((2 : ℝ) ^ α * Cw * ballRpowIntegral α) * d⁻¹ +
          ((2 : ℝ) ^ α * Cw * ballRpowIntegral α) * d⁻¹ +
          ((2 : ℝ) ^ α * Cw * M4) * d⁻¹ +
          ((2 : ℝ) ^ α * Cw * (3 * V * Cfac)) * d⁻¹ +
          ((4 : ℝ) ^ α * 8 * V * Cw) * d⁻¹ = Cnear * d⁻¹ := by
      dsimp [Cnear]
      ring
    rw [← hcombine]
    exact hsum_le
  have hCnear_eq : Cnear = nearConst α Cw := by
    simp [Cnear, nearConst, V, M4, Cfac, ballVolume, weight4Integral, facC]
  calc ∫ x : Pos, (‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α)) * w x
      ≤ ∫ x : Pos, H x ∂volume := hle
    _ ≤ Cnear * d⁻¹ := hH_bound
    _ = nearConst α Cw * ‖X - X'‖⁻¹ := by rw [hCnear_eq]


theorem weighted_riesz_conv_le {α Cw : ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hCw : 0 ≤ Cw)
    {w : Pos → ℝ} (hw0 : ∀ x, 0 ≤ w x) (hw_meas : AEStronglyMeasurable w volume)
    (hw : ∀ x, w x ≤ Cw * (1 + ‖x‖) ^ (-(4 : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X X' : Pos, X ≠ X' →
      ∫ x : Pos, (‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α)) * w x ≤
        C * (1 + ‖X - X'‖⁻¹) := by
  obtain ⟨J, hJ0, hJ⟩ := weighted_riesz_potential_le hα1 hα2 hCw hw0 hw_meas hw
  let C : ℝ := (2 : ℝ) ^ (α + 3) * J + nearConst α Cw
  have hC0 : 0 ≤ C := by
    have h1 : 0 ≤ (2 : ℝ) ^ (α + 3) * J :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) hJ0
    have h2 : 0 ≤ nearConst α Cw := nearConst_nonneg hCw
    dsimp [C]
    linarith
  refine ⟨C, hC0, fun X X' hd => ?_⟩
  have hdpos : 0 < ‖X - X'‖ := by
    apply norm_pos_iff.mpr
    exact sub_ne_zero.mpr hd
  by_cases hhalf : (1 / 2 : ℝ) ≤ ‖X - X'‖
  · have hfar := weighted_riesz_conv_far hα1 hα2 hw0 hw_meas hd hhalf hJ
    have hcoef : (2 : ℝ) ^ (α + 3) * J ≤ C := by
      have h2 : 0 ≤ nearConst α Cw := nearConst_nonneg hCw
      dsimp [C]
      linarith
    have hone : (0 : ℝ) ≤ 1 + ‖X - X'‖⁻¹ := by
      have := inv_nonneg.mpr (norm_nonneg (X - X'))
      positivity
    calc ∫ x : Pos, (‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α)) * w x
        ≤ (2 : ℝ) ^ (α + 3) * J * (1 + ‖X - X'‖⁻¹) := hfar
      _ ≤ C * (1 + ‖X - X'‖⁻¹) :=
          mul_le_mul_of_nonneg_right hcoef hone
  · have hnear_le : ‖X - X'‖ ≤ 1 / 2 := le_of_not_ge hhalf
    have hnear := weighted_riesz_conv_near hα1 hα2 hCw hw0 hw_meas hw hd hnear_le
      (fun Y => (hJ Y).1)
    have hnear0 : 0 ≤ nearConst α Cw := nearConst_nonneg hCw
    have hcoef : nearConst α Cw ≤ C := by
      have h1 : 0 ≤ (2 : ℝ) ^ (α + 3) * J :=
        mul_nonneg (Real.rpow_nonneg (by norm_num) _) hJ0
      dsimp [C]
      linarith
    have hone : ‖X - X'‖⁻¹ ≤ 1 + ‖X - X'‖⁻¹ := by linarith
    have hnonneg : 0 ≤ 1 + ‖X - X'‖⁻¹ := by
      have := inv_nonneg.mpr (norm_nonneg (X - X'))
      positivity
    calc ∫ x : Pos, (‖x - X‖ ^ (-α) * ‖x - X'‖ ^ (-α)) * w x
        ≤ nearConst α Cw * ‖X - X'‖⁻¹ := hnear
      _ ≤ nearConst α Cw * (1 + ‖X - X'‖⁻¹) :=
          mul_le_mul_of_nonneg_left hone hnear0
      _ ≤ C * (1 + ‖X - X'‖⁻¹) :=
          mul_le_mul_of_nonneg_right hcoef hnonneg

end RieszChaos.SwarmM10
