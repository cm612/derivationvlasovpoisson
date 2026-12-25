module

public import ChaosF.Section4.Proofs.PrcPairA
public import ChaosF.Barrier.ProbBase
public import ChaosF.Final.Proofs.TbaA

/-! # Part F, `trj_pair_weight`: the weighted pair mass of the reference law (prefix `tw_`)

For the reference density `f τ` with `f τ z ≤ C exp(-c(|x|+|v|))`, the product law `μ ⊗ μ` of
`μ = markLaw f τ` gives the weight `(1+|v₁|+|v₂|) 1{|x₁-x₂| ≤ 3r}` a mass at most `C' r³`.

Plan: Tonelli on `μ ⊗ μ = (vol ⊗ vol).withDensity (g z₁ g z₂)`; for fixed `z₁` the `x₂`-integral
over the ball of radius `3r` has volume `27 r³ V`, and the `v₂`-integral is `∫ (1+|v₂|) e^{-c|v₂|}`;
the `z₁`-integral is a product of two finite exponential moments. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open scoped ENNReal

/-- `(1+t) e^{-ct} ≤ (1+2/c) e^{-ct/2}` for `t ≥ 0`. -/
lemma tw_poly_exp_le (c : ℝ) (hc : 0 < c) (t : ℝ) (ht : 0 ≤ t) :
    (1 + t) * Real.exp (-c * t) ≤ (1 + 2 / c) * Real.exp (-(c / 2) * t) := by
  have hE : 0 < Real.exp (-(c / 2) * t) := Real.exp_pos _
  have hsplit : Real.exp (-c * t) = Real.exp (-(c / 2) * t) * Real.exp (-(c / 2) * t) := by
    rw [← Real.exp_add]; ring_nf
  have hle : Real.exp (-c * t) ≤ Real.exp (-(c / 2) * t) := by
    rw [hsplit]
    exact mul_le_of_le_one_left hE.le (Real.exp_le_one_iff.mpr (by nlinarith))
  have hs : (c / 2) * t + 1 ≤ Real.exp ((c / 2) * t) := Real.add_one_le_exp _
  have hEq : Real.exp (-(c / 2) * t) = (Real.exp ((c / 2) * t))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  have hc2 : 0 < 2 / c := by positivity
  have hkey : t * Real.exp (-(c / 2) * t) ≤ 2 / c := by
    rw [hEq, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have ht' : t = (2 / c) * ((c / 2) * t) := by field_simp
    calc t = (2 / c) * ((c / 2) * t) := ht'
      _ ≤ (2 / c) * Real.exp ((c / 2) * t) :=
          mul_le_mul_of_nonneg_left (by linarith) hc2.le
  have hsq : t * Real.exp (-c * t) ≤ 2 / c * Real.exp (-(c / 2) * t) := by
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hkey hE.le
  have hexp : (1 + t) * Real.exp (-c * t) = Real.exp (-c * t) + t * Real.exp (-c * t) := by ring
  rw [hexp]
  calc Real.exp (-c * t) + t * Real.exp (-c * t)
      ≤ Real.exp (-(c / 2) * t) + 2 / c * Real.exp (-(c / 2) * t) := add_le_add hle hsq
    _ = (1 + 2 / c) * Real.exp (-(c / 2) * t) := by ring

/-- `v ↦ (1+|v|) e^{-c|v|}` is integrable on `Pos`. -/
lemma tw_vel_integrable (c : ℝ) (hc : 0 < c) :
    Integrable (fun v : Pos => (1 + ‖v‖) * Real.exp (-c * ‖v‖)) volume := by
  refine ((ChaosF.BarrierProofs.pb_exp_integrable (half_pos hc)).const_mul (1 + 2 / c)).mono' ?_ ?_
  · exact (by fun_prop : Continuous fun v : Pos => (1 + ‖v‖) * Real.exp (-c * ‖v‖)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun v => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact tw_poly_exp_le c hc ‖v‖ (norm_nonneg v)

/-- Pointwise bound of the integrand of the pair weight, after the second density is bounded. -/
lemma tw_pair_bound (C c r : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (g : Phase → ℝ)
    (hg0 : ∀ z : Phase, 0 ≤ g z)
    (hgz : ∀ z : Phase, g z ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖))) (z1 z2 : Phase) :
    ENNReal.ofReal (g z1) * ENNReal.ofReal (g z2) *
      ENNReal.ofReal ((1 + ‖z1.2‖ + ‖z2.2‖) * (if ‖z1.1 - z2.1‖ ≤ 3 * r then 1 else 0))
    ≤ ENNReal.ofReal (g z1) * ((Metric.closedBall z1.1 (3 * r)).indicator 1 z2.1 *
        (ENNReal.ofReal (C * (1 + ‖z1.2‖)) * ENNReal.ofReal ((1 + ‖z2.2‖) * Real.exp (-c * ‖z2.2‖)))) := by
  by_cases h : ‖z1.1 - z2.1‖ ≤ 3 * r
  · have hmem : z2.1 ∈ Metric.closedBall z1.1 (3 * r) := by
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]; exact h
    have hg2 : g z2 ≤ C * Real.exp (-c * ‖z2.2‖) := by
      refine (hgz z2).trans (mul_le_mul_of_nonneg_left ?_ hC)
      apply Real.exp_le_exp.mpr
      nlinarith [norm_nonneg z2.1, norm_nonneg z2.2]
    have key : ENNReal.ofReal (g z2) * ENNReal.ofReal ((1 + ‖z1.2‖ + ‖z2.2‖) * 1) ≤
        ENNReal.ofReal (C * (1 + ‖z1.2‖)) * ENNReal.ofReal ((1 + ‖z2.2‖) * Real.exp (-c * ‖z2.2‖)) := by
      rw [← ENNReal.ofReal_mul (hg0 z2), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hE : 0 ≤ Real.exp (-c * ‖z2.2‖) := (Real.exp_pos _).le
      have ha := norm_nonneg z1.2
      have hb := norm_nonneg z2.2
      calc g z2 * ((1 + ‖z1.2‖ + ‖z2.2‖) * 1)
          ≤ (C * Real.exp (-c * ‖z2.2‖)) * ((1 + ‖z1.2‖ + ‖z2.2‖) * 1) :=
            mul_le_mul_of_nonneg_right hg2 (by positivity)
        _ ≤ (C * Real.exp (-c * ‖z2.2‖)) * ((1 + ‖z1.2‖) * (1 + ‖z2.2‖)) :=
            mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg ha hb]) (by positivity)
        _ = C * (1 + ‖z1.2‖) * ((1 + ‖z2.2‖) * Real.exp (-c * ‖z2.2‖)) := by ring
    rw [if_pos h, Set.indicator_of_mem hmem, Pi.one_apply]
    calc ENNReal.ofReal (g z1) * ENNReal.ofReal (g z2) *
          ENNReal.ofReal ((1 + ‖z1.2‖ + ‖z2.2‖) * 1)
        = ENNReal.ofReal (g z1) * (ENNReal.ofReal (g z2) *
            ENNReal.ofReal ((1 + ‖z1.2‖ + ‖z2.2‖) * 1)) := by ring
      _ ≤ ENNReal.ofReal (g z1) * (ENNReal.ofReal (C * (1 + ‖z1.2‖)) *
            ENNReal.ofReal ((1 + ‖z2.2‖) * Real.exp (-c * ‖z2.2‖))) := by gcongr
      _ = _ := by rw [one_mul]
  · rw [if_neg h, mul_zero, ENNReal.ofReal_zero, mul_zero]
    exact bot_le

/-- The weighted pair mass of `g ⊗ g` (with `g` a density bounded by `C e^{-c(|x|+|v|)}`). -/
lemma tw_core (C c r : ℝ) (hc : 0 < c) (hC : 0 ≤ C) (hr : 0 ≤ r) (g : Phase → ℝ)
    (hgm : Measurable g) (hg0 : ∀ z : Phase, 0 ≤ g z)
    (hgz : ∀ z : Phase, g z ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖))) :
    ∫⁻ p, ENNReal.ofReal ((1 + ‖p.1.2‖ + ‖p.2.2‖) * (if ‖p.1.1 - p.2.1‖ ≤ 3 * r then 1 else 0))
      ∂((volume.withDensity (fun z => ENNReal.ofReal (g z))).prod
        (volume.withDensity (fun z => ENNReal.ofReal (g z))))
    ≤ ENNReal.ofReal (r ^ 3) * (ENNReal.ofReal 27 * volume (Metric.closedBall (0 : Pos) 1) *
        ((∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖) * Real.exp (-c * ‖v‖))) *
          ((∫⁻ x : Pos, ENNReal.ofReal (C * Real.exp (-c * ‖x‖))) *
            ∫⁻ v : Pos, ENNReal.ofReal (C * ((1 + ‖v‖) * Real.exp (-c * ‖v‖)))))) := by
  have hd : Measurable (fun z : Phase => ENNReal.ofReal (g z)) := hgm.ennreal_ofReal
  have hΦ : Measurable (fun p : Phase × Phase =>
      ENNReal.ofReal ((1 + ‖p.1.2‖ + ‖p.2.2‖) * (if ‖p.1.1 - p.2.1‖ ≤ 3 * r then 1 else 0))) :=
    Measurable.ennreal_ofReal (Measurable.mul (by fun_prop)
      (Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) measurable_const measurable_const))
  have hF : Measurable (fun z : Phase × Phase => ENNReal.ofReal (g z.1) * ENNReal.ofReal (g z.2)) :=
    (hd.comp measurable_fst).mul (hd.comp measurable_snd)
  rw [MeasureTheory.prod_withDensity hd hd,
    lintegral_withDensity_eq_lintegral_mul _ (hF) hΦ]
  simp only [Pi.mul_apply]
  -- the reference function of the outer variable
  have hVol : ∀ x : Pos, volume (Metric.closedBall x (3 * r)) =
      ENNReal.ofReal 27 * ENNReal.ofReal (r ^ 3) * volume (Metric.closedBall (0 : Pos) 1) := by
    intro x
    rw [prc_ball_volume x (by positivity), show (3 * r) ^ 3 = 27 * r ^ 3 by ring,
      ENNReal.ofReal_mul (by norm_num), mul_assoc]
  have hmeasH : Measurable (fun v : Pos => ENNReal.ofReal ((1 + ‖v‖) * Real.exp (-c * ‖v‖))) :=
    Measurable.ennreal_ofReal (by fun_prop)
  -- inner integral over the second point, for fixed first point
  have hinner : ∀ z1 : Phase, ∫⁻ z2 : Phase,
      ENNReal.ofReal (g z1) * ENNReal.ofReal (g z2) *
        ENNReal.ofReal ((1 + ‖z1.2‖ + ‖z2.2‖) * (if ‖z1.1 - z2.1‖ ≤ 3 * r then 1 else 0))
      ≤ ENNReal.ofReal (g z1) * (ENNReal.ofReal 27 * ENNReal.ofReal (r ^ 3) *
          volume (Metric.closedBall (0 : Pos) 1) *
          ((ENNReal.ofReal (C * (1 + ‖z1.2‖))) *
            ∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖) * Real.exp (-c * ‖v‖)))) := by
    intro z1
    have hmeas : Measurable (fun z2 : Phase => (Metric.closedBall z1.1 (3 * r)).indicator (1 : Pos → ℝ≥0∞) z2.1 *
        (ENNReal.ofReal (C * (1 + ‖z1.2‖)) * ENNReal.ofReal ((1 + ‖z2.2‖) * Real.exp (-c * ‖z2.2‖)))) := by
      refine Measurable.mul ?_ ?_
      · exact (measurable_const.indicator measurableSet_closedBall).comp measurable_fst
      · exact (measurable_const.mul (by fun_prop : Measurable fun z2 : Phase =>
          ENNReal.ofReal ((1 + ‖z2.2‖) * Real.exp (-c * ‖z2.2‖))))
    calc ∫⁻ z2 : Phase, ENNReal.ofReal (g z1) * ENNReal.ofReal (g z2) *
          ENNReal.ofReal ((1 + ‖z1.2‖ + ‖z2.2‖) * (if ‖z1.1 - z2.1‖ ≤ 3 * r then 1 else 0))
        ≤ ∫⁻ z2 : Phase, ENNReal.ofReal (g z1) * ((Metric.closedBall z1.1 (3 * r)).indicator 1 z2.1 *
          (ENNReal.ofReal (C * (1 + ‖z1.2‖)) * ENNReal.ofReal ((1 + ‖z2.2‖) * Real.exp (-c * ‖z2.2‖)))) :=
          lintegral_mono fun z2 => tw_pair_bound C c r hc hC g hg0 hgz z1 z2
      _ = ENNReal.ofReal (g z1) * ∫⁻ z2 : Phase, (Metric.closedBall z1.1 (3 * r)).indicator 1 z2.1 *
          (ENNReal.ofReal (C * (1 + ‖z1.2‖)) * ENNReal.ofReal ((1 + ‖z2.2‖) * Real.exp (-c * ‖z2.2‖))) := by
          rw [lintegral_const_mul _ hmeas]
      _ = ENNReal.ofReal (g z1) * ((∫⁻ x : Pos, (Metric.closedBall z1.1 (3 * r)).indicator 1 x) *
            ∫⁻ v : Pos, ENNReal.ofReal (C * (1 + ‖z1.2‖)) *
              ENNReal.ofReal ((1 + ‖v‖) * Real.exp (-c * ‖v‖))) := by
          congr 1
          rw [Measure.volume_eq_prod]
          exact lintegral_prod_mul (f := (Metric.closedBall z1.1 (3 * r)).indicator 1)
            (g := fun v : Pos => ENNReal.ofReal (C * (1 + ‖z1.2‖)) *
              ENNReal.ofReal ((1 + ‖v‖) * Real.exp (-c * ‖v‖)))
            (measurable_const.indicator measurableSet_closedBall).aemeasurable
            (measurable_const.mul hmeasH).aemeasurable
      _ = _ := by
          rw [lintegral_indicator_one measurableSet_closedBall, hVol z1.1,
            lintegral_const_mul _ hmeasH]
  -- the outer integral: pointwise bound by a product, then Tonelli
  have hpt : ∀ z1 : Phase, ENNReal.ofReal (g z1) * ENNReal.ofReal (C * (1 + ‖z1.2‖)) ≤
      ENNReal.ofReal (C * Real.exp (-c * ‖z1.1‖)) *
        ENNReal.ofReal (C * ((1 + ‖z1.2‖) * Real.exp (-c * ‖z1.2‖))) := by
    intro z1
    rw [← ENNReal.ofReal_mul (hg0 z1), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have he : Real.exp (-c * (‖z1.1‖ + ‖z1.2‖)) =
        Real.exp (-c * ‖z1.1‖) * Real.exp (-c * ‖z1.2‖) := by
      rw [← Real.exp_add]; ring_nf
    have h1 := hgz z1
    rw [he] at h1
    calc g z1 * (C * (1 + ‖z1.2‖)) ≤ (C * (Real.exp (-c * ‖z1.1‖) * Real.exp (-c * ‖z1.2‖))) *
          (C * (1 + ‖z1.2‖)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (C * Real.exp (-c * ‖z1.1‖)) * (C * ((1 + ‖z1.2‖) * Real.exp (-c * ‖z1.2‖))) := by ring
  have hXV : ∫⁻ z1 : Phase, ENNReal.ofReal (g z1) * ENNReal.ofReal (C * (1 + ‖z1.2‖)) ≤
      (∫⁻ x : Pos, ENNReal.ofReal (C * Real.exp (-c * ‖x‖))) *
        ∫⁻ v : Pos, ENNReal.ofReal (C * ((1 + ‖v‖) * Real.exp (-c * ‖v‖))) := by
    calc ∫⁻ z1 : Phase, ENNReal.ofReal (g z1) * ENNReal.ofReal (C * (1 + ‖z1.2‖))
        ≤ ∫⁻ z1 : Phase, ENNReal.ofReal (C * Real.exp (-c * ‖z1.1‖)) *
            ENNReal.ofReal (C * ((1 + ‖z1.2‖) * Real.exp (-c * ‖z1.2‖))) := lintegral_mono hpt
      _ = _ := by
          rw [Measure.volume_eq_prod]
          exact lintegral_prod_mul (f := fun x : Pos => ENNReal.ofReal (C * Real.exp (-c * ‖x‖)))
            (g := fun v : Pos => ENNReal.ofReal (C * ((1 + ‖v‖) * Real.exp (-c * ‖v‖))))
            (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable
            (Measurable.ennreal_ofReal (by fun_prop)).aemeasurable
  have hAE : AEMeasurable (fun a : Phase × Phase => ENNReal.ofReal (g a.1) * ENNReal.ofReal (g a.2) *
      ENNReal.ofReal ((1 + ‖a.1.2‖ + ‖a.2.2‖) * (if ‖a.1.1 - a.2.1‖ ≤ 3 * r then 1 else 0)))
      (volume.prod volume) := (hF.mul hΦ).aemeasurable
  rw [lintegral_prod _ hAE]
  have hmeasZ : Measurable (fun z1 : Phase => ENNReal.ofReal (g z1) * ENNReal.ofReal (C * (1 + ‖z1.2‖))) :=
    hd.mul (Measurable.ennreal_ofReal (by fun_prop))
  calc ∫⁻ z1 : Phase, ∫⁻ z2 : Phase, ENNReal.ofReal (g z1) * ENNReal.ofReal (g z2) *
          ENNReal.ofReal ((1 + ‖z1.2‖ + ‖z2.2‖) * (if ‖z1.1 - z2.1‖ ≤ 3 * r then 1 else 0))
      ≤ ∫⁻ z1 : Phase, (ENNReal.ofReal 27 * ENNReal.ofReal (r ^ 3) *
          volume (Metric.closedBall (0 : Pos) 1) *
          ((∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖) * Real.exp (-c * ‖v‖))))) *
          (ENNReal.ofReal (g z1) * ENNReal.ofReal (C * (1 + ‖z1.2‖))) :=
          lintegral_mono fun z1 => (hinner z1).trans (le_of_eq (by ring))
    _ = (ENNReal.ofReal 27 * ENNReal.ofReal (r ^ 3) * volume (Metric.closedBall (0 : Pos) 1) *
          ((∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖) * Real.exp (-c * ‖v‖))))) *
          ∫⁻ z1 : Phase, ENNReal.ofReal (g z1) * ENNReal.ofReal (C * (1 + ‖z1.2‖)) :=
          lintegral_const_mul _ hmeasZ
    _ ≤ (ENNReal.ofReal 27 * ENNReal.ofReal (r ^ 3) * volume (Metric.closedBall (0 : Pos) 1) *
          ((∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖) * Real.exp (-c * ‖v‖))))) *
          ((∫⁻ x : Pos, ENNReal.ofReal (C * Real.exp (-c * ‖x‖))) *
            ∫⁻ v : Pos, ENNReal.ofReal (C * ((1 + ‖v‖) * Real.exp (-c * ‖v‖)))) := by
          gcongr
    _ = _ := by ring

/-- The weighted pair mass of the reference law at a padded time: `≤ C r³` with a constant `M`
depending only on `Cf, cf` (not on `f`, `τ`, `r`). -/
theorem tw_weight (T pad Cf cf : ℝ) : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f →
    ∀ τ ∈ paddedWindow T pad, ∀ r : ℝ, 0 ≤ r →
      ∫⁻ p, ENNReal.ofReal ((1 + ‖p.1.2‖ + ‖p.2.2‖) * (if ‖p.1.1 - p.2.1‖ ≤ 3 * r then 1 else 0))
        ∂((RepulsiveChaos.markLaw f τ).prod (RepulsiveChaos.markLaw f τ)) ≤ ENNReal.ofReal (r ^ 3) * M := by
  by_cases hpos : 0 < Cf ∧ 0 < cf
  · obtain ⟨hC, hc⟩ := hpos
    have hA2 : (∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖) * Real.exp (-cf * ‖v‖))) ≠ ⊤ :=
      ((tw_vel_integrable cf hc).lintegral_lt_top).ne
    have hAx : (∫⁻ x : Pos, ENNReal.ofReal (Cf * Real.exp (-cf * ‖x‖))) ≠ ⊤ :=
      (((ChaosF.BarrierProofs.pb_exp_integrable hc).const_mul Cf).lintegral_lt_top).ne
    have hAv : (∫⁻ v : Pos, ENNReal.ofReal (Cf * ((1 + ‖v‖) * Real.exp (-cf * ‖v‖)))) ≠ ⊤ :=
      (((tw_vel_integrable cf hc).const_mul Cf).lintegral_lt_top).ne
    refine ⟨ENNReal.ofReal 27 * volume (Metric.closedBall (0 : Pos) 1) *
      ((∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖) * Real.exp (-cf * ‖v‖))) *
        ((∫⁻ x : Pos, ENNReal.ofReal (Cf * Real.exp (-cf * ‖x‖))) *
          ∫⁻ v : Pos, ENNReal.ofReal (Cf * ((1 + ‖v‖) * Real.exp (-cf * ‖v‖))))), ?_, ?_⟩
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne)
        (ENNReal.mul_ne_top hA2 (ENNReal.mul_ne_top hAx hAv))
    · intro f hf τ hτ r hr
      have hcont : Continuous (fun z : Phase => f τ z) :=
        hf.smooth.continuousOn.comp_continuous (f := fun z : Phase => (τ, z)) (by fun_prop)
          (fun z => ⟨hτ, Set.mem_univ _⟩)
      have hgz : ∀ z : Phase, f τ z ≤ Cf * Real.exp (-cf * (‖z.1‖ + ‖z.2‖)) := by
        intro z
        have h := hf.density_derivatives τ hτ z 0 (Nat.zero_le _)
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (hf.positive τ hτ z)] at h
        exact h
      have key := tw_core Cf cf r hc hC.le hr (fun z => f τ z) hcont.measurable
        (fun z => (hf.positive τ hτ z).le) hgz
      exact key
  · exact ⟨0, by simp, fun f hf => absurd ⟨hf.C_pos, hf.c_pos⟩ hpos⟩

end ChaosF.Proofs
