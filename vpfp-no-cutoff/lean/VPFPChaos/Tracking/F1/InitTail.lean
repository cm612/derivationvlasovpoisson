module

public import VPFPChaos.Tracking.F1.InitFacts
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Block F1: spatial tail of the initial marginal

For a density bound `ρ(x) ≤ Cρ (1+|x|²)^{-m/2}` with `m > 3`, the spatial marginal of the
initial measure has tail `≤ Cρ 3 V R^{3-m}/(m - 3)` outside the ball of radius `R`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- Pointwise comparison `(1+r²)^{-m/2} ≤ r^{-m}` for `r > 0`. -/
private lemma trkF1_profile_le_rpow_neg (m : ℝ) (hm : 3 < m) {r : ℝ} (hr : 0 < r) :
    (1 + r ^ 2) ^ (-(m / 2)) ≤ r ^ (-m) := by
  have hz : -(m / 2) ≤ 0 := by linarith
  have h1 : (1 + r ^ 2) ^ (-(m / 2)) ≤ (r ^ 2) ^ (-(m / 2)) :=
    Real.rpow_le_rpow_of_nonpos (pow_pos hr 2) (by nlinarith) hz
  have h2 : (r ^ 2) ^ (-(m / 2)) = r ^ (-m) := by
    have hbase : (0 : ℝ) ≤ r := hr.le
    have hsq : r ^ (2 : ℝ) = r ^ 2 := Real.rpow_two r
    rw [← hsq, ← Real.rpow_mul hbase]
    congr 1
    ring
  exact h1.trans (le_of_eq h2)

/-- The tail volume integral of the decay profile outside a ball of radius `R ≥ 1`. -/
theorem trkF1_tail_volume_le (m R : ℝ) (hm : 3 < m) (hR : 1 ≤ R) :
    (∫⁻ y : Pos, ENNReal.ofReal
        ((if R < ‖y‖ then (1 + ‖y‖ ^ 2) ^ (-(m / 2)) else 0)) ∂volume)
      ≤ ENNReal.ofReal (3 * volume.real (Metric.ball (0 : Pos) 1)
          * (R ^ (3 - m) / (m - 3))) := by
  classical
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let φ : ℝ → ℝ := fun r => if R < r then (1 + r ^ 2) ^ (-(m / 2)) else 0
  have hφm : Measurable φ := by
    unfold φ
    refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
    have hbase : Continuous (fun r : ℝ => 1 + r ^ 2) := by fun_prop
    have hpow : Continuous (fun r : ℝ => (1 + r ^ 2) ^ (m / 2)) :=
      (Real.continuous_rpow_const (q := m / 2) (by linarith : (0 : ℝ) ≤ m / 2)).comp hbase
    have hinv : Continuous (fun r : ℝ => ((1 + r ^ 2) ^ (m / 2))⁻¹) :=
      hpow.inv₀ fun r => by positivity
    have heq : (fun r : ℝ => (1 + r ^ 2) ^ (-(m / 2))) =
        fun r : ℝ => ((1 + r ^ 2) ^ (m / 2))⁻¹ := by
      funext r
      rw [Real.rpow_neg (by positivity)]
    rw [heq]
    exact hinv.measurable
  have hφnn : ∀ r : ℝ, 0 ≤ φ r := by
    intro r
    unfold φ
    split_ifs
    · exact Real.rpow_nonneg (by positivity) _
    · norm_num
  have hInt : IntegrableOn (fun r : ℝ => r ^ 2 * φ r) (Ioi (0 : ℝ)) volume := by
    have hzero : IntegrableOn (fun r : ℝ => r ^ 2 * φ r) (Ioc (0 : ℝ) R) volume := by
      have hz : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioc (0 : ℝ) R) volume :=
        integrable_zero _ _ _
      refine MeasureTheory.IntegrableOn.congr_fun
        (μ := volume) (s := Ioc (0 : ℝ) R)
        (f := fun _ : ℝ => (0 : ℝ)) (g := fun r : ℝ => r ^ 2 * φ r) ?_ ?_ measurableSet_Ioc
      · exact hz
      · intro r hr
        have hnot : ¬ R < r := not_lt.mpr hr.2
        simp [φ, hnot]
    have hpos : IntegrableOn (fun r : ℝ => r ^ 2 * φ r) (Ioi R) volume := by
      have hpowint : IntegrableOn (fun r : ℝ => r ^ (2 - m)) (Ioi R) volume :=
        integrableOn_Ioi_rpow_of_lt (by linarith) hRpos
      have hmeas : AEStronglyMeasurable (fun r : ℝ => r ^ 2 * φ r)
          (volume.restrict (Ioi R)) := by
        have hm : Measurable (fun r : ℝ => r ^ 2 * φ r) :=
          (measurable_id.pow_const 2).mul hφm
        exact hm.aestronglyMeasurable
      refine Integrable.mono' hpowint hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hrpos : 0 < r := hRpos.trans hr
      have hrR : R < r := hr
      have hφeq : φ r = (1 + r ^ 2) ^ (-(m / 2)) := by
        simp [φ, hrR]
      rw [hφeq, Real.norm_eq_abs]
      have hterm_nonneg : 0 ≤ r ^ 2 * (1 + r ^ 2) ^ (-(m / 2)) :=
        mul_nonneg (sq_nonneg r) (Real.rpow_nonneg (by positivity) _)
      rw [abs_of_nonneg hterm_nonneg]
      have hle := trkF1_profile_le_rpow_neg m hm hrpos
      calc r ^ 2 * (1 + r ^ 2) ^ (-(m / 2))
          ≤ r ^ 2 * r ^ (-m) := mul_le_mul_of_nonneg_left hle (sq_nonneg r)
        _ = r ^ (2 - m) := by
            rw [← Real.rpow_natCast r 2, ← Real.rpow_add hrpos]
            ring_nf
    have hunion : Ioc (0 : ℝ) R ∪ Ioi R = Ioi (0 : ℝ) :=
      Set.Ioc_union_Ioi_eq_Ioi hRpos.le
    rw [← hunion]
    exact hzero.union hpos
  have hrad := trkF1_radial_lintegral φ hφm hφnn hInt
  have hfun : (fun y : Pos => ENNReal.ofReal
        ((if R < ‖y‖ then (1 + ‖y‖ ^ 2) ^ (-(m / 2)) else 0)))
      = fun y : Pos => ENNReal.ofReal (φ ‖y‖) := by
    funext y
    rfl
  rw [hfun, hrad]
  have hV3 : 0 ≤ 3 * volume.real (Metric.ball (0 : Pos) 1) := by
    have := ENNReal.toReal_nonneg (a := (volume : Measure Pos) (Metric.ball (0 : Pos) 1)); positivity
  have hinner : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * φ r))
      ≤ ENNReal.ofReal (R ^ (3 - m) / (m - 3)) := by
    let f : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (r ^ 2 * φ r)
    let g : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (r ^ (2 - m))
    have hcmp : (∫⁻ r in Ioi (0 : ℝ), f r) ≤ ∫⁻ r in Ioi R, g r := by
      rw [← lintegral_indicator measurableSet_Ioi (f := f),
        ← lintegral_indicator measurableSet_Ioi (f := g)]
      refine lintegral_mono fun r => ?_
      by_cases hr : r ∈ Ioi (0 : ℝ)
      · have hfr : f r ≤ g r := by
          by_cases hrR : R < r
          · have hrpos : 0 < r := lt_trans hRpos hrR
            have hφeq : φ r = (1 + r ^ 2) ^ (-(m / 2)) := by simp [φ, hrR]
            dsimp [f, g]
            rw [hφeq]
            refine ENNReal.ofReal_le_ofReal ?_
            have hle := trkF1_profile_le_rpow_neg m hm hrpos
            calc r ^ 2 * (1 + r ^ 2) ^ (-(m / 2))
                ≤ r ^ 2 * r ^ (-m) := mul_le_mul_of_nonneg_left hle (sq_nonneg r)
              _ = r ^ (2 - m) := by
                  rw [← Real.rpow_natCast r 2, ← Real.rpow_add hrpos]
                  ring_nf
          · have hnot : ¬ R < r := hrR
            dsimp [f, g]
            simp [φ, hnot]
        by_cases hrR : r ∈ Ioi R
        · simp only [Set.indicator_of_mem hr, Set.indicator_of_mem hrR]
          exact hfr
        · have hnot : ¬ R < r := hrR
          have hfzero : f r = 0 := by
            dsimp [f]
            simp [φ, hnot]
          simp [Set.indicator_of_mem hr, Set.indicator_of_notMem hrR, hfzero]
      · simp only [Set.indicator_of_notMem hr]
        exact bot_le
    refine hcmp.trans (le_of_eq ?_)
    have hpowint : IntegrableOn (fun r : ℝ => r ^ (2 - m)) (Ioi R) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hRpos
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi R)] fun r : ℝ => r ^ (2 - m) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact Real.rpow_nonneg (le_of_lt (hRpos.trans hr)) _
    rw [← ofReal_integral_eq_lintegral_ofReal hpowint hnn]
    congr 1
    rw [integral_Ioi_rpow_of_lt (by linarith) hRpos]
    have hne : (2 - m) + 1 = 3 - m := by ring
    rw [hne]
    have hne' : (3 - m) ≠ 0 := by linarith
    field_simp [hne']
    ring
  calc ENNReal.ofReal (3 * volume.real (Metric.ball (0 : Pos) 1)) *
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * φ r))
      ≤ ENNReal.ofReal (3 * volume.real (Metric.ball (0 : Pos) 1)) *
          ENNReal.ofReal (R ^ (3 - m) / (m - 3)) :=
        mul_le_mul_of_nonneg_left hinner bot_le
    _ = ENNReal.ofReal (3 * volume.real (Metric.ball (0 : Pos) 1)
          * (R ^ (3 - m) / (m - 3))) := by
        rw [← ENNReal.ofReal_mul hV3]


/-- Spatial tail bound for the initial marginal from a bounded density majorant. -/
theorem trkF1_spatial_tail_le {fIn : Phase → ℝ} (hfm : Measurable fIn)
    [IsProbabilityMeasure (marginalX (initialMeasure fIn))]
    {Cρ m : ℝ} (hCρ : 0 ≤ Cρ) (hm : 3 < m)
    (hρ : ∀ x : Pos, trkF1_rho fIn x ≤
      ENNReal.ofReal (Cρ * (1 + ‖x‖ ^ 2) ^ (-(m / 2))))
    {R : ℝ} (hR : 2 ≤ R) :
    (marginalX (initialMeasure fIn)) {x : Pos | R ≤ ‖x‖}
      ≤ ENNReal.ofReal (Cρ * (3 * volume.real (Metric.ball (0 : Pos) 1)
          * ((R / 2) ^ (3 - m) / (m - 3)))) := by
  classical
  let R0 : ℝ := R / 2
  have hR0 : 1 ≤ R0 := by dsimp [R0]; linarith
  have hR0pos : 0 < R0 := lt_of_lt_of_le zero_lt_one hR0
  let T : Set Pos := {x : Pos | R0 < ‖x‖}
  have hTmeas : MeasurableSet T :=
    measurableSet_lt measurable_const measurable_norm
  have hsub : {x : Pos | R ≤ ‖x‖} ⊆ T := by
    intro x hx
    dsimp [T, R0]
    linarith [show (R : ℝ) ≤ ‖x‖ from hx]
  have htail := trkF1_tail_volume_le m R0 hm hR0
  have hstep1 : (marginalX (initialMeasure fIn)) T
      = ∫⁻ x in T, trkF1_rho fIn x ∂volume := by
    rw [trkF1_marginalX_eq fIn hfm, withDensity_apply _ hTmeas]
  have hstep2 : (∫⁻ x in T, trkF1_rho fIn x ∂volume)
      ≤ ENNReal.ofReal Cρ * ∫⁻ x in T,
          ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-(m / 2))) ∂volume := by
    have hρm : Measurable (trkF1_rho fIn) := trkF1_rho_measurable hfm
    calc (∫⁻ x in T, trkF1_rho fIn x ∂volume)
        ≤ ∫⁻ x in T, ENNReal.ofReal (Cρ * (1 + ‖x‖ ^ 2) ^ (-(m / 2))) ∂volume :=
          setLIntegral_mono (ENNReal.measurable_ofReal.comp
            (measurable_const.mul ((measurable_const.add
              (measurable_norm.pow_const 2)).pow_const _))) (fun x _ => hρ x)
      _ = ∫⁻ x in T, ENNReal.ofReal Cρ *
            ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-(m / 2))) ∂volume := by
          refine lintegral_congr_ae ?_
          filter_upwards with x
          rw [ENNReal.ofReal_mul hCρ]
      _ = ENNReal.ofReal Cρ * ∫⁻ x in T,
            ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-(m / 2))) ∂volume := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hstep3 : (∫⁻ x in T, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-(m / 2))) ∂volume)
      ≤ ∫⁻ x : Pos, ENNReal.ofReal
          ((if R0 < ‖x‖ then (1 + ‖x‖ ^ 2) ^ (-(m / 2)) else 0)) ∂volume := by
    rw [← lintegral_indicator hTmeas (f := fun x : Pos =>
      ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-(m / 2))))]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ T
    · have hx' : R0 < ‖x‖ := hx
      simp [Set.indicator_of_mem hx, hx']
    · simp [Set.indicator_of_notMem hx]
  have hstep4 : ENNReal.ofReal Cρ *
        (∫⁻ x : Pos, ENNReal.ofReal
          ((if R0 < ‖x‖ then (1 + ‖x‖ ^ 2) ^ (-(m / 2)) else 0)) ∂volume)
      ≤ ENNReal.ofReal (Cρ * (3 * volume.real (Metric.ball (0 : Pos) 1)
          * ((R / 2) ^ (3 - m) / (m - 3)))) := by
    have hV3 : 0 ≤ 3 * volume.real (Metric.ball (0 : Pos) 1) := by
      have := ENNReal.toReal_nonneg (a := (volume : Measure Pos) (Metric.ball (0 : Pos) 1))
      positivity
    refine (mul_le_mul_of_nonneg_left htail bot_le).trans ?_
    rw [← ENNReal.ofReal_mul hCρ]
  calc (marginalX (initialMeasure fIn)) {x : Pos | R ≤ ‖x‖}
      ≤ (marginalX (initialMeasure fIn)) T := measure_mono hsub
    _ = ∫⁻ x in T, trkF1_rho fIn x ∂volume := hstep1
    _ ≤ ENNReal.ofReal Cρ * ∫⁻ x in T,
          ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-(m / 2))) ∂volume := hstep2
    _ ≤ ENNReal.ofReal Cρ * ∫⁻ x : Pos, ENNReal.ofReal
          ((if R0 < ‖x‖ then (1 + ‖x‖ ^ 2) ^ (-(m / 2)) else 0)) ∂volume :=
        mul_le_mul_of_nonneg_left hstep3 bot_le
    _ ≤ ENNReal.ofReal (Cρ * (3 * volume.real (Metric.ball (0 : Pos) 1)
          * ((R / 2) ^ (3 - m) / (m - 3)))) := hstep4

end VPFPChaos.Tracking.F1
