module

public import VPFPChaos.Tracking.A2.Near2Part1

/-!
# A2: uniform strong `L^p` estimates near `p = 2` from weak `(1,1)` and strong `L^3`

Second split piece; split copy of the verified near-`L²` argument (original
`.ultramath/smyc7z2n7/m2/A2Near2Interp.lean`), divided into modules of at most 450
lines.  The interpolation uses the uniform strong `L^3` endpoint obtained by duality
from the `p = 3 / 2` endpoint, so the layer-cake denominator `3 - p` stays bounded
away from zero on `3 / 2 ≤ p < 2`.
-/

@[expose] public section

noncomputable section

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise

namespace VPFPChaos.Tracking.A2

open VPFPChaos.Tracking.Interface

/-- Layer-cake Marcinkiewicz interpolation bound between weak `(1,1)` and strong `L^3`.
The denominator at the upper endpoint is `3 - p`, which stays bounded away from zero
for `3/2 ≤ p < 2`. -/
theorem trkA2_interp_lintegral_bound_q3
    (T : (Pos → Pos) → (Pos → Pos)) {A₁ C : ℝ} (hA₁ : 0 ≤ A₁) (hC : 0 ≤ C)
    (hweak : trkA2_WeakType11 T A₁)
    (hL3 : ∀ Q : Pos → Pos, Measurable Q →
      trkA2_lp 3 (T Q) ≤ ENNReal.ofReal C * trkA2_lp 3 Q)
    (hlin : ∀ F G : Pos → Pos, Measurable F → Measurable G →
      Integrable (fun z : Pos => ‖F z‖ ^ 2) (volume : Measure Pos) →
      Integrable (fun z : Pos => ‖G z‖ ^ 2) (volume : Measure Pos) →
      T (F + G) = T F + T G)
    (hmeas : ∀ G : Pos → Pos, Measurable G →
      Integrable (fun z : Pos => ‖G z‖ ^ 2) (volume : Measure Pos) →
      AEMeasurable (fun y : Pos => ‖T G y‖) (volume : Measure Pos))
    {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {Q : Pos → Pos} (hQm : Measurable Q)
    (hQ2 : Integrable (fun z : Pos => ‖Q z‖ ^ 2) (volume : Measure Pos)) :
    ∫⁻ y : Pos, ENNReal.ofReal (‖T Q y‖ ^ p) ≤
      ENNReal.ofReal (p * (2 * A₁ / (p - 1) + 8 * C ^ 3 / (3 - p))) *
        ∫⁻ z : Pos, ENNReal.ofReal (‖Q z‖ ^ p) := by
  have hp0 : 0 < p := by linarith
  have hp3 : p < 3 := by linarith
  have hTQnorm : AEMeasurable (fun y : Pos => ‖T Q y‖) (volume : Measure Pos) :=
    hmeas Q hQm hQ2
  have hlayer := MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul
    (μ := (volume : Measure Pos)) (f := fun y : Pos => ‖T Q y‖)
    (Filter.Eventually.of_forall fun y => norm_nonneg _) hTQnorm hp0
  let Fhi : ℝ → Pos → ℝ≥0∞ := fun t z =>
    ENNReal.ofReal p * ENNReal.ofReal (2 * A₁ / t) * ENNReal.ofReal (t ^ (p - 1)) *
      (if t < ‖Q z‖ then ENNReal.ofReal ‖Q z‖ else 0)
  let Flo : ℝ → Pos → ℝ≥0∞ := fun t z =>
    ENNReal.ofReal p * ENNReal.ofReal (8 * C ^ 3 / t ^ 3) * ENNReal.ofReal (t ^ (p - 1)) *
      (if ‖Q z‖ ≤ t then ENNReal.ofReal (‖Q z‖ ^ (3 : ℝ)) else 0)
  have hQzp : Measurable (fun q : ℝ × Pos => ‖Q q.2‖) :=
    (hQm.comp measurable_snd).norm
  have hFhi_meas : Measurable (Function.uncurry Fhi) := by
    have hSet : MeasurableSet {q : ℝ × Pos | q.1 < ‖Q q.2‖} :=
      measurableSet_lt measurable_fst hQzp
    have hExpr : Measurable (fun q : ℝ × Pos =>
        ENNReal.ofReal p * ENNReal.ofReal (2 * A₁ / q.1) *
          ENNReal.ofReal (q.1 ^ (p - 1)) *
          (if q.1 < ‖Q q.2‖ then ENNReal.ofReal ‖Q q.2‖ else 0)) := by
      exact (((measurable_const.ennreal_ofReal.mul
        ((measurable_const.div measurable_fst).ennreal_ofReal)).mul
        (measurable_fst.pow_const (p - 1)).ennreal_ofReal).mul
        (Measurable.ite hSet hQzp.ennreal_ofReal measurable_const))
    have hEq : Function.uncurry Fhi = fun q : ℝ × Pos =>
        ENNReal.ofReal p * ENNReal.ofReal (2 * A₁ / q.1) *
          ENNReal.ofReal (q.1 ^ (p - 1)) *
          (if q.1 < ‖Q q.2‖ then ENNReal.ofReal ‖Q q.2‖ else 0) := by
      funext q; rfl
    rw [hEq]; exact hExpr
  have hFlo_meas : Measurable (Function.uncurry Flo) := by
    have hSet : MeasurableSet {q : ℝ × Pos | ‖Q q.2‖ ≤ q.1} :=
      measurableSet_le hQzp measurable_fst
    have hQzCube : Measurable (fun q : ℝ × Pos => ENNReal.ofReal (‖Q q.2‖ ^ (3 : ℝ))) :=
      (hQzp.pow_const (3 : ℝ)).ennreal_ofReal
    have hExpr : Measurable (fun q : ℝ × Pos =>
        ENNReal.ofReal p * ENNReal.ofReal (8 * C ^ 3 / q.1 ^ 3) *
          ENNReal.ofReal (q.1 ^ (p - 1)) *
          (if ‖Q q.2‖ ≤ q.1 then ENNReal.ofReal (‖Q q.2‖ ^ (3 : ℝ)) else 0)) := by
      exact (((measurable_const.ennreal_ofReal.mul
        ((measurable_const.div (measurable_fst.pow_const (3 : ℕ))).ennreal_ofReal)).mul
        (measurable_fst.pow_const (p - 1)).ennreal_ofReal).mul
        (Measurable.ite hSet hQzCube measurable_const))
    have hEq : Function.uncurry Flo = fun q : ℝ × Pos =>
        ENNReal.ofReal p * ENNReal.ofReal (8 * C ^ 3 / q.1 ^ 3) *
          ENNReal.ofReal (q.1 ^ (p - 1)) *
          (if ‖Q q.2‖ ≤ q.1 then ENNReal.ofReal (‖Q q.2‖ ^ (3 : ℝ)) else 0) := by
      funext q; rfl
    rw [hEq]; exact hExpr
  let Ghi : ℝ → ℝ≥0∞ := fun t => ∫⁻ z : Pos, Fhi t z
  let Glo : ℝ → ℝ≥0∞ := fun t => ∫⁻ z : Pos, Flo t z
  have hGhi_meas : Measurable Ghi :=
    Measurable.lintegral_prod_right (ν := (volume : Measure Pos)) hFhi_meas
  have hGlo_meas : Measurable Glo :=
    Measurable.lintegral_prod_right (ν := (volume : Measure Pos)) hFlo_meas
  have hQp_meas : Measurable (fun z : Pos => ENNReal.ofReal (‖Q z‖ ^ p)) :=
    ((hQm.norm).pow_const p).ennreal_ofReal
  have hGhi_eq : ∀ t ∈ Ioi (0 : ℝ),
      Ghi t = ENNReal.ofReal p * (ENNReal.ofReal (2 * A₁ / t) *
        (∫⁻ z in {z : Pos | t < ‖Q z‖}, ENNReal.ofReal ‖Q z‖)) *
        ENNReal.ofReal (t ^ (p - 1)) := by
    intro t ht
    have hSet : MeasurableSet {z : Pos | t < ‖Q z‖} :=
      measurableSet_lt measurable_const (continuous_norm.measurable.comp hQm)
    have hInd : Measurable ({z : Pos | t < ‖Q z‖}.indicator
        (fun z : Pos => ENNReal.ofReal ‖Q z‖)) :=
      ((continuous_norm.measurable.comp hQm).ennreal_ofReal).indicator hSet
    have hEq : Fhi t = fun z : Pos =>
        (ENNReal.ofReal p * ENNReal.ofReal (2 * A₁ / t) *
            ENNReal.ofReal (t ^ (p - 1))) *
          ({z : Pos | t < ‖Q z‖}.indicator (fun z : Pos => ENNReal.ofReal ‖Q z‖) z) := by
      funext z
      simp only [Fhi]
      by_cases hz : t < ‖Q z‖ <;> simp [Set.indicator, hz]
    change (∫⁻ z : Pos, Fhi t z) = _
    rw [hEq, lintegral_const_mul _ hInd,
      lintegral_indicator hSet (fun z : Pos => ENNReal.ofReal ‖Q z‖)]
    ring
  have hGlo_eq : ∀ t ∈ Ioi (0 : ℝ),
      Glo t = ENNReal.ofReal p * (ENNReal.ofReal (8 * C ^ 3 / t ^ 3) *
        (∫⁻ z in {z : Pos | ‖Q z‖ ≤ t}, ENNReal.ofReal (‖Q z‖ ^ (3 : ℝ)))) *
        ENNReal.ofReal (t ^ (p - 1)) := by
    intro t ht
    have hSet : MeasurableSet {z : Pos | ‖Q z‖ ≤ t} :=
      measurableSet_le (continuous_norm.measurable.comp hQm) measurable_const
    have hFun : Measurable (fun z : Pos => ENNReal.ofReal (‖Q z‖ ^ (3 : ℝ))) :=
      ((continuous_norm.measurable.comp hQm).pow_const (3 : ℝ)).ennreal_ofReal
    have hInd : Measurable ({z : Pos | ‖Q z‖ ≤ t}.indicator
        (fun z : Pos => ENNReal.ofReal (‖Q z‖ ^ (3 : ℝ)))) :=
      hFun.indicator hSet
    have hEq : Flo t = fun z : Pos =>
        (ENNReal.ofReal p * ENNReal.ofReal (8 * C ^ 3 / t ^ 3) *
            ENNReal.ofReal (t ^ (p - 1))) *
          ({z : Pos | ‖Q z‖ ≤ t}.indicator
            (fun z : Pos => ENNReal.ofReal (‖Q z‖ ^ (3 : ℝ))) z) := by
      funext z
      simp only [Flo]
      by_cases hz : ‖Q z‖ ≤ t <;> simp [Set.indicator, hz]
    change (∫⁻ z : Pos, Flo t z) = _
    rw [hEq, lintegral_const_mul _ hInd,
      lintegral_indicator hSet (fun z : Pos => ENNReal.ofReal (‖Q z‖ ^ (3 : ℝ)))]
    ring
  have hGhi_int : ∫⁻ t in Ioi (0 : ℝ), Ghi t =
      ENNReal.ofReal (p * (2 * A₁ / (p - 1))) *
        ∫⁻ z : Pos, ENNReal.ofReal (‖Q z‖ ^ p) := by
    calc ∫⁻ t in Ioi (0 : ℝ), Ghi t
        = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ z : Pos, Fhi t z := rfl
      _ = ∫⁻ z : Pos, ∫⁻ t in Ioi (0 : ℝ), Fhi t z :=
            trkA2_setLIntegral_lintegral_swap hFhi_meas
      _ = ∫⁻ z : Pos, ENNReal.ofReal (p * (2 * A₁ / (p - 1))) *
            ENNReal.ofReal (‖Q z‖ ^ p) := by
            refine lintegral_congr fun z => ?_
            exact trkA2_lintegral_head_level A₁ hA₁ p hp1 ‖Q z‖ (norm_nonneg _)
      _ = ENNReal.ofReal (p * (2 * A₁ / (p - 1))) *
            ∫⁻ z : Pos, ENNReal.ofReal (‖Q z‖ ^ p) := by
            rw [lintegral_const_mul _ hQp_meas]
  have hGlo_int : ∫⁻ t in Ioi (0 : ℝ), Glo t =
      ENNReal.ofReal (p * (8 * C ^ 3 / (3 - p))) *
        ∫⁻ z : Pos, ENNReal.ofReal (‖Q z‖ ^ p) := by
    calc ∫⁻ t in Ioi (0 : ℝ), Glo t
        = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ z : Pos, Flo t z := rfl
      _ = ∫⁻ z : Pos, ∫⁻ t in Ioi (0 : ℝ), Flo t z :=
            trkA2_setLIntegral_lintegral_swap hFlo_meas
      _ = ∫⁻ z : Pos, ENNReal.ofReal (p * (8 * C ^ 3 / (3 - p))) *
            ENNReal.ofReal (‖Q z‖ ^ p) := by
            refine lintegral_congr fun z => ?_
            exact trkA2_lintegral_low_level_q3 C hC p hp1 hp2 ‖Q z‖ (norm_nonneg _)
      _ = ENNReal.ofReal (p * (8 * C ^ 3 / (3 - p))) *
            ∫⁻ z : Pos, ENNReal.ofReal (‖Q z‖ ^ p) := by
            rw [lintegral_const_mul _ hQp_meas]
  have hvol_meas : Measurable (fun t : ℝ => volume {y : Pos | t < ‖T Q y‖}) := by
    have hanti : Antitone (fun t : ℝ => volume {y : Pos | t < ‖T Q y‖}) := by
      intro s t hst
      exact measure_mono (fun y hy => lt_of_le_of_lt hst hy)
    exact hanti.measurable
  have hc_meas : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (p - 1))) :=
    (measurable_id.pow_const (p - 1)).ennreal_ofReal
  have hstep1 : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal p *
        (volume {y : Pos | t < ‖T Q y‖} * ENNReal.ofReal (t ^ (p - 1))) =
      ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
        volume {y : Pos | t < ‖T Q y‖} * ENNReal.ofReal (t ^ (p - 1)) := by
    exact lintegral_const_mul (μ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ)))
      (ENNReal.ofReal p) (hvol_meas.mul hc_meas)
  have hpoint_le : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ))),
      ENNReal.ofReal p *
          (volume {y : Pos | t < ‖T Q y‖} * ENNReal.ofReal (t ^ (p - 1))) ≤
        Ghi t + Glo t := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have hdist := trkA2_interp_meas_bound_q3 T hC hweak hL3 hlin hmeas hQm hQ2 ht
    rw [hGhi_eq t ht, hGlo_eq t ht]
    have hmul : ENNReal.ofReal p *
          (volume {y : Pos | t < ‖T Q y‖} * ENNReal.ofReal (t ^ (p - 1))) ≤
        ENNReal.ofReal p *
          ((ENNReal.ofReal (2 * A₁ / t) *
              (∫⁻ z in {z : Pos | t < ‖Q z‖}, ENNReal.ofReal ‖Q z‖) +
            ENNReal.ofReal (8 * C ^ 3 / t ^ 3) *
              (∫⁻ z in {z : Pos | ‖Q z‖ ≤ t},
                ENNReal.ofReal (‖Q z‖ ^ (3 : ℝ)))) *
            ENNReal.ofReal (t ^ (p - 1))) := by
      gcongr
    refine hmul.trans_eq ?_
    ring
  have hstep_le : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal p *
        (volume {y : Pos | t < ‖T Q y‖} * ENNReal.ofReal (t ^ (p - 1))) ≤
      ∫⁻ t in Ioi (0 : ℝ), (Ghi t + Glo t) :=
    lintegral_mono_ae hpoint_le
  have hsplit := lintegral_add_left
    (μ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ)))
    (f := Ghi) (g := Glo) hGhi_meas
  have hc1 : 0 ≤ p * (2 * A₁ / (p - 1)) := by positivity
  have hc2 : 0 ≤ p * (8 * C ^ 3 / (3 - p)) := by
    have h3p : 0 < 3 - p := by linarith
    have hC3 : 0 ≤ C ^ 3 := pow_nonneg hC 3
    positivity
  calc ∫⁻ y : Pos, ENNReal.ofReal (‖T Q y‖ ^ p)
      = ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
          volume {y : Pos | t < ‖T Q y‖} * ENNReal.ofReal (t ^ (p - 1)) := hlayer
    _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal p *
          (volume {y : Pos | t < ‖T Q y‖} * ENNReal.ofReal (t ^ (p - 1))) := hstep1.symm
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), (Ghi t + Glo t) := hstep_le
    _ = (∫⁻ t in Ioi (0 : ℝ), Ghi t) + (∫⁻ t in Ioi (0 : ℝ), Glo t) := hsplit
    _ = (ENNReal.ofReal (p * (2 * A₁ / (p - 1))) *
          (∫⁻ z : Pos, ENNReal.ofReal (‖Q z‖ ^ p))) +
        (ENNReal.ofReal (p * (8 * C ^ 3 / (3 - p))) *
          (∫⁻ z : Pos, ENNReal.ofReal (‖Q z‖ ^ p))) := by
        rw [hGhi_int, hGlo_int]
    _ = (ENNReal.ofReal (p * (2 * A₁ / (p - 1))) +
            ENNReal.ofReal (p * (8 * C ^ 3 / (3 - p)))) *
          (∫⁻ z : Pos, ENNReal.ofReal (‖Q z‖ ^ p)) := by
        rw [add_mul]
    _ = ENNReal.ofReal (p * (2 * A₁ / (p - 1) + 8 * C ^ 3 / (3 - p))) *
          (∫⁻ z : Pos, ENNReal.ofReal (‖Q z‖ ^ p)) := by
        have hcs : p * (2 * A₁ / (p - 1)) + p * (8 * C ^ 3 / (3 - p)) =
            p * (2 * A₁ / (p - 1) + 8 * C ^ 3 / (3 - p)) := by ring
        rw [← hcs, ENNReal.ofReal_add hc1 hc2]


end VPFPChaos.Tracking.A2
