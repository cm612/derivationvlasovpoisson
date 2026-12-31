module

public import VPFPChaos.Tracking.A1.RadialBasic
public import VPFPChaos.Tracking.A1.Spherical
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Block A1: radial densities and the Newton potential formula

For a continuous radial probability density `ρ` supported in the closed ball of
radius `R`, this file proves the spherical formula for its Newton potential
`∫ ρ(y) |x - y|⁻¹ dy` and the mass formula `∫ ρ = 4π ∫ r² ρ(r) dr`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A1

open CoulombCutoff MeasureTheory Set Real
open scoped NNReal ENNReal

/-- A continuous, nonnegative, radial probability density supported in the closed
ball of radius `R`. -/
structure trkA1_RadialDensity (ρ : Pos → ℝ) (R : ℝ) : Prop where
  nonneg_R : 0 ≤ R
  continuous : Continuous ρ
  nonneg : ∀ x : Pos, 0 ≤ ρ x
  radial : ∃ f : ℝ → ℝ, ∀ x : Pos, ρ x = f ‖x‖
  support : ∀ x : Pos, ρ x ≠ 0 → ‖x‖ ≤ R
  mass : ∫ x : Pos, ρ x = 1

namespace trkA1_RadialDensity

variable {ρ : Pos → ℝ} {R : ℝ}

/-- A radial density is even. -/
lemma neg (h : trkA1_RadialDensity ρ R) (x : Pos) : ρ (-x) = ρ x := by
  obtain ⟨f, hf⟩ := h.radial
  rw [hf, hf, norm_neg]

/-- The radial profile of a density equals the density at its norm. -/
lemma prof_eq (h : trkA1_RadialDensity ρ R) (x : Pos) : ρ x = trkA1_prof ρ ‖x‖ :=
  trkA1_prof_radial h.radial x

/-- The radial profile vanishes beyond the support radius. -/
lemma prof_eq_zero (h : trkA1_RadialDensity ρ R) {s : ℝ} (hs : R < s) :
    trkA1_prof ρ s = 0 :=
  trkA1_prof_eq_zero_of_lt h.support hs

/-- The profile is continuous. -/
lemma prof_continuous (h : trkA1_RadialDensity ρ R) : Continuous (trkA1_prof ρ) :=
  trkA1_prof_continuous h.continuous

/-- The profile is nonnegative. -/
lemma prof_nonneg (h : trkA1_RadialDensity ρ R) (s : ℝ) : 0 ≤ trkA1_prof ρ s :=
  trkA1_prof_nonneg h.nonneg s

/-- The density has compact support. -/
lemma hasCompactSupport (h : trkA1_RadialDensity ρ R) : HasCompactSupport ρ := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Pos) R) fun x hx => ?_
  by_contra hne
  exact hx (by simpa [Metric.mem_closedBall, dist_eq_norm] using h.support x hne)

/-- The density is integrable. -/
lemma integrable (h : trkA1_RadialDensity ρ R) : Integrable ρ :=
  h.continuous.integrable_of_hasCompactSupport h.hasCompactSupport

/-- The real volume of the unit ball of `ℝ³` is `4π/3`. -/
lemma trkA1_volume_real_ball_one :
    (volume : Measure Pos).real (Metric.ball (0 : Pos) 1) = 4 * Real.pi / 3 := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow]
  rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1)]
  rw [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ Real.pi * 4 / 3)]
  norm_num
  ring

/-- The mass of a radial density is `4π ∫ r² ρ(r) dr`. -/
lemma mass_eq_radial (h : trkA1_RadialDensity ρ R) :
    ∫ x : Pos, ρ x =
      4 * Real.pi * ∫ s in Ioi (0 : ℝ), s ^ 2 * trkA1_prof ρ s := by
  calc ∫ x : Pos, ρ x = ∫ x : Pos, trkA1_prof ρ ‖x‖ :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => h.prof_eq x)
    _ = Module.finrank ℝ Pos • (volume : Measure Pos).real (Metric.ball (0 : Pos) 1) •
          ∫ s in Ioi (0 : ℝ), s ^ (Module.finrank ℝ Pos - 1) • trkA1_prof ρ s :=
        MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure Pos)) (trkA1_prof ρ)
    _ = 4 * Real.pi * ∫ s in Ioi (0 : ℝ), s ^ 2 * trkA1_prof ρ s := by
        rw [finrank_euclideanSpace_fin, trkA1_volume_real_ball_one]
        norm_num [smul_eq_mul]
        ring

/-- The mass is also the interval integral over `[0, R]`. -/
lemma mass_eq_radial_interval (h : trkA1_RadialDensity ρ R) :
    ∫ x : Pos, ρ x =
      4 * Real.pi * ∫ s in (0 : ℝ)..R, s ^ 2 * trkA1_prof ρ s := by
  rw [h.mass_eq_radial, trkA1_integral_Ioi_eq_interval h.nonneg_R
    (fun s hs => by
      rw [h.prof_eq_zero hs, mul_zero])]

end trkA1_RadialDensity

/-- The Newton potential integral is invariant under a linear isometry. -/
lemma trkA1_potential_isometry {ρ : Pos → ℝ}
    (hrad : ∃ f : ℝ → ℝ, ∀ x : Pos, ρ x = f ‖x‖)
    (Q : Pos ≃ₗᵢ[ℝ] Pos) (x : Pos) :
    ∫ y : Pos, ρ y * ‖Q x - y‖⁻¹ = ∫ y : Pos, ρ y * ‖x - y‖⁻¹ := by
  have h := Q.measurePreserving.integral_comp Q.toMeasurableEquiv.measurableEmbedding
    (fun y : Pos => ρ y * ‖Q x - y‖⁻¹)
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change ρ (Q z) * ‖Q x - Q z‖⁻¹ = ρ z * ‖x - z‖⁻¹
  have hsub : Q x - Q z = Q (x - z) := by rw [map_sub]
  rw [hsub, Q.norm_map]
  have hρ : ρ (Q z) = ρ z := trkA1_radial_isometry hrad Q z
  rw [hρ]

/-- Rotating the evaluation point of the Newton potential. -/
lemma trkA1_potential_rotate {ρ : Pos → ℝ}
    (hrad : ∃ f : ℝ → ℝ, ∀ x : Pos, ρ x = f ‖x‖) {x : Pos} (hx : x ≠ 0) :
    ∫ y : Pos, ρ y * ‖x - y‖⁻¹ =
      ∫ y : Pos, ρ y * ‖‖x‖ • trkA1_e1 - y‖⁻¹ := by
  let u : Pos := ‖x‖⁻¹ • x
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu : ‖u‖ = 1 := by
    rw [show ‖u‖ = ‖‖x‖⁻¹ • x‖ from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hxpos.ne']
  obtain ⟨Q, hQ⟩ := trkA1_exists_isometry_map_unit hu trkA1_e1_norm
  have hQx : Q x = ‖x‖ • trkA1_e1 := by
    have hxsmul : x = ‖x‖ • u := by
      rw [show u = ‖x‖⁻¹ • x from rfl, smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
    calc Q x = Q (‖x‖ • u) := congrArg Q hxsmul
      _ = ‖x‖ • Q u := by rw [map_smul]
      _ = ‖x‖ • trkA1_e1 := by rw [hQ]
  rw [← hQx]
  exact (trkA1_potential_isometry hrad Q x).symm

/-- **Newton potential formula.** For a radial probability density `ρ` supported in the
ball of radius `R` and `x ≠ 0`,
`∫ ρ(y) |x - y|⁻¹ dy = 4π ∫₀ᴿ s² ρ(s) / max(|x|, s) ds`. -/
theorem trkA1_potential_radial {ρ : Pos → ℝ} {R : ℝ}
    (hρ : trkA1_RadialDensity ρ R) {x : Pos} (hx : x ≠ 0) :
    ∫ y : Pos, ρ y * ‖x - y‖⁻¹ =
      4 * Real.pi * ∫ s in (0 : ℝ)..R, s ^ 2 * trkA1_prof ρ s / max ‖x‖ s := by
  let r : ℝ := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hrot := trkA1_potential_rotate hρ.radial hx
  rw [hrot]
  let hfun : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (trkA1_prof ρ s)
  let F : ℝ → ℝ → ℝ≥0∞ := fun s t => ENNReal.ofReal ((Real.sqrt (trkA1_u r s t))⁻¹)
  have hh_meas : Measurable hfun :=
    ENNReal.measurable_ofReal.comp hρ.prof_continuous.measurable
  have hu_cont : Continuous fun p : ℝ × ℝ => trkA1_u r p.1 p.2 := by
    unfold trkA1_u
    fun_prop
  have hF_meas : Measurable fun p : ℝ × ℝ => F p.1 p.2 :=
    ENNReal.measurable_ofReal.comp ((Real.continuous_sqrt.comp hu_cont).measurable.inv)
  have hsphere := trkA1_lintegral_sphere (h := hfun) (F := F) hh_meas hF_meas
  have hlhs : (∫⁻ y : Pos, hfun ‖y‖ * F ‖y‖ (y 0 / ‖y‖)) =
      ∫⁻ y : Pos, ENNReal.ofReal (ρ y * ‖r • trkA1_e1 - y‖⁻¹) := by
    refine lintegral_congr fun y => ?_
    dsimp only [hfun, F]
    rw [← hρ.prof_eq y]
    rw [← ENNReal.ofReal_mul (hρ.nonneg y)]
    congr 1
    rw [← trkA1_norm_sub_smul_e1 r y]
  have hinner : ∀ s : ℝ, 0 < s →
      (∫⁻ t in Ioo (-1 : ℝ) 1, F s t) = ENNReal.ofReal (2 / max r s) := by
    intro s hs
    have hint : IntegrableOn (fun t : ℝ => (Real.sqrt (trkA1_u r s t))⁻¹) (Ioo (-1 : ℝ) 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
        (trkA1_angular_potential_integrable hr hs)
    have hnn : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 ≤ (Real.sqrt (trkA1_u r s t))⁻¹ := fun t _ =>
      inv_nonneg.mpr (Real.sqrt_nonneg _)
    rw [trkA1_lintegral_Ioo_ofReal_eq hint hnn]
    congr 1
    exact trkA1_angular_potential hr hs
  have houter : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) * hfun s *
        (∫⁻ t in Ioo (-1 : ℝ) 1, F s t)) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal
        (s ^ 2 * trkA1_prof ρ s * (2 / max r s)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs' : 0 < s := hs
    rw [hinner s hs']
    have hnn1 : 0 ≤ s ^ 2 := sq_nonneg s
    have hnn2 : 0 ≤ trkA1_prof ρ s := hρ.prof_nonneg s
    have hmax : 0 ≤ 2 / max r s := by positivity
    rw [← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul (mul_nonneg hnn1 hnn2)]
  have hGcont : ContinuousOn (fun s : ℝ => s ^ 2 * trkA1_prof ρ s * (2 / max r s))
      (Icc (0 : ℝ) R) := by
    have hmax_pos : ∀ s ∈ Icc (0 : ℝ) R, max r s ≠ 0 := by
      intro s hs
      exact ne_of_gt (lt_of_lt_of_le hr (le_max_left r s))
    have hcont : Continuous (fun s : ℝ => s ^ 2 * trkA1_prof ρ s * (2 / max r s)) := by
      refine Continuous.mul (Continuous.mul (continuous_pow 2) hρ.prof_continuous) ?_
      refine Continuous.div continuous_const (continuous_const.max continuous_id) ?_
      intro s
      exact ne_of_gt (lt_of_lt_of_le hr (le_max_left r s))
    exact hcont.continuousOn
  have hGzero : ∀ s : ℝ, R < s → s ^ 2 * trkA1_prof ρ s * (2 / max r s) = 0 := by
    intro s hs
    rw [hρ.prof_eq_zero hs, mul_zero, zero_mul]
  have hGnn : ∀ s : ℝ, 0 < s → 0 ≤ s ^ 2 * trkA1_prof ρ s * (2 / max r s) := by
    intro s hs
    have hmaxpos : 0 < max r s := lt_of_lt_of_le hr (le_max_left r s)
    have : 0 ≤ 2 / max r s := by positivity
    exact mul_nonneg (mul_nonneg (sq_nonneg s) (hρ.prof_nonneg s)) this
  have hOuterEq := trkA1_lintegral_Ioi_ofReal_eq (G := fun s : ℝ =>
    s ^ 2 * trkA1_prof ρ s * (2 / max r s)) hρ.nonneg_R hGcont hGzero hGnn
  have hRHSe : (ENNReal.ofReal (2 * Real.pi) *
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) * hfun s *
        (∫⁻ t in Ioo (-1 : ℝ) 1, F s t)) =
      ENNReal.ofReal (4 * Real.pi * ∫ s in (0 : ℝ)..R,
        s ^ 2 * trkA1_prof ρ s / max r s) := by
    rw [houter, hOuterEq]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)]
    congr 1
    have hcalc : (∫ s in (0 : ℝ)..R, s ^ 2 * trkA1_prof ρ s * (2 / max r s)) =
        2 * ∫ s in (0 : ℝ)..R, s ^ 2 * trkA1_prof ρ s / max r s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      ring
    rw [hcalc]
    ring
  change (∫ y : Pos, ρ y * ‖r • trkA1_e1 - y‖⁻¹) =
      4 * Real.pi * ∫ s in (0 : ℝ)..R, s ^ 2 * trkA1_prof ρ s / max r s
  have hmeas_f : AEStronglyMeasurable (fun y : Pos => ρ y * ‖r • trkA1_e1 - y‖⁻¹) volume := by
    have h1 : Measurable fun y : Pos => ρ y := hρ.continuous.measurable
    have h2 : Measurable fun y : Pos => ‖r • trkA1_e1 - y‖⁻¹ :=
      (continuous_norm.comp (continuous_const.sub continuous_id)).measurable.inv
    exact (h1.mul h2).aestronglyMeasurable
  have hfnn : 0 ≤ᵐ[volume] fun y : Pos => ρ y * ‖r • trkA1_e1 - y‖⁻¹ :=
    Filter.Eventually.of_forall fun y => mul_nonneg (hρ.nonneg y) (inv_nonneg.mpr (norm_nonneg _))
  have hlin : (∫⁻ y : Pos, ENNReal.ofReal (ρ y * ‖r • trkA1_e1 - y‖⁻¹)) =
      ENNReal.ofReal (4 * Real.pi * ∫ s in (0 : ℝ)..R,
        s ^ 2 * trkA1_prof ρ s / max r s) := by
    rw [← hlhs, hsphere, hRHSe]
  have hfin : (∫⁻ y : Pos, ENNReal.ofReal (ρ y * ‖r • trkA1_e1 - y‖⁻¹)) ≠ ⊤ := by
    rw [hlin]
    exact ENNReal.ofReal_ne_top
  have hint : Integrable (fun y : Pos => ρ y * ‖r • trkA1_e1 - y‖⁻¹) :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas_f hfnn).mp hfin
  have hof : ENNReal.ofReal (∫ y : Pos, ρ y * ‖r • trkA1_e1 - y‖⁻¹) =
      ∫⁻ y : Pos, ENNReal.ofReal (ρ y * ‖r • trkA1_e1 - y‖⁻¹) :=
    ofReal_integral_eq_lintegral_ofReal hint hfnn
  have hA : 0 ≤ ∫ y : Pos, ρ y * ‖r • trkA1_e1 - y‖⁻¹ :=
    integral_nonneg fun y => mul_nonneg (hρ.nonneg y) (inv_nonneg.mpr (norm_nonneg _))
  have hB : 0 ≤ 4 * Real.pi * ∫ s in (0 : ℝ)..R,
      s ^ 2 * trkA1_prof ρ s / max r s := by
    have hmaxpos : ∀ s ∈ Icc (0 : ℝ) R, 0 < max r s := fun s _ =>
      lt_of_lt_of_le hr (le_max_left r s)
    refine mul_nonneg (by positivity) ?_
    exact intervalIntegral.integral_nonneg hρ.nonneg_R fun s hs =>
      div_nonneg (mul_nonneg (sq_nonneg s) (hρ.prof_nonneg s))
        (le_of_lt (lt_of_lt_of_le hr (le_max_left r s)))
  have hEq : ENNReal.ofReal (∫ y : Pos, ρ y * ‖r • trkA1_e1 - y‖⁻¹) =
      ENNReal.ofReal (4 * Real.pi * ∫ s in (0 : ℝ)..R,
        s ^ 2 * trkA1_prof ρ s / max r s) := by
    rw [hof, hlin]
  exact (ENNReal.ofReal_eq_ofReal_iff hA hB).mp hEq

end VPFPChaos.Tracking.A1
