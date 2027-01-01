module

public import VPFPChaos.Tracking.A4.GaussMeasure
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A4 U2 Gaussian inputs: cubic-kernel bounds for the Gaussian density

For the normalised Gaussian density `g_σ(x) = (2πσ²)^{-3/2} exp(-|x|²/(2σ²))` on
`Pos = ℝ³`, this file proves the cubic-kernel integral bound
`∫ (a + |y - x|)^{-3} g_σ(x) dx ≤ C σ^{-3} log(e + σ / a)`, with an explicit
constant `C`.  This is the analytic estimate used when a Gaussian spread of width
`σ` dominates the kernel scale `a`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory ProbabilityTheory Set Metric Filter
open scoped NNReal ENNReal RealInnerProductSpace

/-- Radial ball estimate with split radius `R`:
`∫_{|z| ≤ R} (a + |z|)^{-3} dz ≤ 4π log(e + R / a)`. -/
lemma trkA4_radial_ball_bound_radius (a : ℝ) (ha : 0 < a) {R : ℝ} (hR : 0 < R) :
    ∫ z in ball (0 : Pos) R, (a + ‖z‖) ^ (-(3 : ℝ)) ≤
      4 * Real.pi * Real.log (Real.exp 1 + R / a) := by
  let F : ℝ → ℝ := fun y => if y < R then (a + y) ^ (-(3 : ℝ)) else 0
  have hrad : ∀ z : Pos, F ‖z‖ = (ball (0 : Pos) R).indicator
      (fun z : Pos => (a + ‖z‖) ^ (-(3 : ℝ))) z := by
    intro z
    by_cases hz : z ∈ ball (0 : Pos) R
    · have hzn : ‖z‖ < R := by simpa [mem_ball, dist_zero_right] using hz
      rw [Set.indicator_of_mem hz]
      simp [F, hzn]
    · have hzn : ¬ ‖z‖ < R := by simpa [mem_ball, dist_zero_right] using hz
      rw [Set.indicator_of_notMem hz]
      simp [F, hzn]
  have hball_eq : (∫ z in ball (0 : Pos) R, (a + ‖z‖) ^ (-(3 : ℝ))) =
      ∫ z : Pos, F ‖z‖ := by
    rw [← integral_indicator measurableSet_ball]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => (hrad z).symm)
  rw [hball_eq, integral_fun_norm_addHaar (μ := (volume : Measure Pos)) F]
  have hdim : Module.finrank ℝ Pos = 3 := finrank_euclideanSpace_fin
  rw [hdim]
  have hvol : volume.real (ball (0 : Pos) 1) = Real.pi * 4 / 3 := trkA4_volume_real_ball
  rw [hvol]
  have hinner_eq : (∫ y in Set.Ioi (0 : ℝ), y ^ (3 - 1) • F y) =
      ∫ y in Set.Ioo (0 : ℝ) R, y ^ (2 : ℕ) * (a + y) ^ (-(3 : ℝ)) := by
    have h3 : (3 - 1 : ℕ) = 2 := by norm_num
    rw [h3]
    let G : ℝ → ℝ := fun y => y ^ (2 : ℕ) * (a + y) ^ (-(3 : ℝ))
    have h1 : ∀ y ∈ Set.Ioi (0 : ℝ),
        y ^ (2 : ℕ) • F y = (Set.Ioo (0 : ℝ) R).indicator G y := by
      intro y hy
      have hy0 : 0 < y := hy
      by_cases h : y < R
      · have hyI : y ∈ Set.Ioo (0 : ℝ) R := ⟨hy0, h⟩
        rw [show F y = (a + y) ^ (-(3 : ℝ)) by simp [F, h],
          Set.indicator_of_mem hyI, smul_eq_mul]
      · have hyI : y ∉ Set.Ioo (0 : ℝ) R := fun hh => h hh.2
        rw [show F y = 0 by simp [F, h], smul_zero, Set.indicator_of_notMem hyI]
    rw [show (∫ y in Set.Ioi (0 : ℝ), y ^ (2 : ℕ) • F y) =
        ∫ y in Set.Ioi (0 : ℝ), (Set.Ioo (0 : ℝ) R).indicator G y from
      setIntegral_congr_fun measurableSet_Ioi h1]
    have hind : Set.indicator (Set.Ioi (0 : ℝ)) ((Set.Ioo (0 : ℝ) R).indicator G) =
        (Set.Ioo (0 : ℝ) R).indicator G := by
      funext y
      by_cases hy : y ∈ Set.Ioo (0 : ℝ) R
      · have hy' : y ∈ Set.Ioi (0 : ℝ) := hy.1
        simp [Set.indicator, hy, hy']
      · simp [Set.indicator, hy]
    rw [← integral_indicator measurableSet_Ioi, hind,
      integral_indicator measurableSet_Ioo]
  rw [hinner_eq]
  set I : ℝ := ∫ y in Set.Ioo (0 : ℝ) R, y ^ (2 : ℕ) * (a + y) ^ (-(3 : ℝ))
  rw [nsmul_eq_mul, smul_eq_mul]
  have h3cast : (↑(3 : ℕ) : ℝ) = 3 := by norm_num
  rw [h3cast]
  have hscalar : (3 : ℝ) * (Real.pi * 4 / 3 * I) = 4 * Real.pi * I := by ring
  rw [hscalar]
  have hpi4 : 0 ≤ 4 * Real.pi := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hpi4
  have hI_eq_int : I = ∫ y in (0 : ℝ)..R, y ^ (2 : ℕ) * (a + y) ^ (-(3 : ℝ)) := by
    rw [intervalIntegral.integral_of_le hR.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hcont_left : ContinuousOn (fun y : ℝ => y ^ (2 : ℕ) * (a + y) ^ (-(3 : ℝ)))
      (Icc (0 : ℝ) R) := by
    have hden : ∀ y ∈ Icc (0 : ℝ) R, a + y ≠ 0 := by
      intro y hy; exact ne_of_gt (by linarith [ha, hy.1])
    have hpos : ContinuousOn (fun y : ℝ => a + y) (Icc (0 : ℝ) R) := by fun_prop
    have hpow : ContinuousOn (fun y : ℝ => (a + y) ^ (-(3 : ℝ))) (Icc (0 : ℝ) R) :=
      hpos.rpow_const (fun y hy => Or.inl (hden y hy))
    exact (continuousOn_id.pow 2).mul hpow
  have hcont_right : ContinuousOn (fun y : ℝ => (a + y)⁻¹) (Icc (0 : ℝ) R) := by
    have hpos : ContinuousOn (fun y : ℝ => a + y) (Icc (0 : ℝ) R) := by fun_prop
    exact hpos.inv₀ (fun y hy => ne_of_gt (by linarith [ha, hy.1]))
  have hint_left : IntervalIntegrable (fun y : ℝ => y ^ (2 : ℕ) * (a + y) ^ (-(3 : ℝ)))
      volume 0 R := hcont_left.intervalIntegrable_of_Icc hR.le
  have hint_right : IntervalIntegrable (fun y : ℝ => (a + y)⁻¹) volume 0 R :=
    hcont_right.intervalIntegrable_of_Icc hR.le
  have hpoint_le : ∀ y ∈ Icc (0 : ℝ) R,
      y ^ (2 : ℕ) * (a + y) ^ (-(3 : ℝ)) ≤ (a + y)⁻¹ := by
    intro y hy
    have hpos : 0 < a + y := by linarith [ha, hy.1]
    have hsq : y ^ 2 ≤ (a + y) ^ 2 := by nlinarith [ha, hy.1, sq_nonneg (a + y - y)]
    have hcube : 0 < (a + y) ^ 3 := by positivity
    calc y ^ (2 : ℕ) * (a + y) ^ (-(3 : ℝ))
        = y ^ 2 * ((a + y) ^ 3)⁻¹ := by simp [Real.rpow_neg hpos.le]
      _ ≤ (a + y) ^ 2 * ((a + y) ^ 3)⁻¹ :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = (a + y)⁻¹ := by field_simp [hpos.ne']
  have hmono := intervalIntegral.integral_mono_on hR.le hint_left hint_right hpoint_le
  have hrecip : ∫ y in (0 : ℝ)..R, (a + y)⁻¹ = Real.log (a + R) - Real.log a := by
    have hderiv : ∀ y ∈ uIcc (0 : ℝ) R,
        HasDerivAt (fun y : ℝ => Real.log (a + y)) (a + y)⁻¹ y := by
      intro y hy
      have hy0 : 0 ≤ y := by
        rw [uIcc_of_le hR.le] at hy; linarith [hy.1]
      have hpos : 0 < a + y := by linarith [ha]
      have hlin : HasDerivAt (fun y : ℝ => a + y) 1 y := by
        simpa using (hasDerivAt_id y).const_add a
      have hlog := (Real.hasDerivAt_log hpos.ne').comp y hlin
      simpa [Function.comp_def, one_div] using hlog
    have hcont : ContinuousOn (fun y : ℝ => (a + y)⁻¹) (uIcc (0 : ℝ) R) := by
      rw [uIcc_of_le hR.le]; exact hcont_right
    have hint : IntervalIntegrable (fun y : ℝ => (a + y)⁻¹) volume 0 R := hcont.intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp
  calc I = ∫ y in (0 : ℝ)..R, y ^ (2 : ℕ) * (a + y) ^ (-(3 : ℝ)) := hI_eq_int
    _ ≤ ∫ y in (0 : ℝ)..R, (a + y)⁻¹ := hmono
    _ = Real.log (a + R) - Real.log a := hrecip
    _ = Real.log ((a + R) / a) := by rw [Real.log_div (by linarith [ha, hR]) ha.ne']
    _ = Real.log (1 + R / a) := by congr 1; field_simp [ha.ne']
    _ ≤ Real.log (Real.exp 1 + R / a) := by
        apply Real.log_le_log
        · have : 0 < R / a := by positivity
          linarith [Real.exp_pos 1]
        · have hexp1 : (1 : ℝ) ≤ Real.exp 1 := by simp
          linarith

/-- Translation invariance of the ball integral of `(a+|y-x|)^{-3}` at radius `R`. -/
lemma trkA4_ball_shift_radius (a : ℝ) (y : Pos) {R : ℝ} (_hR : 0 < R) :
    ∫ x in ball y R, (a + ‖y - x‖) ^ (-(3 : ℝ)) =
      ∫ z in ball (0 : Pos) R, (a + ‖z‖) ^ (-(3 : ℝ)) := by
  let G : Pos → ℝ := fun z => (ball (0 : Pos) R).indicator
    (fun z : Pos => (a + ‖z‖) ^ (-(3 : ℝ))) z
  have hind : (fun x : Pos => (ball y R).indicator (fun x : Pos => (a + ‖y - x‖) ^ (-(3 : ℝ))) x) =
      fun x : Pos => G (y - x) := by
    funext x
    by_cases hx : x ∈ ball y R
    · have hzx : y - x ∈ ball (0 : Pos) R := by
        rw [mem_ball, dist_zero_right]
        have hx' : ‖x - y‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
        simpa [norm_sub_rev] using hx'
      rw [Set.indicator_of_mem hx]
      change (a + ‖y - x‖) ^ (-(3 : ℝ)) = G (y - x)
      rw [show G (y - x) = (a + ‖y - x‖) ^ (-(3 : ℝ)) by
        simp only [G, Set.indicator_of_mem hzx]]
    · have hzx : y - x ∉ ball (0 : Pos) R := by
        intro h
        apply hx
        rw [mem_ball, dist_eq_norm] at h ⊢
        simpa [norm_sub_rev] using h
      rw [Set.indicator_of_notMem hx]
      change (0 : ℝ) = G (y - x)
      rw [show G (y - x) = 0 by simp only [G, Set.indicator_of_notMem hzx]]
  rw [← integral_indicator measurableSet_ball]
  change ∫ x : Pos, (ball y R).indicator
    (fun x : Pos => (a + ‖y - x‖) ^ (-(3 : ℝ))) x = _
  rw [hind, integral_sub_left_eq_self (μ := (volume : Measure Pos)) G y,
    integral_indicator measurableSet_ball]

/-- General cubic-kernel integral bound for a probability density on `Pos` dominated by
`C₀ / σ³`: the total mass is at most `1`. -/
lemma trkA4_lintegral_density_cubic_le {σ : ℝ} (hσ : 0 < σ)
    (a : ℝ) (ha : 0 < a) (y : Pos) (ρ : Pos → ℝ)
    (hρm : Measurable ρ) (_hρnn : ∀ x, 0 ≤ ρ x) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hρb : ∀ x, ρ x ≤ C₀ / σ ^ 3)
    (hmass : ∫⁻ x : Pos, ENNReal.ofReal (ρ x) ∂volume ≤ 1) :
    (∫⁻ x : Pos,
        ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ)) * ρ x)) ≤
      ENNReal.ofReal (((4 * Real.pi * C₀ + 1) *
        Real.log (Real.exp 1 + σ / a)) / σ ^ 3) := by
  let L : ℝ := Real.log (Real.exp 1 + σ / a)
  have hL1 : 1 ≤ L := by
    have harg : Real.exp 1 ≤ Real.exp 1 + σ / a := by
      have : 0 < σ / a := by positivity
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 + σ / a) := Real.log_le_log (Real.exp_pos 1) harg
  have hL0 : 0 ≤ L := by linarith
  let F : Pos → ℝ≥0∞ := fun x =>
    ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ)) * ρ x)
  have hcont_k : Continuous (fun x : Pos => (a + ‖y - x‖) ^ (-(3 : ℝ))) := by
    have hnorm : Continuous (fun x : Pos => a + ‖y - x‖) :=
      continuous_const.add (continuous_norm.comp (continuous_const.sub continuous_id))
    exact hnorm.rpow_const (fun x => Or.inl (ne_of_gt (by
      have := norm_nonneg (y - x); linarith)))
  have hFmeas : Measurable F :=
    ENNReal.measurable_ofReal.comp (hcont_k.measurable.mul hρm)
  have hsplit : (∫⁻ x : Pos, F x ∂volume) =
      (∫⁻ x in ball y σ, F x ∂volume) + (∫⁻ x in (ball y σ)ᶜ, F x ∂volume) :=
    (lintegral_add_compl F measurableSet_ball).symm
  -- inner ball
  let H : Pos → ℝ≥0∞ := fun x =>
    ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ)) * (C₀ / σ ^ 3))
  have hF_le_H : ∀ x ∈ ball y σ, F x ≤ H x := by
    intro x _
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : 0 ≤ (a + ‖y - x‖) ^ (-(3 : ℝ)) :=
      Real.rpow_nonneg (by linarith [norm_nonneg (y - x)]) _
    exact mul_le_mul_of_nonneg_left (hρb x) hpow
  have hHmeas : Measurable H :=
    ENNReal.measurable_ofReal.comp
      ((hcont_k.mul continuous_const).measurable)
  have hinner_le_H : (∫⁻ x in ball y σ, F x ∂volume) ≤
      ∫⁻ x in ball y σ, H x ∂volume := setLIntegral_mono hHmeas hF_le_H
  have hCρnn : 0 ≤ C₀ / σ ^ 3 := by positivity
  have hH_eq : ∀ x : Pos, H x =
      ENNReal.ofReal (C₀ / σ ^ 3) *
        ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ))) := by
    intro x
    have hpow : 0 ≤ (a + ‖y - x‖) ^ (-(3 : ℝ)) :=
      Real.rpow_nonneg (by linarith [norm_nonneg (y - x)]) _
    change ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ)) * (C₀ / σ ^ 3)) =
      ENNReal.ofReal (C₀ / σ ^ 3) * ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ)))
    rw [show (a + ‖y - x‖) ^ (-(3 : ℝ)) * (C₀ / σ ^ 3) =
      (C₀ / σ ^ 3) * (a + ‖y - x‖) ^ (-(3 : ℝ)) by ring,
      ENNReal.ofReal_mul hCρnn]
  have hHmeas2 : Measurable (fun x : Pos =>
      ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ)))) :=
    ENNReal.measurable_ofReal.comp hcont_k.measurable
  have hH_int : (∫⁻ x in ball y σ, H x ∂volume) =
      ENNReal.ofReal (C₀ / σ ^ 3) *
        (∫⁻ x in ball y σ, ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ))) ∂volume) := by
    have hcongr : (∫⁻ x in ball y σ, H x ∂volume) =
        ∫⁻ x in ball y σ, ENNReal.ofReal (C₀ / σ ^ 3) *
          ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ))) ∂volume := by
      apply setLIntegral_congr_fun measurableSet_ball
      intro x _; exact hH_eq x
    rw [hcongr, lintegral_const_mul _ hHmeas2]
  have hrad_int : Integrable (fun x : Pos => (a + ‖y - x‖) ^ (-(3 : ℝ)))
      (volume.restrict (ball y σ)) := by
    have hcomp : IsCompact (closedBall y σ) := isCompact_closedBall y σ
    exact (hcont_k.continuousOn.integrableOn_compact hcomp).mono_set
      Metric.ball_subset_closedBall
  have hH_ofReal : (∫⁻ x in ball y σ,
      ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ))) ∂volume) =
      ENNReal.ofReal (∫ x in ball y σ, (a + ‖y - x‖) ^ (-(3 : ℝ)) ∂volume) := by
    symm
    exact ofReal_integral_eq_lintegral_ofReal hrad_int
      (Filter.Eventually.of_forall fun x => Real.rpow_nonneg
        (by linarith [norm_nonneg (y - x)]) _)
  have hrad_bound : (∫ x in ball y σ, (a + ‖y - x‖) ^ (-(3 : ℝ)) ∂volume) ≤
      4 * Real.pi * L := by
    rw [trkA4_ball_shift_radius a y hσ]
    exact trkA4_radial_ball_bound_radius a ha hσ
  have hinner_final : (∫⁻ x in ball y σ, F x ∂volume) ≤
      ENNReal.ofReal (4 * Real.pi * (C₀ / σ ^ 3) * L) := by
    refine hinner_le_H.trans (hH_int ▸ ?_)
    rw [hH_ofReal]
    calc ENNReal.ofReal (C₀ / σ ^ 3) * ENNReal.ofReal
          (∫ x in ball y σ, (a + ‖y - x‖) ^ (-(3 : ℝ)) ∂volume)
        ≤ ENNReal.ofReal (C₀ / σ ^ 3) * ENNReal.ofReal (4 * Real.pi * L) := by gcongr
      _ = ENNReal.ofReal (4 * Real.pi * (C₀ / σ ^ 3) * L) := by
          rw [← ENNReal.ofReal_mul hCρnn]; congr 1; ring
  -- outer part
  have hF_le_outer : ∀ x ∈ (ball y σ)ᶜ, F x ≤
      ENNReal.ofReal ((a + σ) ^ (-(3 : ℝ))) * ENNReal.ofReal (ρ x) := by
    intro x hx
    have hx' : σ ≤ ‖y - x‖ := by
      rw [norm_sub_rev]
      exact le_of_not_gt (by simpa [mem_ball, dist_eq_norm] using hx)
    have hbase : a + σ ≤ a + ‖y - x‖ := by linarith
    have hbase_pos : 0 < a + σ := by positivity
    have hpow_le : (a + ‖y - x‖) ^ (-(3 : ℝ)) ≤ (a + σ) ^ (-(3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hbase_pos hbase (by norm_num)
    have hpow_nn : 0 ≤ (a + ‖y - x‖) ^ (-(3 : ℝ)) :=
      Real.rpow_nonneg (by linarith [norm_nonneg (y - x)]) _
    calc ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ)) * ρ x)
        = ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ))) *
            ENNReal.ofReal (ρ x) := by
            rw [ENNReal.ofReal_mul hpow_nn]
      _ ≤ ENNReal.ofReal ((a + σ) ^ (-(3 : ℝ))) *
            ENNReal.ofReal (ρ x) := by
            gcongr
  have hρ_meas : Measurable (fun x : Pos => ENNReal.ofReal (ρ x)) :=
    ENNReal.measurable_ofReal.comp hρm
  have houter_le : (∫⁻ x in (ball y σ)ᶜ, F x ∂volume) ≤
      ENNReal.ofReal ((a + σ) ^ (-(3 : ℝ))) *
        ∫⁻ x in (ball y σ)ᶜ, ENNReal.ofReal (ρ x) ∂volume := by
    have hKmeas : Measurable (fun _ : Pos => ENNReal.ofReal ((a + σ) ^ (-(3 : ℝ)))) :=
      measurable_const
    calc (∫⁻ x in (ball y σ)ᶜ, F x ∂volume)
        ≤ ∫⁻ x in (ball y σ)ᶜ,
            ENNReal.ofReal ((a + σ) ^ (-(3 : ℝ))) *
              ENNReal.ofReal (ρ x) ∂volume := by
          refine setLIntegral_mono (hKmeas.mul hρ_meas) ?_
          intro x hx; exact hF_le_outer x hx
      _ = ENNReal.ofReal ((a + σ) ^ (-(3 : ℝ))) *
            ∫⁻ x in (ball y σ)ᶜ, ENNReal.ofReal (ρ x) ∂volume :=
          lintegral_const_mul _ hρ_meas
  have houter_mass : (∫⁻ x in (ball y σ)ᶜ,
      ENNReal.ofReal (ρ x) ∂volume) ≤ 1 := by
    calc (∫⁻ x in (ball y σ)ᶜ, ENNReal.ofReal (ρ x) ∂volume)
        ≤ ∫⁻ x : Pos, ENNReal.ofReal (ρ x) ∂volume := by
          rw [← lintegral_indicator measurableSet_ball.compl]
          exact lintegral_mono (fun x => by
            by_cases hx : x ∈ (ball y σ)ᶜ <;> simp [Set.indicator, hx])
      _ ≤ 1 := hmass
  have houter_final : (∫⁻ x in (ball y σ)ᶜ, F x ∂volume) ≤
      ENNReal.ofReal ((a + σ) ^ (-(3 : ℝ))) := by
    calc (∫⁻ x in (ball y σ)ᶜ, F x ∂volume)
        ≤ ENNReal.ofReal ((a + σ) ^ (-(3 : ℝ))) *
            ∫⁻ x in (ball y σ)ᶜ, ENNReal.ofReal (ρ x) ∂volume := houter_le
      _ ≤ ENNReal.ofReal ((a + σ) ^ (-(3 : ℝ))) * 1 := by gcongr
      _ = ENNReal.ofReal ((a + σ) ^ (-(3 : ℝ))) := by rw [mul_one]
  have houter_le_l : ENNReal.ofReal ((a + σ) ^ (-(3 : ℝ))) ≤
      ENNReal.ofReal ((1 / σ ^ 3) * L) := by
    have h1 : (a + σ) ^ (-(3 : ℝ)) ≤ σ ^ (-(3 : ℝ)) := by
      have hbase : σ ≤ a + σ := by linarith
      exact Real.rpow_le_rpow_of_nonpos hσ hbase (by norm_num)
    have h2 : σ ^ (-(3 : ℝ)) = 1 / σ ^ 3 := by
      rw [Real.rpow_neg hσ.le]; norm_num [one_div]
    have h3 : 1 / σ ^ 3 ≤ (1 / σ ^ 3) * L := by
      refine le_mul_of_one_le_right (by positivity) hL1
    exact ENNReal.ofReal_le_ofReal (by
      calc (a + σ) ^ (-(3 : ℝ)) ≤ σ ^ (-(3 : ℝ)) := h1
        _ = 1 / σ ^ 3 := h2
        _ ≤ (1 / σ ^ 3) * L := h3)
  have hsum_bound : (∫⁻ x : Pos, F x ∂volume) ≤
      ENNReal.ofReal (4 * Real.pi * (C₀ / σ ^ 3) * L) +
        ENNReal.ofReal ((1 / σ ^ 3) * L) := by
    rw [hsplit]
    exact add_le_add hinner_final (houter_final.trans houter_le_l)
  have hcombine : ENNReal.ofReal (4 * Real.pi * (C₀ / σ ^ 3) * L) +
      ENNReal.ofReal ((1 / σ ^ 3) * L) ≤
      ENNReal.ofReal (((4 * Real.pi * C₀ + 1) * L) / σ ^ 3) := by
    have h1nn : 0 ≤ 4 * Real.pi * (C₀ / σ ^ 3) * L := by positivity
    have h2nn : 0 ≤ (1 / σ ^ 3) * L := by positivity
    rw [← ENNReal.ofReal_add h1nn h2nn]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    apply le_of_eq
    ring
  calc (∫⁻ x : Pos, F x ∂volume)
      ≤ ENNReal.ofReal (((4 * Real.pi * C₀ + 1) * L) / σ ^ 3) :=
        hsum_bound.trans hcombine
    _ = ENNReal.ofReal (((4 * Real.pi * C₀ + 1) *
          Real.log (Real.exp 1 + σ / a)) / σ ^ 3) := rfl

/-- Cubic-kernel integral against the normalised Gaussian density:
`∫ (a + |y - x|)^{-3} g_σ(x) dx ≤ C σ^{-3} log(e + σ / a)` with an explicit `C`. -/
lemma trkA4_lintegral_gaussDensity_cubic_le {σ : ℝ} (hσ : 0 < σ)
    (a : ℝ) (ha : 0 < a) (y : Pos) :
    (∫⁻ x : Pos,
        ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ)) * trkA4_gaussDensity σ x)) ≤
      ENNReal.ofReal (((4 * Real.pi + 1) *
        Real.log (Real.exp 1 + σ / a)) / σ ^ 3) := by
  have hdens_nn : ∀ x : Pos, 0 ≤ trkA4_gaussDensity σ x := trkA4_gaussDensity_nonneg hσ
  have hρm : Measurable (trkA4_gaussDensity σ) :=
    (trkA4_gaussDensity_continuous σ).measurable
  have hgm : trkA4_gaussNorm σ ≤ 1 / σ ^ 3 := by
    unfold trkA4_gaussNorm
    have hle : σ ^ 2 ≤ 2 * Real.pi * σ ^ 2 := by
      have hpi : (1 : ℝ) ≤ 2 * Real.pi := by
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        linarith
      nlinarith [sq_nonneg σ]
    have hbase_pos : 0 < σ ^ 2 := by positivity
    have hrp := Real.rpow_le_rpow_of_nonpos hbase_pos hle (by norm_num : (-(3 / 2 : ℝ)) ≤ 0)
    have hpow : (σ ^ 2) ^ (-(3 / 2 : ℝ)) = 1 / σ ^ 3 := by
      rw [Real.rpow_neg (sq_nonneg σ)]
      have h32 : (σ ^ 2) ^ (3 / 2 : ℝ) = σ ^ 3 := by
        rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) * 3 by norm_num,
          Real.rpow_mul (sq_nonneg σ)]
        have hsqrt : (σ ^ 2) ^ (1 / 2 : ℝ) = σ := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hσ.le]
        rw [hsqrt, ← Real.rpow_natCast]
        norm_num
      rw [h32, one_div]
    simpa [hpow] using hrp
  have hρb : ∀ x : Pos, trkA4_gaussDensity σ x ≤ 1 / σ ^ 3 := by
    intro x
    unfold trkA4_gaussDensity trkA4_gaussExp
    have hexp_le : Real.exp (-(1 / (2 * σ ^ 2)) * ‖x‖ ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hpos : 0 ≤ 1 / (2 * σ ^ 2) := by positivity
      nlinarith [sq_nonneg ‖x‖]
    calc trkA4_gaussNorm σ * Real.exp (-(1 / (2 * σ ^ 2)) * ‖x‖ ^ 2)
        ≤ trkA4_gaussNorm σ * 1 :=
          mul_le_mul_of_nonneg_left hexp_le (trkA4_gaussNorm_pos hσ).le
      _ = trkA4_gaussNorm σ := mul_one _
      _ ≤ 1 / σ ^ 3 := hgm
  have hmass : (∫⁻ x : Pos, ENNReal.ofReal (trkA4_gaussDensity σ x) ∂volume) ≤ 1 := by
    rw [trkA4_lintegral_gaussDensity_eq_one hσ]
  have h := trkA4_lintegral_density_cubic_le hσ a ha y (trkA4_gaussDensity σ)
    hρm hdens_nn (C₀ := 1) (by norm_num) hρb hmass
  simpa using h
