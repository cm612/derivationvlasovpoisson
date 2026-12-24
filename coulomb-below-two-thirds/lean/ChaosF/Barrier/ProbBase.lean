module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.Defs

/-! # Section 13, B4: per-label estimates for the launch law (shared by the exterior, cluster and pair events).

`pb_exp_integrable`: `v ↦ exp(-b|v|)` is integrable on `Pos` (comparison with `(1+|v|²)^{-2}`).
`pb_ball_le`: the launch law of `{|x - y| ≤ r} × Pos` is at most `K r³`, uniformly in the centre `y`.
`pb_speed_tail`: the launch law of `{|v| > w}` is at most `K exp(-c w / 2)`. -/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter
open scoped ENNReal

/-- `v ↦ exp(-b |v|)` is integrable on the phase-space factor `Pos`, for `b > 0`. -/
lemma pb_exp_integrable {b : ℝ} (hb : 0 < b) : Integrable (fun v : Pos => Real.exp (-b * ‖v‖)) volume := by
  have hI : Integrable (fun v : Pos => ((1 : ℝ) + ‖v‖ ^ 2) ^ (-(4 : ℝ) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (by rw [finrank_euclideanSpace_fin]; norm_num)
  refine Integrable.mono' (hI.const_mul (2 + 48 / b ^ 4)) ?_ ?_
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun v => ?_
    have ht : 0 ≤ b * ‖v‖ := mul_nonneg hb.le (norm_nonneg v)
    have hE1 : 1 ≤ Real.exp (b * ‖v‖) := Real.one_le_exp ht
    have hE4 : (b * ‖v‖) ^ 4 / ((4 : ℕ).factorial : ℝ) ≤ Real.exp (b * ‖v‖) :=
      Real.pow_div_factorial_le_exp (b * ‖v‖) ht 4
    have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hfac] at hE4
    have hrw : ((1 : ℝ) + ‖v‖ ^ 2) ^ (-(4 : ℝ) / 2) = ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ := by
      rw [show (-(4 : ℝ) / 2) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast]
    rw [hrw, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), show -b * ‖v‖ = -(b * ‖v‖) by ring,
      Real.exp_neg]
    set E := Real.exp (b * ‖v‖) with hEdef
    set t := ‖v‖ with htdef
    have hEpos : 0 < E := Real.exp_pos _
    have hQ : 0 < (1 + t ^ 2) ^ 2 := by positivity
    have hsq : 2 * t ^ 2 ≤ 1 + t ^ 4 := by nlinarith [sq_nonneg (t ^ 2 - 1)]
    have hb4 : 0 < b ^ 4 := by positivity
    have ht4 : t ^ 4 * b ^ 4 ≤ 24 * E := by nlinarith [hE4]
    have ht4' : 2 * t ^ 4 ≤ 48 / b ^ 4 * E := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hb4]; nlinarith [ht4]
    have key : (1 + t ^ 2) ^ 2 ≤ (2 + 48 / b ^ 4) * E := by nlinarith [hsq, ht4', hE1]
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hEpos hQ, one_mul]
    linarith

/-- The density bound in product form: `g(x,v) ≤ C exp(-c|x|) exp(-c|v|)`. -/
lemma pb_density_prod {g : Phase → ℝ} {C c : ℝ} (hd : ∀ z : Phase, g z ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖)))
    (z : Phase) : g z ≤ C * (Real.exp (-c * ‖z.1‖) * Real.exp (-c * ‖z.2‖)) := by
  have e : Real.exp (-c * (‖z.1‖ + ‖z.2‖)) = Real.exp (-c * ‖z.1‖) * Real.exp (-c * ‖z.2‖) := by
    rw [← Real.exp_add]; congr 1; ring
  have h := hd z
  rw [e] at h
  exact h

/-- The ball bound: the launch law of `{|x - y| ≤ r}` (all velocities) is at most `K r³`, uniformly in `y`. -/
lemma pb_ball_le (g : Phase → ℝ) (hg : LaunchDensity g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (y : Pos) (r : ℝ), 0 ≤ r →
      launchLaw g {z : Phase | ‖z.1 - y‖ ≤ r} ≤ ENNReal.ofReal (K * r ^ 3) := by
  obtain ⟨C, c, hC, hc, hd⟩ := hg.decay
  have hfint : Integrable (fun x : Pos => Real.exp (-c * ‖x‖)) volume := pb_exp_integrable hc
  have hf0 : ∀ x : Pos, 0 ≤ Real.exp (-c * ‖x‖) := fun x => (Real.exp_pos _).le
  have hf1 : ∀ x : Pos, Real.exp (-c * ‖x‖) ≤ 1 := fun x =>
    Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg x])
  set Ik : ℝ := ∫ x : Pos, Real.exp (-c * ‖x‖) with hIk
  have hIk0 : 0 ≤ Ik := integral_nonneg hf0
  have hVfin : volume (Metric.closedBall (0 : Pos) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  set Vr : ℝ := (volume (Metric.closedBall (0 : Pos) 1)).toReal with hVr
  have hV0 : 0 ≤ Vr := ENNReal.toReal_nonneg
  have hV' : ENNReal.ofReal Vr = volume (Metric.closedBall (0 : Pos) 1) := ENNReal.ofReal_toReal hVfin
  refine ⟨C * Ik * Vr, mul_nonneg (mul_nonneg hC.le hIk0) hV0, fun y r hr => ?_⟩
  set S : Set Phase := {z : Phase | ‖z.1 - y‖ ≤ r} with hSdef
  have hS : S = Metric.closedBall y r ×ˢ (univ : Set Pos) := by
    ext z; simp [hSdef, Metric.mem_closedBall, dist_eq_norm]
  have hSmeas : MeasurableSet S := by
    rw [hS]; exact measurableSet_closedBall.prod MeasurableSet.univ
  set A : Set Pos := Metric.closedBall y r with hA
  have hAmeas : MeasurableSet A := measurableSet_closedBall
  set G : Phase → ENNReal := fun z => ENNReal.ofReal C *
    (A.indicator (fun x => ENNReal.ofReal (Real.exp (-c * ‖x‖))) z.1 * ENNReal.ofReal (Real.exp (-c * ‖z.2‖))) with hGdef
  have hpt : ∀ z ∈ S, ENNReal.ofReal (g z) ≤ G z := by
    intro z hz
    have hzA : z.1 ∈ A := by
      have : ‖z.1 - y‖ ≤ r := hz
      simpa [hA, Metric.mem_closedBall, dist_eq_norm] using this
    simp only [hGdef]
    rw [Set.indicator_of_mem hzA]
    calc ENNReal.ofReal (g z)
        ≤ ENNReal.ofReal (C * (Real.exp (-c * ‖z.1‖) * Real.exp (-c * ‖z.2‖))) :=
          ENNReal.ofReal_le_ofReal (pb_density_prod hd z)
      _ = ENNReal.ofReal C * (ENNReal.ofReal (Real.exp (-c * ‖z.1‖)) *
            ENNReal.ofReal (Real.exp (-c * ‖z.2‖))) := by
          rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hint : ∫⁻ z in S, ENNReal.ofReal (g z) ≤ ∫⁻ z, G z := by
    rw [← lintegral_indicator hSmeas]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]; exact hpt z hz
    · rw [Set.indicator_of_notMem hz]; exact zero_le
  have hgm : Measurable (fun x : Pos => A.indicator (fun x => ENNReal.ofReal (Real.exp (-c * ‖x‖))) x) :=
    Measurable.indicator (by fun_prop) hAmeas
  have hgb : Measurable (fun v : Pos => ENNReal.ofReal (Real.exp (-c * ‖v‖))) := by fun_prop
  have hGint : ∫⁻ z, G z = ENNReal.ofReal C *
      ((∫⁻ x : Pos, A.indicator (fun x => ENNReal.ofReal (Real.exp (-c * ‖x‖))) x) *
        ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-c * ‖v‖))) := by
    simp only [hGdef]
    have hmG : Measurable (fun z : Phase =>
        A.indicator (fun x => ENNReal.ofReal (Real.exp (-c * ‖x‖))) z.1 *
          ENNReal.ofReal (Real.exp (-c * ‖z.2‖))) :=
      (hgm.comp measurable_fst).mul (hgb.comp measurable_snd)
    rw [Measure.volume_eq_prod, lintegral_const_mul _ hmG,
      lintegral_prod_mul hgm.aemeasurable hgb.aemeasurable]
  have hAbound : ∫⁻ x : Pos, A.indicator (fun x => ENNReal.ofReal (Real.exp (-c * ‖x‖))) x ≤ volume A := by
    rw [lintegral_indicator hAmeas]
    calc ∫⁻ x in A, ENNReal.ofReal (Real.exp (-c * ‖x‖)) ≤ ∫⁻ x in A, 1 :=
          setLIntegral_mono' hAmeas (fun x _ => ENNReal.ofReal_le_one.mpr (hf1 x))
      _ = volume A := by rw [setLIntegral_const, one_mul]
  have hIkint : ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-c * ‖v‖)) = ENNReal.ofReal Ik :=
    (ofReal_integral_eq_lintegral_ofReal hfint (Filter.Eventually.of_forall hf0)).symm
  have hvol : volume A = ENNReal.ofReal (r ^ 3) * volume (Metric.closedBall (0 : Pos) 1) := by
    rw [hA, Measure.addHaar_closedBall' volume y hr, finrank_euclideanSpace_fin]
  calc launchLaw g S = ∫⁻ z in S, ENNReal.ofReal (g z) := by
        rw [launchLaw, withDensity_apply _ hSmeas]
    _ ≤ ∫⁻ z, G z := hint
    _ = ENNReal.ofReal C * ((∫⁻ x : Pos, A.indicator (fun x => ENNReal.ofReal (Real.exp (-c * ‖x‖))) x) *
          ENNReal.ofReal Ik) := by rw [hGint, hIkint]
    _ ≤ ENNReal.ofReal C * (volume A * ENNReal.ofReal Ik) := by
          gcongr
    _ = ENNReal.ofReal (C * Ik * Vr * r ^ 3) := by
          rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC.le hIk0) hV0),
            ENNReal.ofReal_mul (mul_nonneg hC.le hIk0), ENNReal.ofReal_mul hC.le, hV', hvol]
          ring

/-- The speed tail: the launch law of `{|v| > w}` is at most `K exp(-(c/2) w)`. -/
lemma pb_speed_tail (g : Phase → ℝ) (hg : LaunchDensity g) :
    ∃ K c' : ℝ, 0 ≤ K ∧ 0 < c' ∧ ∀ w : ℝ, 0 ≤ w →
      launchLaw g {z : Phase | w < ‖z.2‖} ≤ ENNReal.ofReal (K * Real.exp (-c' * w)) := by
  obtain ⟨C, c, hC, hc, hd⟩ := hg.decay
  have hc2 : 0 < c / 2 := half_pos hc
  have hfint : Integrable (fun x : Pos => Real.exp (-c * ‖x‖)) volume := pb_exp_integrable hc
  have hhint : Integrable (fun v : Pos => Real.exp (-(c / 2) * ‖v‖)) volume := pb_exp_integrable hc2
  have hf0 : ∀ x : Pos, 0 ≤ Real.exp (-c * ‖x‖) := fun x => (Real.exp_pos _).le
  have hh0 : ∀ v : Pos, 0 ≤ Real.exp (-(c / 2) * ‖v‖) := fun v => (Real.exp_pos _).le
  set Ix : ℝ := ∫ x : Pos, Real.exp (-c * ‖x‖) with hIx
  set Ih : ℝ := ∫ v : Pos, Real.exp (-(c / 2) * ‖v‖) with hIh
  have hIx0 : 0 ≤ Ix := integral_nonneg hf0
  have hIh0 : 0 ≤ Ih := integral_nonneg hh0
  refine ⟨C * Ix * Ih, c / 2, mul_nonneg (mul_nonneg hC.le hIx0) hIh0, hc2, fun w hw => ?_⟩
  set S : Set Phase := {z : Phase | w < ‖z.2‖} with hSdef
  have hSmeas : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  set e1 : ℝ := Real.exp (-(c / 2) * w) with he1
  have he10 : 0 ≤ e1 := (Real.exp_pos _).le
  set G : Phase → ENNReal := fun z => ENNReal.ofReal C * (ENNReal.ofReal (Real.exp (-c * ‖z.1‖)) *
      (ENNReal.ofReal e1 * ENNReal.ofReal (Real.exp (-(c / 2) * ‖z.2‖)))) with hGdef
  have hpt : ∀ z ∈ S, ENNReal.ofReal (g z) ≤ G z := by
    intro z hz
    have hwz : w < ‖z.2‖ := hz
    have hexp : Real.exp (-c * ‖z.2‖) ≤ e1 * Real.exp (-(c / 2) * ‖z.2‖) := by
      rw [he1, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [norm_nonneg z.2]
    simp only [hGdef]
    calc ENNReal.ofReal (g z)
        ≤ ENNReal.ofReal (C * (Real.exp (-c * ‖z.1‖) * (e1 * Real.exp (-(c / 2) * ‖z.2‖)))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := pb_density_prod hd z
          have h2 : Real.exp (-c * ‖z.1‖) * Real.exp (-c * ‖z.2‖) ≤
              Real.exp (-c * ‖z.1‖) * (e1 * Real.exp (-(c / 2) * ‖z.2‖)) :=
            mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hC.le)
      _ = ENNReal.ofReal C * (ENNReal.ofReal (Real.exp (-c * ‖z.1‖)) *
            (ENNReal.ofReal e1 * ENNReal.ofReal (Real.exp (-(c / 2) * ‖z.2‖)))) := by
          rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul (Real.exp_pos _).le,
            ENNReal.ofReal_mul he10]
  have hint : ∫⁻ z in S, ENNReal.ofReal (g z) ≤ ∫⁻ z, G z := by
    rw [← lintegral_indicator hSmeas]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]; exact hpt z hz
    · rw [Set.indicator_of_notMem hz]; exact zero_le
  have hFm : Measurable (fun x : Pos => ENNReal.ofReal (Real.exp (-c * ‖x‖))) := by fun_prop
  have hHm : Measurable (fun v : Pos => ENNReal.ofReal e1 * ENNReal.ofReal (Real.exp (-(c / 2) * ‖v‖))) := by
    fun_prop
  have hGint : ∫⁻ z, G z = ENNReal.ofReal C *
      ((∫⁻ x : Pos, ENNReal.ofReal (Real.exp (-c * ‖x‖))) *
        ∫⁻ v : Pos, ENNReal.ofReal e1 * ENNReal.ofReal (Real.exp (-(c / 2) * ‖v‖))) := by
    simp only [hGdef]
    have hmG : Measurable (fun z : Phase =>
        ENNReal.ofReal (Real.exp (-c * ‖z.1‖)) *
          (ENNReal.ofReal e1 * ENNReal.ofReal (Real.exp (-(c / 2) * ‖z.2‖)))) :=
      (hFm.comp measurable_fst).mul (hHm.comp measurable_snd)
    rw [Measure.volume_eq_prod, lintegral_const_mul _ hmG,
      lintegral_prod_mul hFm.aemeasurable hHm.aemeasurable]
  have hFint : ∫⁻ x : Pos, ENNReal.ofReal (Real.exp (-c * ‖x‖)) = ENNReal.ofReal Ix :=
    (ofReal_integral_eq_lintegral_ofReal hfint (Filter.Eventually.of_forall hf0)).symm
  have hHint : ∫⁻ v : Pos, ENNReal.ofReal e1 * ENNReal.ofReal (Real.exp (-(c / 2) * ‖v‖)) =
      ENNReal.ofReal e1 * ENNReal.ofReal Ih := by
    rw [lintegral_const_mul _ (by fun_prop)]
    congr 1
    exact (ofReal_integral_eq_lintegral_ofReal hhint (Filter.Eventually.of_forall hh0)).symm
  calc launchLaw g S = ∫⁻ z in S, ENNReal.ofReal (g z) := by
        rw [launchLaw, withDensity_apply _ hSmeas]
    _ ≤ ∫⁻ z, G z := hint
    _ = ENNReal.ofReal C * (ENNReal.ofReal Ix * (ENNReal.ofReal e1 * ENNReal.ofReal Ih)) := by
        rw [hGint, hFint, hHint]
    _ = ENNReal.ofReal (C * Ix * Ih * e1) := by
        rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC.le hIx0) hIh0),
          ENNReal.ofReal_mul (mul_nonneg hC.le hIx0), ENNReal.ofReal_mul hC.le]
        ring

end ChaosF.BarrierProofs
