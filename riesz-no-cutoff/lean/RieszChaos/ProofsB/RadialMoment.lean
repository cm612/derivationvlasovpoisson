module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace RieszChaos.M15

/-- The three-dimensional Euclidean physical space used throughout the
Coulomb problem. -/
abbrev Pos3 : Type := EuclideanSpace ℝ (Fin 3)

lemma pos3_volume_ball_one :
    (volume : Measure Pos3).real (Metric.ball (0 : Pos3) 1) = 4 * Real.pi / 3 := by
  unfold Measure.real
  rw [EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Radial integral of `‖x‖^{-s}` over the unit ball in `ℝ³`:
`∫_{‖x‖<1} ‖x‖^{-s} dx = 4π/(3-s)` when `s < 3`. -/
lemma radial_ball_integral {s : ℝ} (hs : s < 3) :
    (∫ x in Metric.ball (0 : Pos3) 1, ‖x‖ ^ (-s)) = 4 * Real.pi / (3 - s) := by
  let f : ℝ → ℝ := fun y => Set.indicator (Set.Iio (1 : ℝ)) (fun y => y ^ (-s)) y
  have hrad := MeasureTheory.integral_fun_norm_addHaar (E := Pos3) (F := ℝ)
    (μ := (volume : Measure Pos3)) (f := f)
  have hL : (∫ x in Metric.ball (0 : Pos3) 1, ‖x‖ ^ (-s)) = ∫ x : Pos3, f ‖x‖ := by
    have hset : MeasurableSet (Metric.ball (0 : Pos3) 1) := measurableSet_ball
    rw [← integral_indicator hset]
    apply integral_congr_ae
    filter_upwards with x
    have hnorm : 0 ≤ ‖x‖ := norm_nonneg x
    by_cases hx : ‖x‖ < 1
    · have hxb : x ∈ Metric.ball (0 : Pos3) 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hx
      simp [f, hx, hxb]
    · have hxb : x ∉ Metric.ball (0 : Pos3) 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hx
      simp [f, hx, hxb]
  rw [hL, hrad]
  have hR : (∫ y in Set.Ioi (0 : ℝ), y ^ (Module.finrank ℝ Pos3 - 1) • f y) =
      ∫ y in Set.Ioo (0 : ℝ) 1, y ^ (2 - s) := by
    have h1 : (∫ y in Set.Ioi (0 : ℝ), y ^ (Module.finrank ℝ Pos3 - 1) • f y) =
        ∫ y in Set.Ioi (0 : ℝ), Set.indicator (Set.Iio (1 : ℝ)) (fun y => y ^ (2 - s)) y := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hypos : 0 < y := hy
      have hfin : Module.finrank ℝ Pos3 = 3 := by
        change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
        rw [finrank_euclideanSpace]
        simp
      rw [hfin]
      by_cases hylt : y < 1
      · simp only [f, Set.indicator_of_mem (show y ∈ Set.Iio (1 : ℝ) from hylt),
          smul_eq_mul]
        norm_num
        rw [show (2 : ℝ) - s = 2 + (-s) by ring, Real.rpow_add hypos]
        rw [Real.rpow_two]
      · have hnot : y ∉ Set.Iio (1 : ℝ) := hylt
        simp [f, hnot]
    rw [h1, setIntegral_indicator measurableSet_Iio]
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Iio (1 : ℝ) = Set.Ioo (0 : ℝ) 1 := rfl
    rw [hinter]
  rw [hR]
  have hIoo : (∫ y in Set.Ioo (0 : ℝ) 1, y ^ (2 - s)) = ∫ y in (0 : ℝ)..1, y ^ (2 - s) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [integral_Ioc_eq_integral_Ioo]
  rw [hIoo, integral_rpow (Or.inl (by linarith))]
  have hvol := pos3_volume_ball_one
  have hdim : Module.finrank ℝ Pos3 = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    rw [finrank_euclideanSpace]
    simp
  rw [hdim, hvol]
  have hpow : (1 : ℝ) ^ (2 - s + 1) = 1 := Real.one_rpow _
  have h0pow : (0 : ℝ) ^ (2 - s + 1) = 0 :=
    Real.zero_rpow (by linarith : (2 - s + 1 : ℝ) ≠ 0)
  rw [hpow, h0pow]
  norm_num
  rw [show (2 : ℝ) - s + 1 = 3 - s by ring, ← mul_assoc,
    show (3 : ℝ) * (4 * Real.pi / 3) = 4 * Real.pi by ring]
  rw [div_eq_mul_inv]

/-- Annular radial integral of `‖x‖^{-s}` between `ε > 0` and `1`. -/
lemma radial_annulus_integral {s ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hs : s < 3) :
    (∫ x in {x : Pos3 | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1}, ‖x‖ ^ (-s)) =
      4 * Real.pi * (1 - ε ^ (3 - s)) / (3 - s) := by
  let f : ℝ → ℝ := fun y => Set.indicator (Set.Icc ε 1) (fun y => y ^ (-s)) y
  have hrad := MeasureTheory.integral_fun_norm_addHaar (E := Pos3) (F := ℝ)
    (μ := (volume : Measure Pos3)) (f := f)
  have hmeas : MeasurableSet {x : Pos3 | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1} := by
    have : {x : Pos3 | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1} = (fun x : Pos3 => ‖x‖) ⁻¹' Set.Icc ε 1 := rfl
    rw [this]
    exact measurableSet_Icc.preimage continuous_norm.measurable
  have hL : (∫ x in {x : Pos3 | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1}, ‖x‖ ^ (-s)) = ∫ x : Pos3, f ‖x‖ := by
    rw [← integral_indicator hmeas]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1
    · have hmem : ‖x‖ ∈ Set.Icc ε 1 := hx
      simp [f, hx, hmem]
    · have hnot : ‖x‖ ∉ Set.Icc ε 1 := hx
      simp [f, hx, hnot]
  rw [hL, hrad]
  have hfin : Module.finrank ℝ Pos3 = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    rw [finrank_euclideanSpace]
    simp
  have hR : (∫ y in Set.Ioi (0 : ℝ), y ^ (Module.finrank ℝ Pos3 - 1) • f y) =
      ∫ y in Set.Ioo ε 1, y ^ (2 - s) := by
    have h1 : (∫ y in Set.Ioi (0 : ℝ), y ^ (Module.finrank ℝ Pos3 - 1) • f y) =
        ∫ y in Set.Ioi (0 : ℝ), Set.indicator (Set.Icc ε 1) (fun y => y ^ (2 - s)) y := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hypos : 0 < y := hy
      rw [hfin]
      by_cases hyI : y ∈ Set.Icc ε 1
      · simp only [f, Set.indicator_of_mem hyI, smul_eq_mul]
        norm_num
        rw [show (2 : ℝ) - s = 2 + (-s) by ring, Real.rpow_add hypos]
        rw [Real.rpow_two]
      · simp [f, hyI]
    rw [h1, setIntegral_indicator measurableSet_Icc]
    have hsub : Set.Ioi (0 : ℝ) ∩ Set.Icc ε 1 = Set.Icc ε 1 := by
      ext y
      constructor
      · intro h; exact h.2
      · intro h
        exact ⟨lt_of_lt_of_le hε0 h.1, h⟩
    rw [hsub, integral_Icc_eq_integral_Ioo]
  rw [hR]
  have hIoo : (∫ y in Set.Ioo ε 1, y ^ (2 - s)) = ∫ y in ε..1, y ^ (2 - s) := by
    rw [intervalIntegral.integral_of_le hε1.le]
    rw [integral_Ioc_eq_integral_Ioo]
  rw [hIoo, integral_rpow (Or.inl (by linarith))]
  have hvol := pos3_volume_ball_one
  rw [hfin, hvol]
  have hpow1 : (1 : ℝ) ^ (2 - s + 1) = 1 := Real.one_rpow _
  rw [hpow1]
  norm_num
  rw [show (2 : ℝ) - s + 1 = 3 - s by ring, ← mul_assoc,
    show (3 : ℝ) * (4 * Real.pi / 3) = 4 * Real.pi by ring]
  rw [div_eq_mul_inv]
  ring

end RieszChaos.M15

namespace RieszChaos.M15

/-- Radial `L^p` moment of the Riesz force kernel `‖x‖^{-2}` over the unit
ball in `ℝ³` for `p < 3/2`: the finite value `4π/(3-2p)`, which blows up as
`p ↑ 3/2`. -/
lemma radial_riesz_p_lt32_integral {p : ℝ} (hp : p < (3 : ℝ) / 2) :
    (∫ x in Metric.ball (0 : Pos3) 1, (‖x‖ ^ (-(2 : ℝ))) ^ p) =
      4 * Real.pi / (3 - 2 * p) := by
  have hpt : ∀ x : Pos3, (‖x‖ ^ (-(2 : ℝ))) ^ p = ‖x‖ ^ (-(2 * p)) := by
    intro x
    have hx : 0 ≤ ‖x‖ := norm_nonneg x
    rw [← Real.rpow_mul hx]
    congr 1
    ring
  rw [setIntegral_congr_fun measurableSet_ball (fun x _ => hpt x)]
  simpa [neg_mul] using radial_ball_integral (s := 2 * p) (by linarith)

/-- Logarithmic annular integral of the critical Riesz power `‖x‖^{-3}`. -/
lemma radial_annulus_integral_log {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∫ x in {x : Pos3 | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1}, ‖x‖ ^ (-(3 : ℝ))) =
      4 * Real.pi * Real.log (1 / ε) := by
  let f : ℝ → ℝ := fun y => Set.indicator (Set.Icc ε 1) (fun y => y ^ (-(3 : ℝ))) y
  have hrad := MeasureTheory.integral_fun_norm_addHaar (E := Pos3) (F := ℝ)
    (μ := (volume : Measure Pos3)) (f := f)
  have hmeas : MeasurableSet {x : Pos3 | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1} := by
    have : {x : Pos3 | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1} = (fun x : Pos3 => ‖x‖) ⁻¹' Set.Icc ε 1 := rfl
    rw [this]
    exact measurableSet_Icc.preimage continuous_norm.measurable
  have hL : (∫ x in {x : Pos3 | ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1}, ‖x‖ ^ (-(3 : ℝ))) =
      ∫ x : Pos3, f ‖x‖ := by
    rw [← integral_indicator hmeas]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : ε ≤ ‖x‖ ∧ ‖x‖ ≤ 1
    · have hmem : ‖x‖ ∈ Set.Icc ε 1 := hx
      simp [f, hx, hmem]
    · have hnot : ‖x‖ ∉ Set.Icc ε 1 := hx
      simp [f, hx, hnot]
  rw [hL, hrad]
  have hfin : Module.finrank ℝ Pos3 = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    rw [finrank_euclideanSpace]
    simp
  have hR : (∫ y in Set.Ioi (0 : ℝ), y ^ (Module.finrank ℝ Pos3 - 1) • f y) =
      ∫ y in Set.Ioo ε 1, y ^ (-1 : ℝ) := by
    have h1 : (∫ y in Set.Ioi (0 : ℝ), y ^ (Module.finrank ℝ Pos3 - 1) • f y) =
        ∫ y in Set.Ioi (0 : ℝ), Set.indicator (Set.Icc ε 1) (fun y => y ^ (-1 : ℝ)) y := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hypos : 0 < y := hy
      rw [hfin]
      by_cases hyI : y ∈ Set.Icc ε 1
      · simp only [f, Set.indicator_of_mem hyI, smul_eq_mul]
        norm_num
        have hkey : y ^ (2 : ℕ) * (y ^ (3 : ℕ))⁻¹ = y ^ (-1 : ℝ) := by
          rw [← Real.rpow_natCast y 3, ← Real.rpow_neg hypos.le]
          rw [← Real.rpow_two, ← Real.rpow_add hypos]
          congr 1
          norm_num
        exact hkey
      · simp [f, hyI]
    rw [h1, setIntegral_indicator measurableSet_Icc]
    have hsub : Set.Ioi (0 : ℝ) ∩ Set.Icc ε 1 = Set.Icc ε 1 := by
      ext y
      constructor
      · intro h; exact h.2
      · intro h
        exact ⟨lt_of_lt_of_le hε0 h.1, h⟩
    rw [hsub, integral_Icc_eq_integral_Ioo]
  rw [hR]
  have hIoo : (∫ y in Set.Ioo ε 1, y ^ (-1 : ℝ)) = ∫ y in ε..1, y ^ (-1 : ℝ) := by
    rw [intervalIntegral.integral_of_le hε1.le]
    rw [integral_Ioc_eq_integral_Ioo]
  rw [hIoo]
  have hinv : (fun y : ℝ => y ^ (-1 : ℝ)) = fun y => y⁻¹ := by
    funext y; rw [Real.rpow_neg_one]
  rw [hinv, integral_inv_of_pos hε0 (by norm_num : (0 : ℝ) < 1)]
  have hvol := pos3_volume_ball_one
  rw [hfin, hvol]
  simp only [nsmul_eq_mul, smul_eq_mul]
  ring

/-- The critical truncated Riesz moment on the annulus `N^{-3} ≤ ‖x‖ ≤ 1`:
`∫ (‖x‖^{-2})^{3/2} = 12π log N`. -/
lemma radial_riesz_p32_truncated_integral {N : ℝ} (hN : 2 ≤ N) :
    (∫ x in {x : Pos3 | N ^ (-(3 : ℝ)) ≤ ‖x‖ ∧ ‖x‖ ≤ 1},
        (‖x‖ ^ (-(2 : ℝ))) ^ ((3 : ℝ) / 2)) =
      12 * Real.pi * Real.log N := by
  have hNpos : 0 < N := by linarith
  have hε0 : 0 < N ^ (-(3 : ℝ)) := Real.rpow_pos_of_pos hNpos _
  have hε1 : N ^ (-(3 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
  have hpt : ∀ x : Pos3,
      (‖x‖ ^ (-(2 : ℝ))) ^ ((3 : ℝ) / 2) = ‖x‖ ^ (-(3 : ℝ)) := by
    intro x
    have hx : 0 ≤ ‖x‖ := norm_nonneg x
    rw [← Real.rpow_mul hx]
    congr 1
    norm_num
  rw [setIntegral_congr_fun
    (by
      have : {x : Pos3 | N ^ (-(3 : ℝ)) ≤ ‖x‖ ∧ ‖x‖ ≤ 1} =
          (fun x : Pos3 => ‖x‖) ⁻¹' Set.Icc (N ^ (-(3 : ℝ))) 1 := rfl
      rw [this]
      exact measurableSet_Icc.preimage continuous_norm.measurable)
    (fun x _ => hpt x)]
  rw [radial_annulus_integral_log hε0 hε1]
  rw [show 1 / N ^ (-(3 : ℝ)) = N ^ (3 : ℝ) by
    rw [one_div, ← Real.rpow_neg hNpos.le]
    congr 1
    norm_num]
  rw [Real.log_rpow hNpos]
  ring

/-- `L^{3/2}` norm of the truncated Riesz kernel on the annulus at cutoff
`N^{-3}` is `(12π log N)^{2/3}`. -/
lemma radial_riesz_p32_truncated_lp {N : ℝ} (hN : 2 ≤ N) :
    ((∫ x in {x : Pos3 | N ^ (-(3 : ℝ)) ≤ ‖x‖ ∧ ‖x‖ ≤ 1},
        (‖x‖ ^ (-(2 : ℝ))) ^ ((3 : ℝ) / 2))) ^ (1 / ((3 : ℝ) / 2)) =
      (12 * Real.pi) ^ ((2 : ℝ) / 3) * (Real.log N) ^ ((2 : ℝ) / 3) := by
  rw [radial_riesz_p32_truncated_integral hN]
  have hlog_nonneg : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hconst : 0 ≤ (12 : ℝ) * Real.pi := by positivity
  rw [show 1 / ((3 : ℝ) / 2) = (2 : ℝ) / 3 by norm_num]
  rw [show (12 * Real.pi * Real.log N) = (12 * Real.pi) * Real.log N by ring]
  rw [Real.mul_rpow hconst hlog_nonneg]

end RieszChaos.M15

namespace RieszChaos.M15

/-- Integrability of the Riesz kernel power `(‖x‖^{-2})^p` on the unit ball
for `p < 3/2`. -/
lemma radial_integrable_riesz_ball {p : ℝ} (hp : p < (3 : ℝ) / 2) :
    IntegrableOn (fun x : Pos3 => (‖x‖ ^ (-(2 : ℝ))) ^ p)
      (Metric.ball (0 : Pos3) 1) volume := by
  let f : ℝ → ℝ := fun y =>
    Set.indicator (Set.Iio (1 : ℝ)) (fun y => (y ^ (-(2 : ℝ))) ^ p) y
  have hiff := MeasureTheory.integrable_fun_norm_addHaar (E := Pos3) (F := ℝ)
    (μ := (volume : Measure Pos3)) (f := f)
  have hfin : Module.finrank ℝ Pos3 = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    rw [finrank_euclideanSpace]
    simp
  have hEq : (Metric.ball (0 : Pos3) 1).indicator
        (fun x : Pos3 => (‖x‖ ^ (-(2 : ℝ))) ^ p) = fun x : Pos3 => f ‖x‖ := by
    funext x
    by_cases hx : ‖x‖ < 1
    · have hxb : x ∈ Metric.ball (0 : Pos3) 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hx
      simp [f, hx, hxb]
    · have hxb : x ∉ Metric.ball (0 : Pos3) 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hx
      simp [f, hx, hxb]
  rw [← integrable_indicator_iff measurableSet_ball, hEq, hiff]
  have hR : (fun y : ℝ => y ^ (Module.finrank ℝ Pos3 - 1) • f y)
      =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
        Set.indicator (Set.Iio (1 : ℝ)) (fun y : ℝ => y ^ (2 - 2 * p)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hypos : 0 < y := hy
    rw [hfin]
    by_cases hylt : y < 1
    · simp only [f, Set.indicator_of_mem (show y ∈ Set.Iio (1 : ℝ) from hylt),
        smul_eq_mul]
      rw [show (3 - 1 : ℕ) = 2 by norm_num]
      rw [← Real.rpow_mul hypos.le (-(2 : ℝ)) p]
      rw [← Real.rpow_two, ← Real.rpow_add hypos]
      congr 1
      ring
    · have hnot : y ∉ Set.Iio (1 : ℝ) := hylt
      simp [f, hnot]
  rw [integrableOn_congr_fun_ae hR]
  rw [integrableOn_indicator_iff measurableSet_Iio.nullMeasurableSet]
  have hinter : Set.Iio (1 : ℝ) ∩ Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
    ext y; constructor <;> intro h <;> exact ⟨h.2, h.1⟩
  rw [hinter]
  exact (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).2 (by linarith)

end RieszChaos.M15
