module

public import RieszChaos.ProofsB.S11Defs
public import RieszChaos.ProofsB.S3.GoodMainArithmetic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# S11: elementary scale arithmetic and one-dimensional integral bounds

Scale comparisons used in `eq:transcost` and the elementary offset integrals
`∫_0^h (a + u)^{-1+d} du ≤ h^d / d` (`d > 0`), `≤ log((a+h)/a)` (`d = 0`),
and `∫_0^h (u + R_*) du ≤ h^2` / `≤ C m^2`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

namespace RieszChaos.ProofsB.S11

open RieszChaos

/-! ## Scale ordering -/

lemma signRstar_le_signm (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) : signRstar row N ≤ signm row N := by
  unfold signRstar signm
  refine lengthScale_mono_exp ?_ hN
  rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

lemma signRstar_le_signH (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) : signRstar row N ≤ signH row N := by
  unfold signRstar signH
  refine lengthScale_mono_exp ?_ hN
  rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

lemma signm_le_signH (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) : signm row N ≤ signH row N := by
  unfold signm signH
  refine lengthScale_mono_exp ?_ hN
  rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

lemma signA_le_signRstar' (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) : signA row N ≤ signRstar row N := by
  unfold signA signRstar
  refine lengthScale_mono_exp ?_ hN
  rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

lemma signRstar_le_one' (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) : signRstar row N ≤ 1 := by
  unfold signRstar lengthScale
  refine Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) ?_
  rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

lemma signm_le_one' (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) : signm row N ≤ 1 := by
  unfold signm lengthScale
  refine Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) ?_
  rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

lemma signA_lt_one' (row : ScalesRow) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) : signA row N ≤ 1 := by
  unfold signA lengthScale
  refine Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) ?_
  rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

lemma eventually_forty_m_le_h (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∀ᶠ N : ℕ in atTop, 40 * signm row N ≤ signH row N := by
  have h40 : (40 : ℝ) = lengthScale 0 0 * 0 + 40 := by ring
  -- use the gap lemma with C = 40, ε = 1/100
  have h := eventual_const_mul_lengthScale_le_of_gap (C := 40) (ε := 1 / 100)
    (p := (row.m : ℝ)) (q := (row.h : ℝ)) (by norm_num) (by norm_num) ?_
  · filter_upwards [h] with N hN
    simpa [signm, signH] using hN
  · rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

/-! ## Elementary one-dimensional integrals -/

/-- `∫_0^h (a+u)^{-1+d} du = h^d / d` for `d > 0`. -/
lemma intervalIntegral_rpow_pos {a h d : ℝ} (ha : 0 < a) (hh : 0 < h) (hd : 0 < d) :
    ∫ u in (0 : ℝ)..h, (a + u) ^ (-1 + d) =
      ((a + h) ^ d - a ^ d) / d := by
  have hcont : ContinuousOn (fun u : ℝ => (a + u) ^ (-1 + d)) (Set.uIcc 0 h) := by
    refine ContinuousOn.rpow_const ?_ ?_
    · exact (continuous_const.add continuous_id).continuousOn
    · intro u hu
      left
      have hu0 : 0 ≤ u := by
        rw [Set.uIcc_of_le hh.le] at hu
        exact hu.1
      have : 0 < a + u := by linarith
      exact this.ne'
  have hint : IntervalIntegrable (fun u : ℝ => (a + u) ^ (-1 + d)) volume 0 h :=
    hcont.intervalIntegrable
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) h,
      HasDerivAt (fun v : ℝ => (a + v) ^ d / d) ((a + u) ^ (-1 + d)) u := by
    intro u hu
    have hu0 : 0 ≤ u := by
      rw [Set.uIcc_of_le hh.le] at hu
      exact hu.1
    have hpos : 0 < a + u := by linarith
    have h1 : HasDerivAt (fun v : ℝ => a + v) 1 u := by
      have := (hasDerivAt_id u).const_add a
      simpa using this
    have h2 : HasDerivAt (fun v : ℝ => (a + v) ^ d) (d * (a + u) ^ (d - 1) * 1) u :=
      (Real.hasDerivAt_rpow_const (p := d) (Or.inl hpos.ne')).comp u h1
    have h3 := h2.div_const d
    have hdne : d ≠ 0 := hd.ne'
    convert h3 using 1
    field_simp [hdne]
    have hexp : d - 1 = -1 + d := by ring
    rw [hexp]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hFTC]
  simp [hh.le]
  ring

/-- `∫_0^h (a+u)^{-1} du = log(a+h) - log a` for `a > 0`. -/
lemma intervalIntegral_rpow_zero {a h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    ∫ u in (0 : ℝ)..h, (a + u) ^ (-1 : ℝ) = Real.log (a + h) - Real.log a := by
  have hcont : ContinuousOn (fun u : ℝ => (a + u) ^ (-1 : ℝ)) (Set.uIcc 0 h) := by
    refine ContinuousOn.rpow_const ?_ ?_
    · exact (continuous_const.add continuous_id).continuousOn
    · intro u hu
      left
      have hu0 : 0 ≤ u := by
        rw [Set.uIcc_of_le hh.le] at hu
        exact hu.1
      have : 0 < a + u := by linarith
      exact this.ne'
  have hint : IntervalIntegrable (fun u : ℝ => (a + u) ^ (-1 : ℝ)) volume 0 h :=
    hcont.intervalIntegrable
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) h,
      HasDerivAt (fun v : ℝ => Real.log (a + v)) ((a + u) ^ (-1 : ℝ)) u := by
    intro u hu
    have hu0 : 0 ≤ u := by
      rw [Set.uIcc_of_le hh.le] at hu
      exact hu.1
    have hpos : 0 < a + u := by linarith
    have h1 : HasDerivAt (fun v : ℝ => a + v) 1 u := by
      have := (hasDerivAt_id u).const_add a
      simpa using this
    have h2 : HasDerivAt (fun v : ℝ => Real.log (a + v)) ((a + u)⁻¹) u := by
      have h := (Real.hasDerivAt_log hpos.ne').comp u h1
      simpa [Function.comp_def] using h
    have hpow : (a + u) ^ (-1 : ℝ) = (a + u)⁻¹ := by
      rw [Real.rpow_neg hpos.le, Real.rpow_one]
    simpa [hpow] using h2
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hFTC]
  simp

/-- For `0 < d < 1` and `a ≤ h`, `∫_0^h (a+u)^{-1+d} du ≤ 2^d h^d / d`. -/
lemma intervalIntegral_rpow_le {a h d : ℝ} (ha : 0 < a) (hh : 0 < h)
    (hd0 : 0 < d) (hah : a ≤ h) :
    ∫ u in (0 : ℝ)..h, (a + u) ^ (-1 + d) ≤ (2 : ℝ) ^ d * h ^ d / d := by
  rw [intervalIntegral_rpow_pos ha hh hd0]
  have hapos : 0 ≤ a ^ d := Real.rpow_nonneg ha.le d
  have hpow_le : (a + h) ^ d ≤ (2 * h) ^ d := by
    exact Real.rpow_le_rpow (by positivity) (by linarith) hd0.le
  have hmul : (2 * h) ^ d = (2 : ℝ) ^ d * h ^ d := Real.mul_rpow (by norm_num) hh.le
  have hle : (a + h) ^ d - a ^ d ≤ (2 : ℝ) ^ d * h ^ d := by
    rw [← hmul]; linarith [hpow_le]
  calc ((a + h) ^ d - a ^ d) / d ≤ ((2 : ℝ) ^ d * h ^ d) / d := by
        exact div_le_div_of_nonneg_right hle hd0.le

/-- `∫_0^h (u + R) du = h^2 / 2 + R h`. -/
lemma intervalIntegral_u_add {h R : ℝ} (hh : 0 ≤ h) :
    ∫ u in (0 : ℝ)..h, (u + R) = h ^ 2 / 2 + R * h := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) h,
      HasDerivAt (fun v : ℝ => v ^ 2 / 2 + R * v) (u + R) u := by
    intro u _
    have h1 : HasDerivAt (fun v : ℝ => v ^ 2) (2 * u ^ 1) u := by
      simpa using (hasDerivAt_pow 2 u)
    have h2 := h1.div_const 2
    have h3 : HasDerivAt (fun v : ℝ => R * v) R u := by
      have := (hasDerivAt_id u).const_mul R
      simpa using this
    have h4 := h2.add h3
    convert h4 using 1
    ring
  have hcont : ContinuousOn (fun u : ℝ => u + R) (Set.uIcc 0 h) :=
    (continuous_id.add continuous_const).continuousOn
  have hint : IntervalIntegrable (fun u : ℝ => u + R) volume 0 h := hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [hh]


/-- `∫_0^h (u+R) du ≤ 2 h^2` when `0 ≤ R ≤ h`. -/
lemma intervalIntegral_u_add_le {h R : ℝ} (hh : 0 ≤ h) (hR : 0 ≤ R) (hRh : R ≤ h) :
    ∫ u in (0 : ℝ)..h, (u + R) ≤ 2 * h ^ 2 := by
  rw [intervalIntegral_u_add hh]
  nlinarith

/-- `∫_0^h (u+R) 1_{u≤40m} du ≤ 1640 m^2` for `0 ≤ R ≤ m`, `m ≥ 0`, `h ≥ 0`. -/
lemma intervalIntegral_u_add_indicator_le {h R m : ℝ} (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hRm : R ≤ m) (hm : 0 ≤ m) :
    ∫ u in (0 : ℝ)..h, (u + R) * (if u ≤ 40 * m then (1 : ℝ) else 0) ≤
      1640 * m ^ 2 := by
  rw [intervalIntegral.integral_of_le hh]
  let f : ℝ → ℝ := fun u => (u + R) * (if u ≤ 40 * m then (1 : ℝ) else 0)
  let g : ℝ → ℝ := fun u => (41 * m) * (Set.Iic (40 * m)).indicator (fun _ => (1 : ℝ)) u
  have hmeasure : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) h)) := by
    rw [isFiniteMeasure_restrict]
    exact measure_Ioc_lt_top.ne
  haveI := hmeasure
  have hf_nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) h)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    unfold f
    have hu0 : 0 ≤ u := le_of_lt hu.1
    by_cases hle : u ≤ 40 * m
    · rw [if_pos hle]; positivity
    · rw [if_neg hle]; positivity
  have hg_int : Integrable g (volume.restrict (Set.Ioc (0 : ℝ) h)) := by
    have hgm : AEStronglyMeasurable g (volume.restrict (Set.Ioc (0 : ℝ) h)) := by
      unfold g
      exact (measurable_const.mul
        (measurable_const.indicator measurableSet_Iic)).aestronglyMeasurable
    refine Integrable.of_bound (μ := volume.restrict (Set.Ioc (0 : ℝ) h)) hgm (41 * m) ?_
    filter_upwards with u
    unfold g
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 41 * m)]
    have hind : |(Set.Iic (40 * m)).indicator (fun _ => (1 : ℝ)) u| ≤ 1 := by
      by_cases hu : u ∈ Set.Iic (40 * m)
      · simp [Set.indicator_of_mem hu]
      · simp [Set.indicator_of_notMem hu]
    calc 41 * m * |(Set.Iic (40 * m)).indicator (fun _ => (1 : ℝ)) u|
        ≤ 41 * m * 1 := by
          exact mul_le_mul_of_nonneg_left hind (by positivity)
      _ = 41 * m := by ring
  have hle : f ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) h)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    unfold f g
    have hu0 : 0 ≤ u := le_of_lt hu.1
    by_cases hle : u ≤ 40 * m
    · rw [if_pos hle]
      have hmem : u ∈ Set.Iic (40 * m) := hle
      rw [Set.indicator_of_mem hmem]
      nlinarith [hu.1, hRm]
    · rw [if_neg hle]
      have hnot : u ∉ Set.Iic (40 * m) := hle
      rw [Set.indicator_of_notMem hnot, mul_zero]
      positivity
  have hstep := integral_mono_of_nonneg hf_nonneg hg_int hle
  have hgval : (∫ u : ℝ, g u ∂(volume.restrict (Set.Ioc (0 : ℝ) h))) =
      41 * m * volume.real (Set.Ioc (0 : ℝ) h ∩ Set.Iic (40 * m)) := by
    unfold g
    rw [integral_const_mul]
    congr 1
    rw [setIntegral_indicator measurableSet_Iic]
    rw [setIntegral_const]
    simp
  have hsubset : Set.Ioc (0 : ℝ) h ∩ Set.Iic (40 * m) ⊆ Set.Ioc (0 : ℝ) (40 * m) := by
    intro u hu
    rcases hu with ⟨hu1, hu2⟩
    exact ⟨hu1.1, hu2⟩
  have hfin : volume (Set.Ioc (0 : ℝ) (40 * m)) ≠ ⊤ := measure_Ioc_lt_top.ne
  have hreal_le : volume.real (Set.Ioc (0 : ℝ) h ∩ Set.Iic (40 * m)) ≤ 40 * m := by
    have h1 := measureReal_mono (μ := (volume : Measure ℝ)) hsubset hfin
    have h2 : volume.real (Set.Ioc (0 : ℝ) (40 * m)) = 40 * m := by
      rw [measureReal_def, Real.volume_Ioc]
      have hnn : 0 ≤ 40 * m := by positivity
      rw [ENNReal.toReal_ofReal (by linarith)]
      ring
    linarith
  calc (∫ u in Set.Ioc (0 : ℝ) h, f u ∂volume)
      = ∫ u : ℝ, f u ∂(volume.restrict (Set.Ioc (0 : ℝ) h)) := rfl
    _ ≤ ∫ u : ℝ, g u ∂(volume.restrict (Set.Ioc (0 : ℝ) h)) := hstep
    _ = 41 * m * volume.real (Set.Ioc (0 : ℝ) h ∩ Set.Iic (40 * m)) := hgval
    _ ≤ 41 * m * (40 * m) := by
        exact mul_le_mul_of_nonneg_left hreal_le (by positivity)
    _ = 1640 * m ^ 2 := by ring

end RieszChaos.ProofsB.S11
