module

public import VPFPChaos.Tracking.X2.KernelMajorant
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# X2 Z_* support: tail integral of the one-dimensional majorant
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- The close-pair majorant is measurable along measurable position maps. -/
lemma trkX2_measurable_wpos_comp {α : Type*} [MeasurableSpace α] (c : ℝ) (N : ℕ)
    {f g : α → Pos} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a => trkX2_wpos c N (f a) (g a) := by
  have hd : Measurable fun a => ‖f a - g a‖ := (hf.sub hg).norm
  have hbase : Measurable fun a =>
      (N : ℝ≥0∞) * ENNReal.ofReal ‖f a - g a‖ := by
    exact Measurable.mul measurable_const (ENNReal.measurable_ofReal.comp hd)
  have hrpow : Measurable fun a =>
      ((N : ℝ≥0∞) * ENNReal.ofReal ‖f a - g a‖) ^ (-(3 / 2 : ℝ)) :=
    ENNReal.continuous_rpow_const.measurable.comp hbase
  have hmin : Measurable fun a =>
      min (1 : ℝ≥0∞) (((N : ℝ≥0∞) * ENNReal.ofReal ‖f a - g a‖) ^ (-(3 / 2 : ℝ))) :=
    Measurable.min measurable_const hrpow
  have hzero : MeasurableSet {a : α | ‖f a - g a‖ = 0} :=
    (measurableSet_singleton (0 : ℝ)).preimage hd
  have hle : MeasurableSet {a : α | ‖f a - g a‖ ≤ trkX2_R c N} :=
    measurableSet_Iic.preimage hd
  unfold trkX2_wpos
  exact Measurable.ite hle (Measurable.ite hzero measurable_const hmin) measurable_const

/-- The close-pair majorant is jointly measurable on position pairs. -/
lemma trkX2_measurable_wpos (c : ℝ) (N : ℕ) :
    Measurable fun q : Pos × Pos => trkX2_wpos c N q.1 q.2 :=
  trkX2_measurable_wpos_comp c N measurable_fst measurable_snd

/-- The close-pair majorant is measurable in its first position. -/
lemma trkX2_measurable_wpos_left (c : ℝ) (N : ℕ) (y : Pos) :
    Measurable fun x : Pos => trkX2_wpos c N x y :=
  trkX2_measurable_wpos_comp c N measurable_id measurable_const

/-- The close-pair majorant is measurable in its second position. -/
lemma trkX2_measurable_wpos_right (c : ℝ) (N : ℕ) (x : Pos) :
    Measurable fun y : Pos => trkX2_wpos c N x y :=
  trkX2_measurable_wpos_comp c N measurable_const measurable_id

/-- Multiplication of positive real powers, in the form used by the tail estimate. -/
lemma trkX2_rpow_mul_eq {N t : ℝ} (hN : 0 < N) (ht : 0 < t) :
    ((N * t) ^ (-(1 / 2 : ℝ))) = N ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) := by
  rw [Real.mul_rpow hN.le ht.le]

/-- Evaluate the interval integral of the positive one-dimensional tail majorant. -/
lemma trkX2_tail_interval_integral {N : ℕ} (hN : 0 < N) {a R : ℝ} (ha : 0 < a) (haR : a ≤ R) :
    ∫ t in a..R, (((N : ℝ) * t) ^ (-(1 / 2 : ℝ)))
      = 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * (R ^ (1 / 2 : ℝ) - a ^ (1 / 2 : ℝ)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hcongr : EqOn (fun t : ℝ => (((N : ℝ) * t) ^ (-(1 / 2 : ℝ))))
      (fun t : ℝ => (N : ℝ) ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ))) (uIcc a R) := by
    intro t ht
    have hmem : t ∈ Icc a R := by
      rwa [uIcc_of_le haR] at ht
    have htpos : 0 < t := lt_of_lt_of_le ha hmem.1
    exact trkX2_rpow_mul_eq hNpos htpos
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_const_mul]
  have hint := integral_rpow (a := a) (b := R) (r := -(1 / 2 : ℝ)) (Or.inl (by norm_num))
  rw [hint]
  norm_num
  ring

/-- Evaluate the lower Lebesgue integral of the positive tail majorant. -/
lemma trkX2_tail_lintegral_eq {N : ℕ} (hN : 0 < N) {a R : ℝ} (ha : 0 < a) (haR : a ≤ R) :
    ∫⁻ t in Ioc a R, ENNReal.ofReal (((N : ℝ) * t) ^ (-(1 / 2 : ℝ)))
      = ENNReal.ofReal (2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
          (R ^ (1 / 2 : ℝ) - a ^ (1 / 2 : ℝ))) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hcont : ContinuousOn (fun t : ℝ => (((N : ℝ) * t) ^ (-(1 / 2 : ℝ)))) (Icc a R) := by
    apply ContinuousOn.rpow_const ?_ ?_ -- need base nonnegative/positive?
    · fun_prop
    · intro t ht
      have htpos : 0 < t := lt_of_lt_of_le ha ht.1
      exact Or.inl (by positivity : ((N : ℝ) * t) ≠ 0)
  have hint : IntegrableOn (fun t : ℝ => (((N : ℝ) * t) ^ (-(1 / 2 : ℝ)))) (Ioc a R) volume :=
    (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hnn : ∀ᵐ t ∂volume.restrict (Ioc a R),
      0 ≤ (((N : ℝ) * t) ^ (-(1 / 2 : ℝ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htpos : 0 < t := lt_trans ha ht.1
    exact Real.rpow_nonneg (by positivity) _
  have h1 := ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict (Ioc a R))
    (f := fun t : ℝ => (((N : ℝ) * t) ^ (-(1 / 2 : ℝ)))) hint hnn
  rw [← h1]
  congr 1
  rw [← intervalIntegral.integral_of_le haR]
  exact trkX2_tail_interval_integral hN ha haR



/-- The one-dimensional tail majorant is measurable. -/
lemma trkX2_measurable_tail (N : ℕ) (hN : 0 < N) :
    Measurable fun t : ℝ => ENNReal.ofReal (((N : ℝ) * t) ^ (-(1 / 2 : ℝ))) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hreal : Measurable fun t : ℝ => (((N : ℝ) * t) ^ (-(1 / 2 : ℝ))) := by
    apply measurable_of_continuousOn_compl_singleton (0 : ℝ)
    intro t ht
    have htne : t ≠ 0 := ht
    have hbase : ((N : ℝ) * t) ≠ 0 := mul_ne_zero hNpos.ne' htne
    have hc : ContinuousAt (fun t : ℝ => (N : ℝ) * t) t := by fun_prop
    exact ((Real.continuousAt_rpow_const ((N : ℝ) * t) (-(1 / 2 : ℝ)) (Or.inl hbase)).comp hc).continuousWithinAt
  exact ENNReal.measurable_ofReal.comp hreal

/-- Evaluate the lower Lebesgue integral of the reflected tail majorant. -/
lemma trkX2_neg_tail_lintegral_eq {N : ℕ} (hN : 0 < N) {a R : ℝ} (ha : 0 < a) (haR : a ≤ R) :
    ∫⁻ t in Ico (-R) (-a), ENNReal.ofReal (((N : ℝ) * (-t)) ^ (-(1 / 2 : ℝ)))
      = ENNReal.ofReal (2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) *
          (R ^ (1 / 2 : ℝ) - a ^ (1 / 2 : ℝ))) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hcont : ContinuousOn (fun t : ℝ => (((N : ℝ) * (-t)) ^ (-(1 / 2 : ℝ))))
      (Icc (-R) (-a)) := by
    apply ContinuousOn.rpow_const ?_ ?_
    · fun_prop
    · intro t ht
      have htneg : t ≤ -a := ht.2
      have hpos : 0 < -t := by linarith
      exact Or.inl (by positivity : (N : ℝ) * (-t) ≠ 0)
  have hint : IntegrableOn (fun t : ℝ => (((N : ℝ) * (-t)) ^ (-(1 / 2 : ℝ)))) (Ico (-R) (-a)) volume :=
    (hcont.integrableOn_Icc).mono_set Ico_subset_Icc_self
  have hnn : ∀ᵐ t ∂volume.restrict (Ico (-R) (-a)),
      0 ≤ (((N : ℝ) * (-t)) ^ (-(1 / 2 : ℝ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    have htneg : t < -a := ht.2
    have hpos : 0 < -t := by linarith
    exact Real.rpow_nonneg (by positivity) _
  have h1 := ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict (Ico (-R) (-a)))
    (f := fun t : ℝ => (((N : ℝ) * (-t)) ^ (-(1 / 2 : ℝ)))) hint hnn
  rw [← h1]
  congr 1
  rw [integral_Ico_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (show -R ≤ -a by linarith)]
  have hneg := intervalIntegral.integral_comp_neg (a := -R) (b := -a)
    (f := fun t : ℝ => (((N : ℝ) * t) ^ (-(1 / 2 : ℝ))))
  -- hneg : ∫ x in -R..-a, (N * -x)^(-1/2) = ∫ x in -(-a)..-(-R), ...
  have hneg' : ∫ x : ℝ in (-R)..(-a), (((N : ℝ) * (-x)) ^ (-(1 / 2 : ℝ)))
      = ∫ x : ℝ in a..R, (((N : ℝ) * x) ^ (-(1 / 2 : ℝ))) := by
    simpa using hneg
  rw [hneg']
  exact trkX2_tail_interval_integral hN ha haR


/-- A positive number is the square of its one-half power. -/
lemma trkX2_rpow_half_mul_self {x : ℝ} (hx : 0 < x) :
    x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
  rw [← Real.rpow_add hx, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]

/-- The inverse-square-root identity for the particle count. -/
lemma trkX2_inv_half_eq {N : ℕ} (hN : 0 < N) :
    (((N : ℝ)⁻¹) ^ (1 / 2 : ℝ)) = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Real.inv_rpow hNpos.le (1 / 2), ← Real.rpow_neg hNpos.le (1 / 2)]

/-- Bound the lower integral of the one-dimensional close-pair majorant. -/
lemma trkX2_phi_lintegral_le {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 2 ≤ N) :
    ∫⁻ t : ℝ, trkX2_phi c N t
      ≤ ENNReal.ofReal (6 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * (trkX2_R c N) ^ (1 / 2 : ℝ)) := by
  have hN0 : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  set a : ℝ := (N : ℝ)⁻¹ with ha_def
  set R : ℝ := trkX2_R c N with hR_def
  have ha : 0 < a := by positivity
  have hR : 0 < R := by
    rw [hR_def]
    unfold trkX2_R trkX2_ell
    exact mul_pos hc (Real.rpow_pos_of_pos hNpos _)
  set w : ℝ := (N : ℝ) ^ (-(1 / 2 : ℝ)) with hw_def
  have hw_nonneg : 0 ≤ w := Real.rpow_nonneg hNpos.le _
  set u : ℝ := a ^ (1 / 2 : ℝ) with hu_def
  have hu_nonneg : 0 ≤ u := Real.rpow_nonneg ha.le _
  set v : ℝ := R ^ (1 / 2 : ℝ) with hv_def
  have hv_nonneg : 0 ≤ v := Real.rpow_nonneg hR.le _
  have hwu : w * u = a := by
    rw [hu_def, ha_def, trkX2_inv_half_eq hN0, ← Real.rpow_add hNpos,
      show (-(1 / 2 : ℝ)) + -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hww : w * w = a := by
    rw [hw_def, ha_def, ← Real.rpow_add hNpos,
      show (-(1 / 2 : ℝ)) + -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hvv : v * v = R := by
    rw [hv_def]
    exact trkX2_rpow_half_mul_self hR
  have huu : u * u = a := by
    rw [hu_def]
    exact trkX2_rpow_half_mul_self ha
  by_cases hRa : R ≤ a
  · -- R ≤ a
    have hpt : ∀ t : ℝ, trkX2_phi c N t ≤
        (Icc (-R) R).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) t := by
      intro t
      by_cases ht : |t| ≤ trkX2_R c N
      · have htR : |t| ≤ R := by simpa [hR_def] using ht
        have hmem : t ∈ Icc (-R) R := by
          rw [mem_Icc]
          exact ⟨by linarith [neg_abs_le t], le_of_abs_le htR⟩
        rw [Set.indicator_of_mem hmem]
        exact trkX2_phi_le_one c N t
      · have hnot : t ∉ Icc (-R) R := by
          intro hmem
          apply ht
          have := abs_le.mpr hmem
          simpa [hR_def] using this
        rw [Set.indicator_of_notMem hnot]
        unfold trkX2_phi
        rw [ite_eq_right ht]
    have hv_le_w : v ≤ w := by
      have hsq : v * v ≤ w * w := by rw [hvv, hww]; exact hRa
      by_contra h
      push Not at h
      have hwv : 0 < v + w := by linarith
      have hpos := mul_pos (sub_pos.mpr h) hwv
      nlinarith [hsq, hpos]
    have hup : R ≤ w * v := by
      calc R = v * v := hvv.symm
        _ ≤ v * w := mul_le_mul_of_nonneg_left hv_le_w hv_nonneg
        _ = w * v := by ring
    calc ∫⁻ t : ℝ, trkX2_phi c N t
        ≤ ∫⁻ t : ℝ, (Icc (-R) R).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) t :=
          lintegral_mono hpt
      _ = 1 * volume (Icc (-R) R) :=
          lintegral_indicator_const measurableSet_Icc (1 : ℝ≥0∞)
      _ = ENNReal.ofReal (2 * R) := by
          rw [Real.volume_Icc]
          simp only [one_mul]
          congr 1
          ring
      _ ≤ ENNReal.ofReal (6 * w * v) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith
  · push_neg at hRa
    have hbound := trkX2_phi_pointwise_le (c := c) (N := N) hN0
    let M1 : ℝ → ℝ≥0∞ := (Icc (-a) a).indicator (fun _ : ℝ => (1 : ℝ≥0∞))
    let M2 : ℝ → ℝ≥0∞ :=
      (Ioc a R).indicator (fun t : ℝ => ENNReal.ofReal (((N : ℝ) * t) ^ (-(1 / 2 : ℝ))))
    let M3 : ℝ → ℝ≥0∞ :=
      (Ico (-R) (-a)).indicator (fun t : ℝ => ENNReal.ofReal (((N : ℝ) * (-t)) ^ (-(1 / 2 : ℝ))))
    have hM1m : Measurable M1 := measurable_const.indicator measurableSet_Icc
    have hM2m : Measurable M2 :=
      (trkX2_measurable_tail N hN0).indicator measurableSet_Ioc
    have hM3m : Measurable M3 :=
      ((trkX2_measurable_tail N hN0).comp measurable_neg).indicator measurableSet_Ico
    have hpt : ∀ t : ℝ, trkX2_phi c N t ≤ M1 t + M2 t + M3 t := by
      intro t
      have := hbound t
      simpa [M1, M2, M3, a, R, add_assoc] using this
    have hI1 : ∫⁻ t : ℝ, M1 t = ENNReal.ofReal (2 * a) := by
      calc ∫⁻ t : ℝ, M1 t
          = 1 * volume (Icc (-a) a) := lintegral_indicator_const measurableSet_Icc 1
        _ = ENNReal.ofReal (2 * a) := by
            rw [Real.volume_Icc]
            simp only [one_mul]
            congr 1
            ring
    have hI2 : ∫⁻ t : ℝ, M2 t = ENNReal.ofReal (2 * w * (v - u)) := by
      dsimp only [M2]
      rw [lintegral_indicator measurableSet_Ioc]
      have := trkX2_tail_lintegral_eq hN0 ha hRa.le
      simpa [hw_def, hv_def, hu_def] using this
    have hI3 : ∫⁻ t : ℝ, M3 t = ENNReal.ofReal (2 * w * (v - u)) := by
      dsimp only [M3]
      rw [lintegral_indicator measurableSet_Ico]
      have := trkX2_neg_tail_lintegral_eq hN0 ha hRa.le
      simpa [hw_def, hv_def, hu_def] using this
    have hu_le_v : u ≤ v := by
      have := Real.rpow_le_rpow ha.le hRa.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      simpa [hu_def, hv_def] using this
    have ha_le_wv : a ≤ w * v := by
      rw [← hwu]
      exact mul_le_mul_of_nonneg_left hu_le_v hw_nonneg
    have h1le : ENNReal.ofReal (2 * a) ≤ ENNReal.ofReal (2 * w * v) := by
      apply ENNReal.ofReal_le_ofReal
      nlinarith
    have h2le : ENNReal.ofReal (2 * w * (v - u)) ≤ ENNReal.ofReal (2 * w * v) := by
      apply ENNReal.ofReal_le_ofReal
      nlinarith
    calc ∫⁻ t : ℝ, trkX2_phi c N t
        ≤ ∫⁻ t : ℝ, M1 t + M2 t + M3 t := lintegral_mono hpt
      _ = (∫⁻ t : ℝ, M1 t) + (∫⁻ t : ℝ, M2 t) + (∫⁻ t : ℝ, M3 t) := by
          rw [lintegral_add_right (fun t => M1 t + M2 t) hM3m,
            lintegral_add_left hM1m (fun t => M2 t)]
      _ = ENNReal.ofReal (2 * a) +
            ENNReal.ofReal (2 * w * (v - u)) +
            ENNReal.ofReal (2 * w * (v - u)) := by
          simp only [hI1, hI2, hI3]
      _ ≤ ENNReal.ofReal (2 * w * v) +
            ENNReal.ofReal (2 * w * v) +
            ENNReal.ofReal (2 * w * v) := by
          exact add_le_add (add_le_add h1le h2le) h2le
      _ = ENNReal.ofReal (6 * w * v) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring


/-- The close-pair majorant is measurable on the real line. -/
lemma trkX2_measurable_phi (c : ℝ) {N : ℕ} (hN : 0 < N) :
    Measurable fun t : ℝ => trkX2_phi c N t := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hne : MeasurableSet {t : ℝ | t = 0} := measurableSet_singleton 0
  have hle : MeasurableSet {t : ℝ | |t| ≤ trkX2_R c N} :=
    (isClosed_le continuous_abs continuous_const).measurableSet
  have hpow : Measurable fun t : ℝ => (((N : ℝ) * |t|) ^ (-(1 / 2 : ℝ))) := by
    have hbase : Continuous fun t : ℝ => (N : ℝ) * |t| := by fun_prop
    apply measurable_of_continuousOn_compl_singleton (0 : ℝ)
    intro t ht
    have htne : t ≠ 0 := ht
    have hpos : (N : ℝ) * |t| ≠ 0 := by
      have : 0 < |t| := abs_pos.mpr htne
      positivity
    have hc : ContinuousAt (fun s : ℝ => (N : ℝ) * |s|) t := hbase.continuousAt
    have hout : ContinuousAt (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) ((N : ℝ) * |t|) :=
      Real.continuousAt_rpow_const ((N : ℝ) * |t|) (-(1 / 2 : ℝ)) (Or.inl hpos)
    exact (ContinuousAt.comp (f := fun s : ℝ => (N : ℝ) * |s|)
      (g := fun x : ℝ => x ^ (-(1 / 2 : ℝ))) hout hc).continuousWithinAt
  have hmin : Measurable fun t : ℝ => min (1 : ℝ) (((N : ℝ) * |t|) ^ (-(1 / 2 : ℝ))) :=
    Measurable.min measurable_const hpow
  have hinner : Measurable fun t : ℝ =>
      if t = 0 then (1 : ℝ) else min 1 (((N : ℝ) * |t|) ^ (-(1 / 2 : ℝ))) :=
    Measurable.ite hne measurable_const hmin
  have houter : Measurable fun t : ℝ =>
      if |t| ≤ trkX2_R c N then
        (if t = 0 then (1 : ℝ) else min 1 (((N : ℝ) * |t|) ^ (-(1 / 2 : ℝ))))
      else (0 : ℝ) :=
    Measurable.ite hle hinner measurable_const
  have heq : (fun t : ℝ => trkX2_phi c N t) = fun t =>
      ENNReal.ofReal (if |t| ≤ trkX2_R c N then
        (if t = 0 then (1 : ℝ) else min 1 (((N : ℝ) * |t|) ^ (-(1 / 2 : ℝ))))
      else (0 : ℝ)) := by
    funext t
    exact trkX2_phi_eq_ofReal c N t
  rw [heq]
  exact ENNReal.measurable_ofReal.comp houter

end VPFPChaos.Tracking.X2
