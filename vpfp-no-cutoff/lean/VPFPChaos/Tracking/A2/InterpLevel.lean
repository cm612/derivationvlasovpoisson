module

public import VPFPChaos.Tracking.A2.Interp

/-!
# A2: one-dimensional level integrals for layer-cake interpolation

Elementary Lebesgue integrals of real powers over `(0,r]`, `(r,∞)` and the two
weighted truncation profiles occurring in the layer-cake proof of Marcinkiewicz
interpolation.
-/

@[expose] public section

noncomputable section

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise

namespace VPFPChaos.Tracking.A2

lemma trkA2_lintegral_Ioo_eq_Ioc (f : ℝ → ℝ≥0∞) (r : ℝ) :
    ∫⁻ t in Ioo 0 r, f t = ∫⁻ t in Ioc 0 r, f t := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr_ae ?_
  filter_upwards [Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)) (a := (0 : ℝ)) (b := r)] with t ht
  by_cases h : t ∈ Ioc 0 r
  · have h' : t ∈ Ioo 0 r := ht.mpr h
    simp [h, h']
  · have h' : t ∉ Ioo 0 r := by
      intro hh
      exact h (ht.mp hh)
    simp [h, h']

lemma trkA2_lintegral_head_level (A : ℝ) (hA : 0 ≤ A) (p : ℝ) (hp1 : 1 < p)
    (r : ℝ) (hr : 0 ≤ r) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal p * ENNReal.ofReal (2 * A / t) *
        ENNReal.ofReal (t ^ (p - 1)) *
        (if t < r then ENNReal.ofReal r else 0) =
      ENNReal.ofReal (p * (2 * A / (p - 1))) * ENNReal.ofReal (r ^ p) := by
  let F : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal p * ENNReal.ofReal (2 * A / t) * ENNReal.ofReal (t ^ (p - 1)) *
      (if t < r then ENNReal.ofReal r else 0)
  let G : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal (p * (2 * A * r) * t ^ (p - 2))
  have hEqIoo : ∫⁻ t in Ioi 0, F t = ∫⁻ t in Ioo 0 r, G t := by
    calc ∫⁻ t in Ioi 0, F t
        = ∫⁻ t, (Ioi 0).indicator F t := by
            rw [lintegral_indicator measurableSet_Ioi]
      _ = ∫⁻ t, (Ioo 0 r).indicator G t := by
            refine lintegral_congr fun t => ?_
            by_cases ht0 : t ∈ Ioi 0
            · by_cases htr : t < r
              · have ht1 : t ∈ Ioo 0 r := ⟨ht0, htr⟩
                have htpos : 0 < t := ht0
                have hF : F t =
                    ENNReal.ofReal (p * (2 * A * r) * t ^ (p - 2)) := by
                  simp only [F, ite_eq_left htr]
                  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ p),
                    ← ENNReal.ofReal_mul (by positivity : 0 ≤ p * (2 * A / t)),
                    ← ENNReal.ofReal_mul (by positivity :
                      0 ≤ p * (2 * A / t) * t ^ (p - 1))]
                  congr 1
                  have hpm : t ^ (p - 2) = t ^ (p - 1) / t := by
                    rw [show p - 2 = (p - 1) - 1 by ring,
                      Real.rpow_sub htpos (p - 1) 1, Real.rpow_one]
                  rw [hpm]
                  field_simp [htpos.ne']
                rw [Set.indicator_of_mem ht0, Set.indicator_of_mem ht1, hF]
              · have ht1 : t ∉ Ioo 0 r := by
                  intro hh
                  exact htr hh.2
                have hF : F t = 0 := by
                  simp [F, ite_eq_right htr]
                rw [Set.indicator_of_mem ht0, Set.indicator_of_notMem ht1, hF]
            · have ht1 : t ∉ Ioo 0 r := by
                intro hh
                exact ht0 hh.1
              rw [Set.indicator_of_notMem ht0, Set.indicator_of_notMem ht1]
      _ = ∫⁻ t in Ioo 0 r, G t := by
            rw [lintegral_indicator measurableSet_Ioo]
  rw [hEqIoo, trkA2_lintegral_Ioo_eq_Ioc]
  by_cases hr0 : r = 0
  · subst hr0
    have hempty : Ioc (0 : ℝ) 0 = ∅ := by simp
    rw [hempty, setLIntegral_empty]
    have h0 : (0 : ℝ) ^ p = 0 := Real.zero_rpow (by linarith : p ≠ 0)
    rw [h0, ENNReal.ofReal_zero, mul_zero]
  · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have hq : -1 < p - 2 := by linarith
    have hGmeas : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (p - 2))) :=
      (measurable_id.pow_const (p - 2)).ennreal_ofReal
    have hstep : ∫⁻ t in Ioc 0 r, G t =
        ENNReal.ofReal (p * (2 * A * r)) *
          ∫⁻ t in Ioc 0 r, ENNReal.ofReal (t ^ (p - 2)) := by
      have hEq : G = fun t => ENNReal.ofReal (p * (2 * A * r)) *
          ENNReal.ofReal (t ^ (p - 2)) := by
        funext t
        unfold G
        rw [ENNReal.ofReal_mul (by positivity)]
      rw [hEq]
      exact lintegral_const_mul _ hGmeas
    rw [hstep, trkA2_lintegral_Ioc_rpow (p - 2) hq r hr]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpm1 : p - 2 + 1 = p - 1 := by ring
    rw [hpm1]
    have hrpow : r * r ^ (p - 1) = r ^ p := by
      have h := Real.rpow_add hrpos (1 : ℝ) (p - 1)
      rw [show (1 : ℝ) + (p - 1) = p by ring, Real.rpow_one] at h
      exact h.symm
    field_simp [show p - 1 ≠ 0 by linarith, hrpos.ne']
    ring_nf
    rw [show -1 + p = p - 1 by ring]
    rw [mul_assoc, hrpow]

lemma trkA2_lintegral_Ici_eq_Ioi (f : ℝ → ℝ≥0∞) (r : ℝ) :
    ∫⁻ t in Ici r, f t = ∫⁻ t in Ioi r, f t := by
  rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr_ae ?_
  filter_upwards [Ioi_ae_eq_Ici (μ := (volume : Measure ℝ)) (a := r)] with t ht
  by_cases h : t ∈ Ioi r
  · have h' : t ∈ Ici r := ht.mp h
    simp [h, h']
  · have h' : t ∉ Ici r := by
      intro hh
      exact h (ht.mpr hh)
    simp [h, h']

lemma trkA2_lintegral_low_level (A : ℝ) (hA : 0 ≤ A) (p : ℝ) (hp1 : 1 < p)
    (hp2 : p < 2) (r : ℝ) (hr : 0 ≤ r) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal p * ENNReal.ofReal (4 * A ^ 2 / t ^ 2) *
        ENNReal.ofReal (t ^ (p - 1)) *
        (if r ≤ t then ENNReal.ofReal (r ^ (2 : ℝ)) else 0) =
      ENNReal.ofReal (p * (4 * A ^ 2 / (2 - p))) * ENNReal.ofReal (r ^ p) := by
  let F : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal p * ENNReal.ofReal (4 * A ^ 2 / t ^ 2) *
      ENNReal.ofReal (t ^ (p - 1)) *
      (if r ≤ t then ENNReal.ofReal (r ^ (2 : ℝ)) else 0)
  let G : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal (p * (4 * A ^ 2) * r ^ (2 : ℝ) * t ^ (p - 3))
  by_cases hr0 : r = 0
  · subst hr0
    have hzero : ∀ t ∈ Ioi (0 : ℝ), F t = 0 := by
      intro t ht
      have h0 : (0 : ℝ) ^ (2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
      simp only [F, h0, ENNReal.ofReal_zero, mul_zero]
      split_ifs <;> simp
    rw [setLIntegral_congr_fun measurableSet_Ioi (fun t ht => hzero t ht)]
    simp only [lintegral_zero]
    rw [Real.zero_rpow (by linarith : p ≠ 0), ENNReal.ofReal_zero, mul_zero]
  · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have hEqIci : ∫⁻ t in Ioi 0, F t = ∫⁻ t in Ioi r, G t := by
      calc ∫⁻ t in Ioi 0, F t
          = ∫⁻ t in Ioi (0 : ℝ), (Ici r).indicator G t := by
              refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
              by_cases hrt : r ≤ t
              · have htpos : 0 < t := ht
                have hF : F t =
                    ENNReal.ofReal (p * (4 * A ^ 2) * r ^ (2 : ℝ) * t ^ (p - 3)) := by
                  simp only [F, ite_eq_left hrt]
                  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ p),
                    ← ENNReal.ofReal_mul (by positivity : 0 ≤ p * (4 * A ^ 2 / t ^ 2)),
                    ← ENNReal.ofReal_mul (by positivity :
                      0 ≤ p * (4 * A ^ 2 / t ^ 2) * t ^ (p - 1))]
                  congr 1
                  have ht3 : t ^ (p - 3) = t ^ (p - 1) / t ^ 2 := by
                    have hsub : t ^ (p - 3) = t ^ ((p - 1) - 2) := by
                      congr 1
                      ring
                    rw [hsub, Real.rpow_sub htpos (p - 1) 2, Real.rpow_two]
                  rw [ht3]
                  field_simp [htpos.ne']
                rw [Set.indicator_of_mem (show t ∈ Ici r from hrt), hF]
              · have hnot : t ∉ Ici r := hrt
                simp only [F, ite_eq_right hrt, ENNReal.ofReal_zero, mul_zero]
                rw [Set.indicator_of_notMem hnot]
          _ = ∫⁻ t in Ici r ∩ Ioi (0 : ℝ), G t := by
              rw [setLIntegral_indicator measurableSet_Ici]
          _ = ∫⁻ t in Ici r, G t := by
              have hinter : Ici r ∩ Ioi (0 : ℝ) = Ici r := by
                refine inter_eq_left.mpr fun t ht => ?_
                exact hrpos.trans_le ht
              rw [hinter]
          _ = ∫⁻ t in Ioi r, G t := trkA2_lintegral_Ici_eq_Ioi G r
    rw [hEqIci]
    have hq : p - 3 < -1 := by linarith
    have hGmeas : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (p - 3))) :=
      (measurable_id.pow_const (p - 3)).ennreal_ofReal
    have hstep : ∫⁻ t in Ioi r, G t =
        ENNReal.ofReal (p * (4 * A ^ 2) * r ^ (2 : ℝ)) *
          ∫⁻ t in Ioi r, ENNReal.ofReal (t ^ (p - 3)) := by
      have hEq : G = fun t =>
          ENNReal.ofReal (p * (4 * A ^ 2) * r ^ (2 : ℝ)) *
            ENNReal.ofReal (t ^ (p - 3)) := by
        funext t
        unfold G
        rw [ENNReal.ofReal_mul (by positivity)]
      rw [hEq]
      exact lintegral_const_mul _ hGmeas
    rw [hstep, trkA2_lintegral_Ioi_rpow_tail (p - 3) hq r hrpos]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpm : p - 3 + 1 = p - 2 := by ring
    rw [hpm]
    have hrpow : r ^ (2 : ℝ) * r ^ (p - 2) = r ^ p := by
      have h := Real.rpow_add hrpos (2 : ℝ) (p - 2)
      rw [show (2 : ℝ) + (p - 2) = p by ring] at h
      exact h.symm
    field_simp [show p - 2 ≠ 0 by linarith, hrpos.ne']
    ring_nf
    rw [show -2 + p = p - 2 by ring]
    rw [← hrpow]
    ring


end VPFPChaos.Tracking.A2
