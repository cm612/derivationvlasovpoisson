module

public import VPFPChaos.Tracking.A2.DualSmooth
public import VPFPChaos.Tracking.A2.A2MeasurableLr
public import VPFPChaos.Tracking.A2.Weak11
public import VPFPChaos.Tracking.A2.A2FinalAssembly

/-!
# A2: uniform strong `L^p` estimates near `p = 2` from weak `(1,1)` and strong `L^3`

Split copy of the verified near-`L²` argument (original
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

/-- Cubing `trkA2_lp 3` gives its defining `lintegral`. -/
lemma trkA2_lp_three_cube_eq_lintegral (F : Pos → Pos) :
    (trkA2_lp 3 F) ^ (3 : ℕ) =
      ∫⁻ z : Pos, ENNReal.ofReal (‖F z‖ ^ (3 : ℝ)) := by
  have h := trkA2_lp_rpow_eq_lintegral (show (0 : ℝ) < 3 by norm_num) F
  rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast] at h

/-- `trkA2_lp 3` of the low truncation against the level set `{|Q| ≤ t}`. -/
lemma trkA2_interpLo_lp_three {Q : Pos → Pos} (hQm : Measurable Q) (t : ℝ) :
    (trkA2_lp 3 (trkA2_interpLo t Q)) ^ (3 : ℕ) =
      ∫⁻ z in {z : Pos | ‖Q z‖ ≤ t}, ENNReal.ofReal (‖Q z‖ ^ (3 : ℝ)) := by
  rw [trkA2_lp_three_cube_eq_lintegral]
  have hfun : (fun z : Pos => ENNReal.ofReal (‖trkA2_interpLo t Q z‖ ^ (3 : ℝ))) =
      {z : Pos | ‖Q z‖ ≤ t}.indicator
        (fun z : Pos => ENNReal.ofReal (‖Q z‖ ^ (3 : ℝ))) := by
    funext z
    unfold trkA2_interpLo
    by_cases h : ‖Q z‖ ≤ t <;> simp [h]
  rw [hfun]
  exact lintegral_indicator (μ := volume) (measurableSet_le
    (continuous_norm.measurable.comp hQm) measurable_const)
    (fun z : Pos => ENNReal.ofReal (‖Q z‖ ^ (3 : ℝ)))

/-- Pointwise-in-level distribution bound using weak `(1,1)` on the high truncation
and Markov plus the uniform strong `L^3` bound on the low truncation. -/
lemma trkA2_interp_meas_bound_q3
    (T : (Pos → Pos) → (Pos → Pos)) {A₁ C : ℝ} (hC : 0 ≤ C)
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
    {Q : Pos → Pos} (hQm : Measurable Q)
    (hQ2 : Integrable (fun z : Pos => ‖Q z‖ ^ 2) (volume : Measure Pos))
    {t : ℝ} (ht : 0 < t) :
    volume {y : Pos | t < ‖T Q y‖} ≤
      ENNReal.ofReal (2 * A₁ / t) *
          (∫⁻ z in {z : Pos | t < ‖Q z‖}, ENNReal.ofReal ‖Q z‖) +
        ENNReal.ofReal (8 * C ^ 3 / t ^ 3) *
          (∫⁻ z in {z : Pos | ‖Q z‖ ≤ t}, ENNReal.ofReal (‖Q z‖ ^ (3 : ℝ))) := by
  set hi : Pos → Pos := trkA2_interpHi t Q
  set lo : Pos → Pos := trkA2_interpLo t Q
  have hhi_m : Measurable hi := trkA2_interpHi_measurable hQm t
  have hlo_m : Measurable lo := trkA2_interpLo_measurable hQm t
  have hhi_2 : Integrable (fun z : Pos => ‖hi z‖ ^ 2) (volume : Measure Pos) :=
    trkA2_interpHi_integrable_sq hQm hQ2 t
  have hlo_2 : Integrable (fun z : Pos => ‖lo z‖ ^ 2) (volume : Measure Pos) :=
    trkA2_interpLo_integrable_sq hQm hQ2 t
  have hTQ_eq : T Q = T hi + T lo := by
    have h := hlin hi lo hhi_m hlo_m hhi_2 hlo_2
    have hsum : hi + lo = Q := trkA2_interpHi_add_lo t Q
    rw [hsum] at h
    exact h
  have hhalf : 0 < t / 2 := by positivity
  have hsub : {y : Pos | t < ‖T Q y‖} ⊆
      {y : Pos | t / 2 < ‖T hi y‖} ∪ {y : Pos | t / 2 < ‖T lo y‖} := by
    intro y hy
    by_contra hnot
    simp only [mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    have hle : ‖T Q y‖ ≤ t := by
      rw [hTQ_eq]
      calc ‖T hi y + T lo y‖ ≤ ‖T hi y‖ + ‖T lo y‖ := norm_add_le _ _
        _ ≤ t / 2 + t / 2 := add_le_add hnot.1 hnot.2
        _ = t := by ring
    exact (not_le.mpr hy) hle
  calc volume {y : Pos | t < ‖T Q y‖}
      ≤ volume ({y : Pos | t / 2 < ‖T hi y‖} ∪ {y : Pos | t / 2 < ‖T lo y‖}) :=
        measure_mono hsub
    _ ≤ volume {y : Pos | t / 2 < ‖T hi y‖} + volume {y : Pos | t / 2 < ‖T lo y‖} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * A₁ / t) *
          (∫⁻ z in {z : Pos | t < ‖Q z‖}, ENNReal.ofReal ‖Q z‖) +
        ENNReal.ofReal (8 * C ^ 3 / t ^ 3) *
          (∫⁻ z in {z : Pos | ‖Q z‖ ≤ t}, ENNReal.ofReal (‖Q z‖ ^ (3 : ℝ))) := by
        refine add_le_add ?_ ?_
        · have hw := hweak hi hhi_m (t / 2) hhalf
          have hcoef : A₁ / (t / 2) = 2 * A₁ / t := by field_simp
          rw [hcoef] at hw
          have hlp : trkA2_lp 1 hi =
              ∫⁻ z in {z : Pos | t < ‖Q z‖}, ENNReal.ofReal ‖Q z‖ :=
            trkA2_interpHi_lp_one hQm t
          rw [hlp] at hw
          exact hw
        · have hlo_norm : AEMeasurable (fun y : Pos => ‖T lo y‖) (volume : Measure Pos) :=
            hmeas lo hlo_m hlo_2
          let f : Pos → ℝ≥0∞ := fun y : Pos => ENNReal.ofReal (‖T lo y‖ ^ (3 : ℝ))
          have hf_meas : AEMeasurable f (volume : Measure Pos) := by
            have h1 : AEMeasurable (fun y : Pos => ‖T lo y‖ ^ (3 : ℝ)) (volume : Measure Pos) :=
              hlo_norm.pow_const (3 : ℝ)
            exact h1.ennreal_ofReal
          let eps : ℝ≥0∞ := ENNReal.ofReal ((t / 2) ^ 3)
          have heps_pos : 0 < (t / 2) ^ 3 := by positivity
          have heps_ne0 : eps ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr heps_pos
          have heps_netop : eps ≠ ⊤ := ENNReal.ofReal_ne_top
          have hmark : eps * volume {y : Pos | eps ≤ f y} ≤ ∫⁻ y : Pos, f y :=
            mul_meas_ge_le_lintegral₀ hf_meas eps
          have hsetle : {y : Pos | t / 2 < ‖T lo y‖} ⊆ {y : Pos | eps ≤ f y} := by
            intro y hy
            simp only [Set.mem_ofPred_eq, eps, f] at ⊢
            have hsq : (t / 2) ^ 3 ≤ ‖T lo y‖ ^ 3 := by
              exact pow_le_pow_left₀ hhalf.le (le_of_lt hy) 3
            have hsq' : (t / 2) ^ 3 ≤ ‖T lo y‖ ^ (3 : ℝ) := by
              simpa [Real.rpow_natCast] using hsq
            exact ENNReal.ofReal_le_ofReal hsq'
          have hmeas_le : volume {y : Pos | t / 2 < ‖T lo y‖} ≤
              eps⁻¹ * ∫⁻ y : Pos, f y := by
            calc volume {y : Pos | t / 2 < ‖T lo y‖}
                ≤ volume {y : Pos | eps ≤ f y} := measure_mono hsetle
              _ = eps⁻¹ * (eps * volume {y : Pos | eps ≤ f y}) := by
                  rw [← mul_assoc, ENNReal.inv_mul_cancel heps_ne0 heps_netop, one_mul]
              _ ≤ eps⁻¹ * ∫⁻ y : Pos, f y := by gcongr
          have hf_eq : ∫⁻ y : Pos, f y = (trkA2_lp 3 (T lo)) ^ (3 : ℕ) := by
            have hfun : f = fun y : Pos => ENNReal.ofReal (‖T lo y‖ ^ (3 : ℝ)) := rfl
            rw [hfun]
            exact (trkA2_lp_three_cube_eq_lintegral (T lo)).symm
          have hL3lo := hL3 lo hlo_m
          have hcube_le : (∫⁻ y : Pos, f y) ≤
              ENNReal.ofReal C ^ 3 *
                ∫⁻ z in {z : Pos | ‖Q z‖ ≤ t}, ENNReal.ofReal (‖Q z‖ ^ (3 : ℝ)) := by
            rw [hf_eq]
            have hpow : (trkA2_lp 3 (T lo)) ^ (3 : ℕ) ≤
                (ENNReal.ofReal C * trkA2_lp 3 lo) ^ (3 : ℕ) :=
              pow_le_pow_left hL3lo 3
            refine hpow.trans ?_
            rw [mul_pow]
            have hcube_lo : (trkA2_lp 3 lo) ^ (3 : ℕ) =
                ∫⁻ z in {z : Pos | ‖Q z‖ ≤ t}, ENNReal.ofReal (‖Q z‖ ^ (3 : ℝ)) :=
              trkA2_interpLo_lp_three hQm t
            rw [hcube_lo]
          have hcoef : eps⁻¹ * ENNReal.ofReal C ^ 3 =
              ENNReal.ofReal (8 * C ^ 3 / t ^ 3) := by
            have hCcube : ENNReal.ofReal C ^ 3 = ENNReal.ofReal (C ^ 3) :=
              (ENNReal.ofReal_pow hC 3).symm
            rw [hCcube]
            have heps_inv : eps⁻¹ = ENNReal.ofReal (8 / t ^ 3) := by
              unfold eps
              rw [← ENNReal.ofReal_inv_of_pos heps_pos]
              congr 1
              field_simp
              norm_num
            rw [heps_inv, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            field_simp
          have hmid : eps⁻¹ * ∫⁻ y : Pos, f y ≤
              eps⁻¹ * (ENNReal.ofReal C ^ 3 *
                ∫⁻ z in {z : Pos | ‖Q z‖ ≤ t}, ENNReal.ofReal (‖Q z‖ ^ (3 : ℝ))) := by
            gcongr
          have heq : eps⁻¹ * (ENNReal.ofReal C ^ 3 *
                ∫⁻ z in {z : Pos | ‖Q z‖ ≤ t}, ENNReal.ofReal (‖Q z‖ ^ (3 : ℝ))) =
              ENNReal.ofReal (8 * C ^ 3 / t ^ 3) *
                ∫⁻ z in {z : Pos | ‖Q z‖ ≤ t}, ENNReal.ofReal (‖Q z‖ ^ (3 : ℝ)) := by
            rw [← mul_assoc, hcoef]
          exact hmeas_le.trans (hmid.trans_eq heq)

/-- The tail level integral for the `L^3` layer-cake decomposition: integrating
`p t^{p-1} (8 C^3 / t^3) r^3` over `t ≥ r` gives the factor `(3 - p)^{-1}`. -/
lemma trkA2_lintegral_low_level_q3 (C : ℝ) (hC : 0 ≤ C) (p : ℝ) (hp1 : 1 < p)
    (hp2 : p < 2) (r : ℝ) (hr : 0 ≤ r) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal p * ENNReal.ofReal (8 * C ^ 3 / t ^ 3) *
        ENNReal.ofReal (t ^ (p - 1)) *
        (if r ≤ t then ENNReal.ofReal (r ^ (3 : ℝ)) else 0) =
      ENNReal.ofReal (p * (8 * C ^ 3 / (3 - p))) * ENNReal.ofReal (r ^ p) := by
  let F : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal p * ENNReal.ofReal (8 * C ^ 3 / t ^ 3) *
      ENNReal.ofReal (t ^ (p - 1)) *
      (if r ≤ t then ENNReal.ofReal (r ^ (3 : ℝ)) else 0)
  let G : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal (p * (8 * C ^ 3) * r ^ (3 : ℝ) * t ^ (p - 4))
  by_cases hr0 : r = 0
  · subst r
    have hzero : ∀ t ∈ Ioi (0 : ℝ), F t = 0 := by
      intro t ht
      have h0 : (0 : ℝ) ^ (3 : ℝ) = 0 := Real.zero_rpow (by norm_num)
      simp only [F, h0, ENNReal.ofReal_zero]
      split_ifs <;> simp
    rw [setLIntegral_congr_fun measurableSet_Ioi (fun t ht => hzero t ht)]
    simp only [lintegral_zero]
    rw [Real.zero_rpow (by linarith : p ≠ 0), ENNReal.ofReal_zero, mul_zero]
  · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have hEqIci : ∫⁻ t in Ioi (0 : ℝ), F t = ∫⁻ t in Ioi r, G t := by
      calc ∫⁻ t in Ioi (0 : ℝ), F t
          = ∫⁻ t in Ioi (0 : ℝ), (Ici r).indicator G t := by
              refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
              by_cases hrt : r ≤ t
              · have htpos : 0 < t := ht
                have hF : F t =
                    ENNReal.ofReal (p * (8 * C ^ 3) * r ^ (3 : ℝ) * t ^ (p - 4)) := by
                  simp only [F, ite_eq_left hrt]
                  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ p),
                    ← ENNReal.ofReal_mul (by positivity : 0 ≤ p * (8 * C ^ 3 / t ^ 3)),
                    ← ENNReal.ofReal_mul (by positivity :
                      0 ≤ p * (8 * C ^ 3 / t ^ 3) * t ^ (p - 1))]
                  congr 1
                  have ht4 : t ^ (p - 4) = t ^ (p - 1) / t ^ 3 := by
                    have hsub : t ^ (p - 4) = t ^ ((p - 1) - (3 : ℝ)) := by
                      congr 1; ring
                    rw [hsub, Real.rpow_sub htpos (p - 1) 3, Real.rpow_ofNat]
                  rw [ht4]
                  field_simp [htpos.ne']
                rw [Set.indicator_of_mem (show t ∈ Ici r from hrt), hF]
              · have hnot : t ∉ Ici r := hrt
                simp only [F, ite_eq_right hrt, mul_zero]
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
    have hq : p - 4 < -1 := by linarith
    have hGmeas : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (p - 4))) :=
      (measurable_id.pow_const (p - 4)).ennreal_ofReal
    have hstep : ∫⁻ t in Ioi r, G t =
        ENNReal.ofReal (p * (8 * C ^ 3) * r ^ (3 : ℝ)) *
          ∫⁻ t in Ioi r, ENNReal.ofReal (t ^ (p - 4)) := by
      have hEq : G = fun t => ENNReal.ofReal (p * (8 * C ^ 3) * r ^ (3 : ℝ)) *
          ENNReal.ofReal (t ^ (p - 4)) := by
        funext t; unfold G; rw [ENNReal.ofReal_mul (by positivity)]
      rw [hEq]; exact lintegral_const_mul _ hGmeas
    rw [hstep, trkA2_lintegral_Ioi_rpow_tail (p - 4) hq r hrpos]
    have hp_pos : 0 < p := by linarith
    have hsubpos : 0 < 3 - p := by linarith
    have hC3 : 0 ≤ C ^ 3 := pow_nonneg hC 3
    have hA_nonneg : 0 ≤ p * (8 * C ^ 3) * r ^ (3 : ℝ) := by
      have hr3 : 0 ≤ r ^ (3 : ℝ) := Real.rpow_nonneg hr 3
      positivity
    have hcoef_nonneg : 0 ≤ p * (8 * C ^ 3 / (3 - p)) := by positivity
    rw [← ENNReal.ofReal_mul hA_nonneg, ← ENNReal.ofReal_mul hcoef_nonneg]
    congr 1
    have hpm : p - 4 + 1 = p - 3 := by ring
    rw [hpm]
    have hden : p - 3 = -(3 - p) := by ring
    rw [hden]
    have hrpow : r ^ (3 : ℝ) * r ^ (-(3 - p)) = r ^ p := by
      have h := Real.rpow_add hrpos (3 : ℝ) (-(3 - p))
      rw [show (3 : ℝ) + -(3 - p) = p by ring] at h
      exact h.symm
    field_simp [hsubpos.ne']
    ring_nf
    rw [← hrpow]
    ring


end VPFPChaos.Tracking.A2
