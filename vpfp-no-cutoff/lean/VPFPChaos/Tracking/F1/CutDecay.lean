module

public import VPFPChaos.Tracking.F1.CutRadial

/-!
# Block F1: decay-profile integrals for the truncated kernel

This file proves integrability of the near radial moments, the decay-profile bound
`r^2 (1+r^2)^{-m/2}` for `m > 3`, and the corresponding volume lintegral bound used in the
moment estimates.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The decay-profile radial integral is integrable and bounded uniformly in `m > 3`. -/
private lemma trkF1_decay_bound (m : ℝ) (hm : 3 < m) :
    IntegrableOn (fun r : ℝ => r ^ 2 * (1 + r ^ 2) ^ (-(m / 2))) (Ioi (0 : ℝ)) volume ∧
    (∫ r in Ioi (0 : ℝ), r ^ 2 * (1 + r ^ 2) ^ (-(m / 2))) ≤ 1 / 3 + 1 / (m - 3) := by
  let f : ℝ → ℝ := fun r => r ^ 2 * (1 + r ^ 2) ^ (-(m / 2))
  let g : ℝ → ℝ := fun r => if r ≤ 1 then r ^ 2 else r ^ (2 - m)
  have hf_nn : ∀ r, 0 ≤ f r := by
    intro r
    exact mul_nonneg (sq_nonneg r) (Real.rpow_nonneg (by positivity) _)
  have hfg : ∀ r ∈ Ioi (0 : ℝ), f r ≤ g r := by
    intro r hr
    have hr0 : 0 < r := hr
    have hmono : -(m / 2) ≤ 0 := by linarith
    by_cases hr1 : r ≤ 1
    · have hbound : (1 + r ^ 2) ^ (-(m / 2)) ≤ 1 := by
        have h := Real.rpow_le_rpow_of_nonpos (x := (1 : ℝ)) (y := 1 + r ^ 2)
          (z := -(m / 2)) one_pos (by nlinarith [sq_nonneg r]) hmono
        simpa using h
      simp only [g, ite_eq_left hr1]
      exact mul_le_of_le_one_right (sq_nonneg r) hbound
    · have hr1' : 1 < r := lt_of_not_ge hr1
      have hr2pos : (0 : ℝ) < r ^ 2 := by positivity
      have hbound : (1 + r ^ 2) ^ (-(m / 2)) ≤ r ^ (-m) := by
        have h := Real.rpow_le_rpow_of_nonpos (x := r ^ 2) (y := 1 + r ^ 2)
          (z := -(m / 2)) hr2pos (by nlinarith [sq_nonneg r]) hmono
        have hrew : (r ^ 2) ^ (-(m / 2)) = r ^ (-m) := by
          rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]
          congr 1; ring
        simpa [hrew] using h
      simp only [g, ite_eq_right hr1]
      calc f r = r ^ 2 * (1 + r ^ 2) ^ (-(m / 2)) := rfl
        _ ≤ r ^ 2 * r ^ (-m) := mul_le_mul_of_nonneg_left hbound (sq_nonneg r)
        _ = r ^ (2 - m) := by
            rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr0]
            congr 1
  have hg1 : IntegrableOn g (Ioc (0 : ℝ) 1) volume := by
    have hcongr : Set.EqOn g (fun r : ℝ => r ^ 2) (Ioc 0 1) := by
      intro r hr
      simp only [g, ite_eq_left hr.2]
    have hint : IntegrableOn (fun r : ℝ => r ^ 2) (Ioc (0 : ℝ) 1) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact intervalIntegral.intervalIntegrable_pow 2
    exact hint.congr_fun hcongr.symm measurableSet_Ioc
  have hg2 : IntegrableOn g (Ioi (1 : ℝ)) volume := by
    have hcongr : Set.EqOn g (fun r : ℝ => r ^ (2 - m)) (Ioi 1) := by
      intro r hr
      have hr1 : ¬ r ≤ 1 := not_le_of_gt hr
      simp only [g, ite_eq_right hr1]
    have hint : IntegrableOn (fun r : ℝ => r ^ (2 - m)) (Ioi (1 : ℝ)) volume := by
      have h := integrableOn_Ioi_rpow_of_lt (a := 2 - m) (c := 1) (by linarith) one_pos
      simpa using h
    exact hint.congr_fun hcongr.symm measurableSet_Ioi
  have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := by
    ext r; simp only [mem_Ioi, mem_Ioc, mem_union]
    constructor
    · intro hr
      by_cases h1 : r ≤ 1
      · exact Or.inl ⟨hr, h1⟩
      · exact Or.inr (lt_of_not_ge h1)
    · rintro (h | h)
      · exact h.1
      · linarith
  have hg : IntegrableOn g (Ioi (0 : ℝ)) volume := by
    rw [hunion]
    exact hg1.union hg2
  have hcont_f : Continuous f := by
    have hbase : Continuous (fun r : ℝ => 1 + r ^ 2) := by fun_prop
    have hpow : Continuous (fun r : ℝ => (1 + r ^ 2) ^ (m / 2)) :=
      (Real.continuous_rpow_const (q := m / 2) (by linarith : (0 : ℝ) ≤ m / 2)).comp hbase
    have hinv : Continuous (fun r : ℝ => ((1 + r ^ 2) ^ (m / 2))⁻¹) :=
      hpow.inv₀ fun r => by positivity
    have heq : f = fun r : ℝ => r ^ 2 * ((1 + r ^ 2) ^ (m / 2))⁻¹ := by
      funext r
      simp only [f]
      rw [Real.rpow_neg (by positivity)]
    rw [heq]
    exact (continuous_id.pow 2).mul hinv
  have hf_meas : AEStronglyMeasurable f ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))) :=
    hcont_f.continuousOn.aestronglyMeasurable measurableSet_Ioi
  have hf : IntegrableOn f (Ioi (0 : ℝ)) volume := by
    have hg' : Integrable g ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))) := hg
    refine hg'.mono' hf_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn r)]
    exact hfg r hr
  have hle : ∫ r in Ioi (0 : ℝ), f r ≤ ∫ r in Ioi (0 : ℝ), g r :=
    setIntegral_mono_on hf hg measurableSet_Ioi hfg
  have hG1 : ∫ r in Ioc (0 : ℝ) 1, g r = (1 : ℝ) / 3 := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hcongr : Set.EqOn g (fun r : ℝ => r ^ 2) (Set.uIcc (0 : ℝ) 1) := by
      intro r hr
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
      simp only [g, ite_eq_left hr.2]
    rw [intervalIntegral.integral_congr hcongr]
    rw [integral_pow]
    norm_num
  have hG2 : ∫ r in Ioi (1 : ℝ), g r = 1 / (m - 3) := by
    have hcongr : Set.EqOn g (fun r : ℝ => r ^ (2 - m)) (Ioi 1) := by
      intro r hr
      have hr1 : ¬ r ≤ 1 := not_le_of_gt hr
      simp only [g, ite_eq_right hr1]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    rw [integral_Ioi_rpow_of_lt (a := 2 - m) (c := 1) (by linarith) one_pos]
    have h1 : (1 : ℝ) ^ (2 - m + 1) = 1 := Real.one_rpow _
    rw [h1]
    have h3 : (2 - m + 1) ≠ 0 := by linarith
    have h3' : (m - 3) ≠ 0 := by linarith
    field_simp [h3, h3']
    ring
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi (1 : ℝ)) := by
    rw [Set.disjoint_left]
    intro r h1 h2
    exact (not_lt_of_ge h1.2) h2
  have hsum : ∫ r in Ioi (0 : ℝ), g r =
      (∫ r in Ioc (0 : ℝ) 1, g r) + ∫ r in Ioi (1 : ℝ), g r := by
    rw [hunion]
    exact setIntegral_union hdisj measurableSet_Ioi hg1 hg2
  refine ⟨hf, ?_⟩
  calc ∫ r in Ioi (0 : ℝ), r ^ 2 * (1 + r ^ 2) ^ (-(m / 2))
      = ∫ r in Ioi (0 : ℝ), f r := rfl
    _ ≤ ∫ r in Ioi (0 : ℝ), g r := hle
    _ = (∫ r in Ioc (0 : ℝ) 1, g r) + ∫ r in Ioi (1 : ℝ), g r := hsum
    _ = 1 / 3 + 1 / (m - 3) := by rw [hG1, hG2]


/-- Integrability of the radial moment density of the near profile. -/
lemma trkF1_cutNear_integrable (N k : ℕ) (hN : 0 < N)
    (hk : k = 1 ∨ k = 2 ∨ k = 4) :
    IntegrableOn (fun r : ℝ => r ^ 2 * trkF1_cutNear N k r) (Ioi (0 : ℝ)) volume := by
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNr0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hm : Measurable (fun r : ℝ => r ^ 2 * trkF1_cutNear N k r) :=
    (measurable_id.pow_const 2).mul (trkF1_cutNear_measurable N k)
  have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := by
    ext r; simp only [mem_Ioi, mem_Ioc, mem_union]
    constructor
    · intro hr
      by_cases h1 : r ≤ 1
      · exact Or.inl ⟨hr, h1⟩
      · exact Or.inr (lt_of_not_ge h1)
    · rintro (h | h)
      · exact h.1
      · linarith
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hfin : (volume : Measure ℝ) (Ioc (0 : ℝ) 1) < ⊤ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    refine IntegrableOn.of_bound hfin hm.aestronglyMeasurable ((N : ℝ) ^ 3 + 1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (sq_nonneg r) (trkF1_cutNear_nonneg hN k r))]
    have hcut : trkF1_cutNear N k r = (min r⁻¹ (N : ℝ)) ^ k := by
      unfold trkF1_cutNear
      rw [ite_eq_left ⟨hr.1, hr.2⟩]
    rw [hcut]
    have hr0 : 0 < r := hr.1
    rcases hk with rfl | rfl | rfl
    · have hmin : min r⁻¹ (N : ℝ) ≤ r⁻¹ := min_le_left _ _
      have h1 : r ^ 2 * (min r⁻¹ (N : ℝ)) ^ 1 ≤ r ^ 2 * (r⁻¹) ^ 1 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (le_min (inv_nonneg.mpr hr0.le) hNr0.le) hmin 1) (sq_nonneg r)
      have h2 : r ^ 2 * (r⁻¹) ^ 1 = r := by field_simp [hr0.ne']
      have h3 : r ≤ 1 := hr.2
      have h4 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := by
        calc (1 : ℝ) = 1 ^ 3 := by norm_num
          _ ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hNr 3
      linarith
    · have hmin : min r⁻¹ (N : ℝ) ≤ r⁻¹ := min_le_left _ _
      have h1 : r ^ 2 * (min r⁻¹ (N : ℝ)) ^ 2 ≤ r ^ 2 * (r⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (le_min (inv_nonneg.mpr hr0.le) hNr0.le) hmin 2) (sq_nonneg r)
      have h2 : r ^ 2 * (r⁻¹) ^ 2 = 1 := by field_simp [hr0.ne']
      have h4 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := by
        calc (1 : ℝ) = 1 ^ 3 := by norm_num
          _ ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hNr 3
      linarith
    · by_cases hsmall : r ≤ (N : ℝ)⁻¹
      · have hmin : min r⁻¹ (N : ℝ) = (N : ℝ) := by
          apply min_eq_right
          have : (N : ℝ) ≤ r⁻¹ := by
            rw [le_inv_comm₀ hNr0 hr0]
            simpa [one_div] using hsmall
          exact this
        rw [hmin]
        have hsq : r ^ 2 ≤ ((N : ℝ)⁻¹) ^ 2 := pow_le_pow_left₀ hr0.le hsmall 2
        calc r ^ 2 * (N : ℝ) ^ 4 ≤ ((N : ℝ)⁻¹) ^ 2 * (N : ℝ) ^ 4 :=
              mul_le_mul_of_nonneg_right hsq (pow_nonneg hNr0.le 4)
          _ = (N : ℝ) ^ 2 := by field_simp [hNr0.ne']
          _ ≤ (N : ℝ) ^ 3 + 1 := by nlinarith [pow_nonneg hNr0.le 3]
      · have hlarge : (N : ℝ)⁻¹ ≤ r := le_of_not_ge hsmall
        have hmin : min r⁻¹ (N : ℝ) = r⁻¹ := by
          apply min_eq_left
          rw [inv_le_comm₀ hr0 hNr0]
          simpa [one_div] using hlarge
        rw [hmin]
        have hrinv : r⁻¹ ≤ (N : ℝ) := by
          rw [inv_le_comm₀ hr0 hNr0]
          simpa [one_div] using hlarge
        have hrinv2 : (r⁻¹) ^ 2 ≤ (N : ℝ) ^ 2 :=
          pow_le_pow_left₀ (inv_nonneg.mpr hr0.le) hrinv 2
        calc r ^ 2 * (r⁻¹) ^ 4 = (r⁻¹) ^ 2 := by
              field_simp [hr0.ne']
          _ ≤ (N : ℝ) ^ 2 := hrinv2
          _ ≤ (N : ℝ) ^ 3 + (1 : ℝ) := by
              have hN3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := by
                calc (1 : ℝ) = 1 ^ 3 := by norm_num
                  _ ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hNr 3
              have hN3' : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by
                calc (N : ℝ) ^ 2 = (N : ℝ) ^ 2 * 1 := by ring
                  _ ≤ (N : ℝ) ^ 2 * (N : ℝ) :=
                      mul_le_mul_of_nonneg_left hNr (sq_nonneg _)
                  _ = (N : ℝ) ^ 3 := by ring
              linarith
  · -- r > 1: the profile vanishes
    have hzero : ∀ r ∈ Ioi (1 : ℝ), (fun r : ℝ => r ^ 2 * trkF1_cutNear N k r) r = 0 := by
      intro r hr
      have hnot : ¬ (0 < r ∧ r ≤ 1) := fun h => not_le_of_gt hr h.2
      have hc : trkF1_cutNear N k r = 0 := by
        unfold trkF1_cutNear; rw [ite_eq_right hnot]
      simp [hc]
    have h0 : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioi (1 : ℝ)) volume := integrableOn_zero
    exact h0.congr_fun (fun r hr => (hzero r hr).symm) measurableSet_Ioi


/-- Volume of the unit ball constant is nonnegative. -/
lemma trkF1_unitBall_real_nonneg :
    0 ≤ volume.real (Metric.ball (0 : Pos) 1) := measureReal_nonneg

/-- The decay-profile integral over `ℝ³` is finite and bounded uniformly in `m > 3`. -/
lemma trkF1_decay_volume_le (m : ℝ) (hm : 3 < m) :
    (∫⁻ y : Pos, ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(m / 2))) ∂volume)
      ≤ ENNReal.ofReal (3 * volume.real (Metric.ball (0 : Pos) 1)
          * (1 / 3 + 1 / (m - 3))) := by
  have hdec := trkF1_decay_bound m hm
  have hmeas : Measurable (fun r : ℝ => (1 + r ^ 2) ^ (-(m / 2))) := by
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
  have hnn : ∀ r : ℝ, 0 ≤ (1 + r ^ 2) ^ (-(m / 2)) := fun r => Real.rpow_nonneg (by positivity) _
  have hrad := trkF1_radial_lintegral (fun r : ℝ => (1 + r ^ 2) ^ (-(m / 2))) hmeas hnn hdec.1
  -- rewrite the radial lintegral as a radial integral
  have hrip : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * (1 + r ^ 2) ^ (-(m / 2))) =
      ENNReal.ofReal (∫ r in Ioi (0 : ℝ), r ^ 2 * (1 + r ^ 2) ^ (-(m / 2))) := by
    (symm; exact ofReal_integral_eq_lintegral_ofReal hdec.1
      (Filter.Eventually.of_forall fun r => mul_nonneg (sq_nonneg r) (hnn r)))
  calc (∫⁻ y : Pos, ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(m / 2))) ∂volume)
      = ENNReal.ofReal (3 * volume.real (Metric.ball (0 : Pos) 1)) *
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2 * (1 + r ^ 2) ^ (-(m / 2))) := hrad
    _ = ENNReal.ofReal (3 * volume.real (Metric.ball (0 : Pos) 1)) *
          ENNReal.ofReal (∫ r in Ioi (0 : ℝ), r ^ 2 * (1 + r ^ 2) ^ (-(m / 2))) := by rw [hrip]
    _ = ENNReal.ofReal (3 * volume.real (Metric.ball (0 : Pos) 1)
          * ∫ r in Ioi (0 : ℝ), r ^ 2 * (1 + r ^ 2) ^ (-(m / 2))) := by
        rw [← ENNReal.ofReal_mul (by
          have := trkF1_unitBall_real_nonneg; positivity)]
    _ ≤ ENNReal.ofReal (3 * volume.real (Metric.ball (0 : Pos) 1)
          * (1 / 3 + 1 / (m - 3))) := by
        apply ENNReal.ofReal_le_ofReal
        have hV := trkF1_unitBall_real_nonneg
        gcongr
        exact hdec.2

end VPFPChaos.Tracking.F1
