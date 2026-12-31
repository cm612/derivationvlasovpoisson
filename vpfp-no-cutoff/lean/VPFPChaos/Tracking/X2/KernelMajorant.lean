module

public import VPFPChaos.Tracking.X2.OmegaTail

/-!
# X2: a separable majorant for the close-pair kernel

This file bounds the pointwise close-pair weight used in `trkX2_Zstar` by a product of
one-dimensional kernel factors, as preparation for the finite spanning-forest moment estimate.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- `ofReal (a^p) = (ofReal a)^p` for `a > 0` and arbitrary real `p`. -/
lemma trkX2_ofReal_rpow_pos {a p : ℝ} (ha : 0 < a) :
    ENNReal.ofReal (a ^ p) = (ENNReal.ofReal a) ^ p :=
  (ENNReal.ofReal_rpow_of_pos ha).symm

/-- The pointwise weight between two positions, matching the summand of `trkX2_Zstar`. -/
noncomputable def trkX2_wpos (c : ℝ) (N : ℕ) (x y : Pos) : ℝ≥0∞ :=
  if ‖x - y‖ ≤ trkX2_R c N then
    (if ‖x - y‖ = 0 then 1 else
      min 1 (((N : ℝ≥0∞) * ENNReal.ofReal ‖x - y‖) ^ (-(3 / 2 : ℝ))))
  else 0

/-- The separable one-dimensional majorant of the kernel. -/
noncomputable def trkX2_phi (c : ℝ) (N : ℕ) (t : ℝ) : ℝ≥0∞ :=
  if |t| ≤ trkX2_R c N then
    (if t = 0 then 1 else min 1 (ENNReal.ofReal (((N : ℝ) * |t|) ^ (-(1 / 2 : ℝ)))))
  else 0

lemma trkX2_wpos_nonneg (c : ℝ) (N : ℕ) (x y : Pos) : 0 ≤ trkX2_wpos c N x y := by
  unfold trkX2_wpos
  split_ifs <;> simp

lemma trkX2_wpos_le_one (c : ℝ) (N : ℕ) (x y : Pos) : trkX2_wpos c N x y ≤ 1 := by
  unfold trkX2_wpos
  split_ifs with h1 h0
  · exact le_refl 1
  · exact min_le_left _ _
  · exact bot_le

lemma trkX2_wpos_symm (c : ℝ) (N : ℕ) (x y : Pos) :
    trkX2_wpos c N x y = trkX2_wpos c N y x := by
  unfold trkX2_wpos
  rw [norm_sub_rev]

lemma trkX2_norm_apply_le (z : Pos) (i : Fin 3) : |z i| ≤ ‖z‖ := by
  have h1 : ‖z i‖ ≤ ‖z‖ := PiLp.norm_apply_le z i
  simpa [Real.norm_eq_abs] using h1

/-- Cubing the one-dimensional factor recovers the three-dimensional exponent. -/
lemma trkX2_min_one_cube {a : ℝ} (ha : 0 < a) :
    (min 1 (ENNReal.ofReal (a ^ (-(1 / 2 : ℝ))))) ^ 3
      = min 1 (ENNReal.ofReal (a ^ (-(3 / 2 : ℝ)))) := by
  set x : ℝ≥0∞ := ENNReal.ofReal (a ^ (-(1 / 2 : ℝ))) with hx
  have hcpos : 0 < a ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos ha _
  have hcube : x ^ 3 = ENNReal.ofReal (a ^ (-(3 / 2 : ℝ))) := by
    have hx' : x = ENNReal.ofReal (a ^ (-(1 / 2 : ℝ))) := rfl
    rw [hx', ← ENNReal.rpow_natCast]
    rw [ENNReal.ofReal_rpow_of_pos hcpos]
    congr 1
    rw [← Real.rpow_mul ha.le]
    congr 1
    norm_num
  rw [← hcube]
  by_cases hx1 : x ≤ 1
  · rw [min_eq_right hx1]
    have hx3 : x ^ 3 ≤ 1 := by
      calc x ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (by positivity) hx1 3
        _ = 1 := by norm_num
    rw [min_eq_right hx3]
  · push_neg at hx1
    rw [min_eq_left hx1.le]
    have hx3 : (1 : ℝ≥0∞) ≤ x ^ 3 := by
      calc (1 : ℝ≥0∞) = 1 ^ 3 := by norm_num
        _ ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) hx1.le 3
    rw [min_eq_left hx3]
    norm_num

/-- Key pointwise domination: the 3D kernel is bounded by the product of three 1D kernels. -/
lemma trkX2_wpos_le_prod {c : ℝ} {N : ℕ} (hN : 0 < N) (x y : Pos) :
    trkX2_wpos c N x y ≤ ∏ i : Fin 3, trkX2_phi c N (x i - y i) := by
  by_cases hR : ‖x - y‖ ≤ trkX2_R c N
  · have hcoord : ∀ i : Fin 3, |(x - y) i| ≤ trkX2_R c N :=
      fun i => le_trans (trkX2_norm_apply_le (x - y) i) hR
    have hfactor : ∀ i : Fin 3,
        trkX2_phi c N (x i - y i) ≥
          (if ‖x - y‖ = 0 then (1 : ℝ≥0∞) else
            min 1 (ENNReal.ofReal (((N : ℝ) * ‖x - y‖) ^ (-(1 / 2 : ℝ))))) := by
      intro i
      have hdiff : x i - y i = (x - y) i := rfl
      rw [hdiff]
      unfold trkX2_phi
      rw [ite_eq_left (hcoord i)]
      by_cases hdi0 : (x - y) i = 0
      · rw [ite_eq_left hdi0]
        by_cases hd0 : ‖x - y‖ = 0
        · rw [ite_eq_left hd0]
        · rw [ite_eq_right hd0]
          exact min_le_left _ _
      · rw [ite_eq_right hdi0]
        have hspos : 0 < |(x - y) i| := abs_pos.mpr hdi0
        have hle : |(x - y) i| ≤ ‖x - y‖ := trkX2_norm_apply_le (x - y) i
        have hdpos : 0 < ‖x - y‖ := lt_of_lt_of_le hspos hle
        have hd0 : ‖x - y‖ ≠ 0 := hdpos.ne'
        rw [ite_eq_right hd0]
        refine min_le_min le_rfl ?_
        have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
        have hbase_le : (N : ℝ) * |(x - y) i| ≤ (N : ℝ) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_left hle hNpos.le
        have hbase_pos : 0 < (N : ℝ) * |(x - y) i| := mul_pos hNpos hspos
        have hrpow := Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le (by norm_num : (-(1/2:ℝ)) ≤ 0)
        exact ENNReal.ofReal_le_ofReal hrpow
    have hstep : trkX2_wpos c N x y ≤
        ∏ _i : Fin 3, (if ‖x - y‖ = 0 then (1 : ℝ≥0∞) else
            min 1 (ENNReal.ofReal (((N : ℝ) * ‖x - y‖) ^ (-(1 / 2 : ℝ))))) := by
      calc trkX2_wpos c N x y
          = (if ‖x - y‖ = 0 then 1 else
              min 1 (((N : ℝ≥0∞) * ENNReal.ofReal ‖x - y‖) ^ (-(3 / 2 : ℝ)))) := by
            unfold trkX2_wpos; exact ite_eq_left hR
        _ ≤ ∏ _i : Fin 3, (if ‖x - y‖ = 0 then (1 : ℝ≥0∞) else
              min 1 (ENNReal.ofReal (((N : ℝ) * ‖x - y‖) ^ (-(1 / 2 : ℝ))))) := by
            by_cases hd0 : ‖x - y‖ = 0
            · simp [hd0]
            · rw [ite_eq_right hd0]
              have hspos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
              have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
              have hbase : 0 < (N : ℝ) * ‖x - y‖ := mul_pos hNpos hspos
              have hrep : (((N : ℝ≥0∞) * ENNReal.ofReal ‖x - y‖) ^ (-(3 / 2 : ℝ)))
                  = ENNReal.ofReal (((N : ℝ) * ‖x - y‖) ^ (-(3 / 2 : ℝ))) := by
                have hmul : (N : ℝ≥0∞) * ENNReal.ofReal ‖x - y‖
                    = ENNReal.ofReal ((N : ℝ) * ‖x - y‖) := by
                  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
                rw [hmul, trkX2_ofReal_rpow_pos hbase]
              rw [hrep]
              have hprodif : (∏ _i : Fin 3,
                  (if ‖x - y‖ = 0 then (1 : ℝ≥0∞) else
                    min 1 (ENNReal.ofReal (((N : ℝ) * ‖x - y‖) ^ (-(1 / 2 : ℝ))))))
                  = ∏ _i : Fin 3,
                    min 1 (ENNReal.ofReal (((N : ℝ) * ‖x - y‖) ^ (-(1 / 2 : ℝ)))) := by
                apply Finset.prod_congr rfl
                intro i hi
                exact ite_eq_right hd0
              rw [hprodif]
              have h3 : (∏ _i : Fin 3,
                  min 1 (ENNReal.ofReal (((N : ℝ) * ‖x - y‖) ^ (-(1 / 2 : ℝ)))))
                  = (min 1 (ENNReal.ofReal (((N : ℝ) * ‖x - y‖) ^ (-(1 / 2 : ℝ))))) ^ 3 := by
                simp
              rw [h3]
              exact le_of_eq (trkX2_min_one_cube hbase).symm
    refine hstep.trans ?_
    apply Finset.prod_le_prod
    intro i hi
    exact hfactor i
  · unfold trkX2_wpos
    rw [ite_eq_right hR]
    exact zero_le


open MeasureTheory

/-- `trkX2_phi` is the `ofReal` of a real-valued function. -/
lemma trkX2_phi_eq_ofReal (c : ℝ) (N : ℕ) (t : ℝ) :
    trkX2_phi c N t = ENNReal.ofReal
      (if |t| ≤ trkX2_R c N then
        (if t = 0 then 1 else min 1 (((N : ℝ) * |t|) ^ (-(1 / 2 : ℝ))))
      else 0) := by
  unfold trkX2_phi
  split_ifs with h1 h0
  · simp [h0]
  · rw [ENNReal.ofReal_min]
    simp
  · simp

lemma trkX2_phi_le_one (c : ℝ) (N : ℕ) (t : ℝ) : trkX2_phi c N t ≤ 1 := by
  unfold trkX2_phi
  split_ifs with h1 h0
  · simp [h0]
  · exact min_le_left _ _
  · exact bot_le

/-- Pointwise majorant of `trkX2_phi` by a central indicator and two integrable tails. -/
lemma trkX2_phi_pointwise_le {c : ℝ} {N : ℕ} (hN : 0 < N) (t : ℝ) :
    trkX2_phi c N t ≤
      (Icc (-((N : ℝ)⁻¹)) ((N : ℝ)⁻¹)).indicator (fun _ : ℝ => (1 : ℝ≥0∞)) t
      + (Ioc ((N : ℝ)⁻¹) (trkX2_R c N)).indicator
          (fun t : ℝ => ENNReal.ofReal (((N : ℝ) * t) ^ (-(1 / 2 : ℝ)))) t
      + (Ico (-trkX2_R c N) (-((N : ℝ)⁻¹))).indicator
          (fun t : ℝ => ENNReal.ofReal (((N : ℝ) * (-t)) ^ (-(1 / 2 : ℝ)))) t := by
  set a : ℝ := (N : ℝ)⁻¹ with ha
  set R : ℝ := trkX2_R c N with hR
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have ha_pos : 0 < a := by rw [ha]; positivity
  have hNinv : (N : ℝ) * a = 1 := by
    rw [ha]; field_simp
  have hRHS_nonneg : 0 ≤
      (Ioc a R).indicator (fun t : ℝ => ENNReal.ofReal (((N : ℝ) * t) ^ (-(1 / 2 : ℝ)))) t
      + (Ico (-R) (-a)).indicator
          (fun t : ℝ => ENNReal.ofReal (((N : ℝ) * (-t)) ^ (-(1 / 2 : ℝ)))) t := by
    refine add_nonneg ?_ ?_
    · exact Set.indicator_nonneg (fun _ _ => zero_le) _
    · exact Set.indicator_nonneg (fun _ _ => zero_le) _
  by_cases h1 : |t| ≤ a
  · have hmem : t ∈ Icc (-a) a := Set.mem_Icc.mpr (abs_le.mp h1)
    rw [Set.indicator_of_mem hmem]
    exact le_trans (trkX2_phi_le_one c N t)
      (le_trans (le_add_right le_rfl) (le_add_right le_rfl))
  · have ha_lt : a < |t| := lt_of_not_ge h1
    by_cases h2 : |t| ≤ R
    · have ht0 : t ≠ 0 := by
        intro ht; rw [ht, abs_zero] at ha_lt; linarith
      have hnotmem1 : t ∉ Icc (-a) a := by
        intro hm; have := abs_le.mpr hm; linarith
      rw [Set.indicator_of_notMem hnotmem1]
      rcases lt_or_gt_of_ne ht0 with hneg | hpos
      · -- t < 0
        have ht_abs : |t| = -t := abs_of_neg hneg
        have hmem : t ∈ Ico (-R) (-a) := by
          rw [Set.mem_Ico]
          constructor <;> linarith [ha_lt, h2, ht_abs]
        have hnot2 : t ∉ Ioc a R := by
          intro hm; have := hm.1; linarith
        rw [Set.indicator_of_notMem hnot2, Set.indicator_of_mem hmem]
        have hbase_gt1 : 1 < (N : ℝ) * (-t) := by
          have : a < -t := by rw [ht_abs] at ha_lt; exact ha_lt
          calc 1 = (N : ℝ) * a := hNinv.symm
            _ < (N : ℝ) * (-t) := mul_lt_mul_of_pos_left this hNpos
        have hr_le1 : ((N : ℝ) * (-t)) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hbase_gt1.le (by norm_num)
        have hof_le1 : ENNReal.ofReal (((N : ℝ) * (-t)) ^ (-(1 / 2 : ℝ))) ≤ 1 := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hr_le1
        unfold trkX2_phi
        rw [ite_eq_left h2, ite_eq_right ht0, ht_abs]
        rw [min_eq_right hof_le1]
        simp
      · -- t > 0
        have ht_abs : |t| = t := abs_of_pos hpos
        have hmem : t ∈ Ioc a R := by
          rw [Set.mem_Ioc]
          constructor <;> linarith [ha_lt, h2, ht_abs]
        have hnot3 : t ∉ Ico (-R) (-a) := by
          intro hm; have := hm.2; linarith
        rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot3]
        have hbase_gt1 : 1 < (N : ℝ) * t := by
          have : a < t := by rw [ht_abs] at ha_lt; exact ha_lt
          calc 1 = (N : ℝ) * a := hNinv.symm
            _ < (N : ℝ) * t := mul_lt_mul_of_pos_left this hNpos
        have hr_le1 : ((N : ℝ) * t) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hbase_gt1.le (by norm_num)
        have hof_le1 : ENNReal.ofReal (((N : ℝ) * t) ^ (-(1 / 2 : ℝ))) ≤ 1 := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal hr_le1
        unfold trkX2_phi
        rw [ite_eq_left h2, ite_eq_right ht0, ht_abs]
        rw [min_eq_right hof_le1]
        simp
    · have hnot2 : t ∉ Ioc a R := by
        intro hm
        have htpos : 0 < t := lt_trans ha_pos hm.1
        apply h2
        rw [abs_of_pos htpos]
        exact hm.2
      have hnot3 : t ∉ Ico (-R) (-a) := by
        intro hm
        have htneg : t < 0 := lt_of_lt_of_le hm.2 (by linarith : -a ≤ 0)
        have habs : |t| = -t := abs_of_neg htneg
        apply h2
        rw [habs]
        linarith [hm.1]
      unfold trkX2_phi
      rw [ite_eq_right h2]
      rw [Set.indicator_of_notMem hnot2, Set.indicator_of_notMem hnot3]
      simp

end VPFPChaos.Tracking.X2
