module

public import RieszChaos.ProofsB.ECM1Kin

/-! # The subcritical power in the arclength bound -/
@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval

namespace RieszChaos.ProofsB

open RieszChaos.ProofsB.M6

set_option maxHeartbeats 700000 in
/-- Dyadic summation of the arclength near the spatial diagonal. -/
theorem zsr_arclength_rpow {y W : ℝ → Pos} {R Carc s t α : ℝ} (hα : 1 < α)
    (hR : 0 < R) (hCarc : 0 ≤ Carc) (hst : s ≤ t)
    (hFc : ContinuousOn (fun r : ℝ => ‖y r‖) (Set.Icc s t))
    (hWc : ContinuousOn (fun r : ℝ => ‖W r‖) (Set.Icc s t))
    (harc : ∀ σ : ℝ, 0 < σ →
      ∫ r in s..t, ‖W r‖ * (if ‖y r‖ ≤ σ then (1:ℝ) else 0) ≤ Carc * σ) :
    IntervalIntegrable (fun r => ‖W r‖ * min (R⁻¹ ^ α) (‖y r‖⁻¹ ^ α)) volume s t ∧
    ∫ r in s..t, ‖W r‖ * min (R⁻¹ ^ α) (‖y r‖⁻¹ ^ α) ≤ (Carc + 2 * Carc / (1 - (2:ℝ) ^ (1 - α))) * R ^ (1 - α) := by
  classical
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun r : ℝ => ‖y r‖) hFc
  have hFle : ∀ r ∈ Set.Icc s t, ‖y r‖ ≤ M := fun r hr => by
    have h := hM r hr
    rwa [norm_norm] at h
  have hM0 : 0 ≤ M := by
    have h := hM s ⟨le_rfl, hst⟩
    simp only [norm_norm] at h
    exact le_trans (norm_nonneg _) h
  obtain ⟨K, hKgt⟩ := exists_nat_gt (M / R)
  have hMK : M ≤ (2:ℝ)^K * R := by
    have hKR : M / R < (K : ℝ) := hKgt
    have hK2 : (K : ℝ) < (2:ℝ)^K := by exact_mod_cast (Nat.lt_two_pow_self (n := K))
    have h1 : M / R < (2:ℝ)^K := lt_trans hKR hK2
    have h2 := (div_lt_iff₀ hR).mp h1
    linarith
  obtain ⟨MW, hMW⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun r : ℝ => ‖W r‖) hWc
  have hWle : ∀ r ∈ Set.Icc s t, ‖W r‖ ≤ MW := fun r hr => by
    have h := hMW r hr
    rwa [norm_norm] at h
  have hMW0 : 0 ≤ MW := by
    have h := hMW s ⟨le_rfl, hst⟩
    simp only [norm_norm] at h
    exact le_trans (norm_nonneg _) h
  -- integrability of each dyadic indicator integrand
  have hint_ind : ∀ σ : ℝ, IntervalIntegrable
      (fun r : ℝ => ‖W r‖ * (if ‖y r‖ ≤ σ then (1:ℝ) else 0)) volume s t := by
    intro σ
    have hclosed : IsClosed (Set.Icc s t ∩ {r : ℝ | ‖y r‖ ≤ σ}) :=
      ContinuousOn.preimage_isClosed_of_isClosed (f := fun r : ℝ => ‖y r‖) hFc
        isClosed_Icc isClosed_Iic
    have hsm : AEStronglyMeasurable
        (fun r : ℝ => ‖W r‖ * (Set.Icc s t ∩ {r : ℝ | ‖y r‖ ≤ σ}).indicator
          (fun _ : ℝ => (1:ℝ)) r) (volume.restrict (Set.Icc s t)) :=
      (hWc.aestronglyMeasurable measurableSet_Icc).mul
        (aestronglyMeasurable_const.indicator hclosed.measurableSet)
    have hasm : AEStronglyMeasurable
        (fun r : ℝ => ‖W r‖ * (if ‖y r‖ ≤ σ then (1:ℝ) else 0))
        (volume.restrict (Set.Ioc s t)) := by
      have hsub : AEStronglyMeasurable
          (fun r : ℝ => ‖W r‖ * (Set.Icc s t ∩ {r : ℝ | ‖y r‖ ≤ σ}).indicator
            (fun _ : ℝ => (1:ℝ)) r) (volume.restrict (Set.Ioc s t)) :=
        hsm.mono_measure (Measure.restrict_mono (fun x (hx : x ∈ Set.Ioc s t) => (⟨le_of_lt hx.1, hx.2⟩ : x ∈ Set.Icc s t)) le_rfl)
      refine hsub.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hmem : r ∈ Set.Icc s t := ⟨le_of_lt hr.1, hr.2⟩
      have hind : (Set.Icc s t ∩ {r : ℝ | ‖y r‖ ≤ σ}).indicator (fun _ : ℝ => (1:ℝ)) r
          = if ‖y r‖ ≤ σ then (1:ℝ) else 0 := by
        by_cases h : ‖y r‖ ≤ σ
        · simp [Set.indicator, hmem, h]
        · have : r ∉ Set.Icc s t ∩ {r : ℝ | ‖y r‖ ≤ σ} := fun hm => h hm.2
          simp [Set.indicator, h, this]
      rw [hind]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    refine Integrable.of_bound hasm MW ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hmem : r ∈ Set.Icc s t := ⟨le_of_lt hr.1, hr.2⟩
    have h1 : ‖W r‖ ≤ MW := hWle r hmem
    have h2 : |if ‖y r‖ ≤ σ then (1:ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
    calc ‖‖W r‖ * (if ‖y r‖ ≤ σ then (1:ℝ) else 0)‖
        = ‖W r‖ * |if ‖y r‖ ≤ σ then (1:ℝ) else 0| := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
      _ ≤ MW * 1 := mul_le_mul h1 h2 (abs_nonneg _) hMW0
      _ = MW := mul_one _
  -- the pointwise dyadic majorant
  set big : ℝ → ℝ := fun r => ‖W r‖ * (R⁻¹ ^ α * (if ‖y r‖ ≤ R then (1:ℝ) else 0)
      + ∑ k ∈ Finset.range K, ((2:ℝ)^k * R)⁻¹ ^ α *
          (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0)) with hbigdef
  have hbig_unfold : big = fun r : ℝ =>
      R⁻¹ ^ α * (‖W r‖ * (if ‖y r‖ ≤ R then (1:ℝ) else 0))
      + ∑ k ∈ Finset.range K, ((2:ℝ)^k * R)⁻¹ ^ α *
          (‖W r‖ * (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0)) := by
    funext r
    rw [hbigdef]
    simp only [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro k _
      ring
  have hpt : ∀ r ∈ Set.Icc s t,
      ‖W r‖ * min (R⁻¹ ^ α) (‖y r‖⁻¹ ^ α) ≤ big r := by
    intro r hr
    have hFr : ‖y r‖ ≤ M := hFle r hr
    have hWnn : 0 ≤ ‖W r‖ := norm_nonneg _
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range K, ((2:ℝ)^k * R)⁻¹ ^ α *
        (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0) := by
      apply Finset.sum_nonneg
      intro k _
      apply mul_nonneg (by positivity)
      split_ifs <;> norm_num
    rw [hbigdef]
    refine mul_le_mul_of_nonneg_left ?_ hWnn
    by_cases hle : ‖y r‖ ≤ R
    · have h1 : min (R⁻¹ ^ α) (‖y r‖⁻¹ ^ α) ≤ R⁻¹ ^ α := min_le_left _ _
      have h2 : R⁻¹ ^ α * (if ‖y r‖ ≤ R then (1:ℝ) else 0) = R⁻¹ ^ α := by
        rw [if_pos hle, mul_one]
      rw [h2]
      have hfirst_nn : 0 ≤ R⁻¹ ^ α := by positivity
      linarith
    · push_neg at hle
      obtain ⟨k, hkK, hk1, hk2⟩ := m4_dyadic_shell_exists hR hle (le_trans hFr hMK)
      have hmin : min (R⁻¹ ^ α) (‖y r‖⁻¹ ^ α) = ‖y r‖⁻¹ ^ α := by
        apply min_eq_right
        exact Real.rpow_le_rpow (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ hR hle.le) (by linarith)
      rw [hmin]
      have hle1 : ‖y r‖⁻¹ ^ α ≤ ((2:ℝ)^k * R)⁻¹ ^ α := by
        refine Real.rpow_le_rpow (inv_nonneg.mpr (norm_nonneg _)) ?_ (by linarith)
        exact inv_anti₀ (by positivity) hk1.le
      have hterm : ((2:ℝ)^k * R)⁻¹ ^ α *
          (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0)
          = ((2:ℝ)^k * R)⁻¹ ^ α := by rw [if_pos hk2, mul_one]
      have hmemK : k ∈ Finset.range K := Finset.mem_range.mpr hkK
      have hsingle : ((2:ℝ)^k * R)⁻¹ ^ α
          ≤ ∑ j ∈ Finset.range K, ((2:ℝ)^j * R)⁻¹ ^ α *
              (if ‖y r‖ ≤ (2:ℝ)^(j+1) * R then (1:ℝ) else 0) := by
        rw [← hterm]
        apply Finset.single_le_sum (f := fun j => ((2:ℝ)^j * R)⁻¹ ^ α *
          (if ‖y r‖ ≤ (2:ℝ)^(j+1) * R then (1:ℝ) else 0))
        · intro j _
          apply mul_nonneg (by positivity)
          split_ifs <;> norm_num
        · exact hmemK
      have hfirst_nn : 0 ≤ R⁻¹ ^ α * (if ‖y r‖ ≤ R then (1:ℝ) else 0) := by
        apply mul_nonneg (by positivity)
        split_ifs <;> norm_num
      calc ‖y r‖⁻¹ ^ α ≤ ((2:ℝ)^k * R)⁻¹ ^ α := hle1
        _ ≤ ∑ j ∈ Finset.range K, ((2:ℝ)^j * R)⁻¹ ^ α *
              (if ‖y r‖ ≤ (2:ℝ)^(j+1) * R then (1:ℝ) else 0) := hsingle
        _ ≤ R⁻¹ ^ α * (if ‖y r‖ ≤ R then (1:ℝ) else 0)
              + ∑ j ∈ Finset.range K, ((2:ℝ)^j * R)⁻¹ ^ α *
                  (if ‖y r‖ ≤ (2:ℝ)^(j+1) * R then (1:ℝ) else 0) := by linarith
  -- integrability and evaluation of the majorant integral
  have hbig_int : IntervalIntegrable big volume s t := by
    have h1 : IntervalIntegrable (fun r : ℝ =>
        R⁻¹ ^ α * (‖W r‖ * (if ‖y r‖ ≤ R then (1:ℝ) else 0))) volume s t :=
      (hint_ind R).const_mul _
    have h2 : IntervalIntegrable (fun r : ℝ =>
        ∑ k ∈ Finset.range K, ((2:ℝ)^k * R)⁻¹ ^ α *
          (‖W r‖ * (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0))) volume s t := by
      have h := IntervalIntegrable.sum (μ := volume) (a := s) (b := t) (Finset.range K)
        (f := fun k r => ((2:ℝ)^k * R)⁻¹ ^ α *
          (‖W r‖ * (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0)))
        (fun k _ => (hint_ind ((2:ℝ)^(k+1) * R)).const_mul _)
      have hfun : (∑ k ∈ Finset.range K, fun r : ℝ => ((2:ℝ)^k * R)⁻¹ ^ α *
          (‖W r‖ * (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0)))
          = fun r : ℝ => ∑ k ∈ Finset.range K, ((2:ℝ)^k * R)⁻¹ ^ α *
              (‖W r‖ * (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0)) := by
        funext r
        rw [Finset.sum_apply]
      rwa [hfun] at h
    have := h1.add h2
    rw [hbig_unfold]; exact this
  have hG_int : IntervalIntegrable
      (fun r : ℝ => ‖W r‖ * min (R⁻¹ ^ α) (‖y r‖⁻¹ ^ α)) volume s t := by
    have hmeas : AEStronglyMeasurable
        (fun r : ℝ => ‖W r‖ * min (R⁻¹ ^ α) (‖y r‖⁻¹ ^ α))
        (volume.restrict (Set.Ioc s t)) := by
      have hWm : AEStronglyMeasurable (fun r : ℝ => ‖W r‖) (volume.restrict (Set.Ioc s t)) :=
        (hWc.mono (fun x (hx : x ∈ Set.Ioc s t) => (⟨le_of_lt hx.1, hx.2⟩ : x ∈ Set.Icc s t))).aestronglyMeasurable measurableSet_Ioc
      have hminm : AEStronglyMeasurable
          (fun r : ℝ => min (R⁻¹ ^ α) (‖y r‖⁻¹ ^ α)) (volume.restrict (Set.Ioc s t)) := by
        have h1 : AEStronglyMeasurable (fun r : ℝ => ‖y r‖) (volume.restrict (Set.Ioc s t)) :=
          (hFc.mono (fun x (hx : x ∈ Set.Ioc s t) => (⟨le_of_lt hx.1, hx.2⟩ : x ∈ Set.Icc s t))).aestronglyMeasurable measurableSet_Ioc
        have hm1 : Measurable (fun t : ℝ => t⁻¹) := measurable_id.inv
        have hφ : Measurable (fun t : ℝ => min (R⁻¹ ^ α) (t⁻¹ ^ α)) := by
          have h2 : Measurable (fun t : ℝ => t⁻¹ ^ α) :=
            (Real.continuous_rpow_const (by linarith : 0 ≤ α)).measurable.comp hm1
          exact measurable_const.min h2
        exact (hφ.comp_aemeasurable h1.aemeasurable).aestronglyMeasurable
      exact hWm.mul hminm
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    refine Integrable.of_bound hmeas (MW * R⁻¹ ^ α) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hmem : r ∈ Set.Icc s t := ⟨le_of_lt hr.1, hr.2⟩
    have h1 : ‖W r‖ ≤ MW := hWle r hmem
    have h2 : |min (R⁻¹ ^ α) (‖y r‖⁻¹ ^ α)| ≤ R⁻¹ ^ α := by
      rw [abs_of_nonneg (le_min (by positivity) (by positivity))]
      exact min_le_left _ _
    have h3 : 0 ≤ R⁻¹ ^ α := by positivity
    calc ‖‖W r‖ * min (R⁻¹ ^ α) (‖y r‖⁻¹ ^ α)‖
        = ‖W r‖ * |min (R⁻¹ ^ α) (‖y r‖⁻¹ ^ α)| := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
      _ ≤ MW * R⁻¹ ^ α := mul_le_mul h1 h2 (abs_nonneg _) hMW0
  have hmono : ∫ r in s..t, ‖W r‖ * min (R⁻¹ ^ α) (‖y r‖⁻¹ ^ α) ≤ ∫ r in s..t, big r := by
    refine intervalIntegral.integral_mono_on hst hG_int hbig_int (fun r hr => ?_)
    exact hpt r hr
  -- compute the majorant integral
  have hbig_eq : ∫ r in s..t, big r
      = R⁻¹ ^ α * (∫ r in s..t, ‖W r‖ * (if ‖y r‖ ≤ R then (1:ℝ) else 0))
        + ∑ k ∈ Finset.range K, ((2:ℝ)^k * R)⁻¹ ^ α *
            (∫ r in s..t, ‖W r‖ * (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0)) := by
    have h1 : ∫ r in s..t, big r
        = (∫ r in s..t, R⁻¹ ^ α * (‖W r‖ * (if ‖y r‖ ≤ R then (1:ℝ) else 0)))
          + ∫ r in s..t, (fun r : ℝ => ∑ k ∈ Finset.range K, ((2:ℝ)^k * R)⁻¹ ^ α *
              (‖W r‖ * (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0))) r := by
      have h1 : IntervalIntegrable (fun r : ℝ =>
          R⁻¹ ^ α * (‖W r‖ * (if ‖y r‖ ≤ R then (1:ℝ) else 0))) volume s t :=
        (hint_ind R).const_mul _
      have h2 : IntervalIntegrable (fun r : ℝ =>
          ∑ k ∈ Finset.range K, ((2:ℝ)^k * R)⁻¹ ^ α *
            (‖W r‖ * (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0))) volume s t := by
        have h := IntervalIntegrable.sum (μ := volume) (a := s) (b := t) (Finset.range K)
          (f := fun k r => ((2:ℝ)^k * R)⁻¹ ^ α *
            (‖W r‖ * (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0)))
          (fun k _ => (hint_ind ((2:ℝ)^(k+1) * R)).const_mul _)
        have hfun : (∑ k ∈ Finset.range K, fun r : ℝ => ((2:ℝ)^k * R)⁻¹ ^ α *
            (‖W r‖ * (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0)))
            = fun r : ℝ => ∑ k ∈ Finset.range K, ((2:ℝ)^k * R)⁻¹ ^ α *
                (‖W r‖ * (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0)) := by
          funext r
          rw [Finset.sum_apply]
        rwa [hfun] at h
      have := intervalIntegral.integral_add h1 h2
      rw [hbig_unfold]; exact this
    rw [h1, intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_finsetSum (fun k _ => (hint_ind ((2:ℝ)^(k+1) * R)).const_mul _)]
    apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul]
  let q : ℝ := (2:ℝ) ^ (1 - α)
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeom : ∑ k ∈ Finset.range K, q ^ k ≤ 1 / (1-q) := by
    rw [one_div, ← tsum_geometric_of_lt_one hq.le hq1]
    exact (summable_geometric_of_lt_one hq.le hq1).sum_le_tsum _ (fun _ _ => by positivity)
  have hscale (r : ℝ) (hr : 0 < r) : r⁻¹ ^ α * r = r ^ (1 - α) := by
    rw [← Real.rpow_neg_eq_inv_rpow, show 1 - α = -α + 1 by ring, Real.rpow_add_one hr.ne']
  have hpow (k : ℕ) : ((2:ℝ)^k * R) ^ (1-α) = q ^ k * R ^ (1-α) := by
    rw [Real.mul_rpow (by positivity) hR.le, ← Real.rpow_natCast_mul (by norm_num),
      mul_comm (k:ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hsum_bound : ∑ k ∈ Finset.range K, ((2:ℝ)^k * R)⁻¹ ^ α *
        (∫ r in s..t, ‖W r‖ * (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0))
      ≤ (2 * Carc * R ^ (1-α)) * (1 / (1-q)) := by
    have hstep (k : ℕ) :
        ((2:ℝ)^k * R)⁻¹ ^ α *
          (∫ r in s..t, ‖W r‖ * (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0))
        ≤ (2 * Carc * R ^ (1-α)) * q ^ k := by
      have hb := harc ((2:ℝ)^(k+1) * R) (by positivity)
      refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
      rw [pow_succ]
      calc
        _ = 2 * Carc * ((((2:ℝ)^k * R)⁻¹ ^ α) * ((2:ℝ)^k * R)) := by ring
        _ = _ := by rw [hscale _ (by positivity), hpow]; ring
    exact (Finset.sum_le_sum (fun k _ => hstep k)).trans
      (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hgeom (by positivity))
  have hfirst : R⁻¹ ^ α *
        (∫ r in s..t, ‖W r‖ * (if ‖y r‖ ≤ R then (1:ℝ) else 0)) ≤ Carc * R ^ (1-α) :=
    (mul_le_mul_of_nonneg_left (harc R hR) (by positivity)).trans_eq (by
      rw [mul_comm Carc R, ← mul_assoc, hscale R hR, mul_comm])
  rw [hbig_eq] at hmono
  exact ⟨hG_int, hmono.trans ((add_le_add hfirst hsum_bound).trans_eq (by
    change _ = (Carc + 2 * Carc / (1 - q)) * R ^ (1-α)
    ring))⟩

#print axioms zsr_arclength_rpow

end RieszChaos.ProofsB
