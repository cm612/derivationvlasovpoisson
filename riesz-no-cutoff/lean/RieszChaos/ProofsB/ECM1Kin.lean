module
public import RieszChaos.ProofsB.ECM1Arclen

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.M6

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- Dyadic shell selection: if `R < a ≤ 2^K R`, there is `k < K` with
`2^k R < a ≤ 2^{k+1} R`. -/
lemma m4_dyadic_shell_exists {R : ℝ} (hR : 0 < R) {a : ℝ} {K : ℕ}
    (hgt : R < a) (hle : a ≤ (2:ℝ)^K * R) :
    ∃ k < K, (2:ℝ)^k * R < a ∧ a ≤ (2:ℝ)^(k+1) * R := by
  induction K with
  | zero =>
    simp only [pow_zero, one_mul] at hle
    linarith
  | succ K ih =>
    by_cases h : a ≤ (2:ℝ)^K * R
    · obtain ⟨k, hk, h1, h2⟩ := ih h
      exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
    · push_neg at h
      exact ⟨K, Nat.lt_succ_self K, h, hle⟩

/-- **Dyadic kinematic bound.**  If `∫ ‖W‖ 1_{‖y‖≤σ} ≤ C σ` for every `σ > 0`,
then `∫ ‖W‖ min (R⁻²) (‖y‖⁻²) ≤ 6 C / R`. -/
theorem m4_kin_bound {y W : ℝ → Pos} {R Carc s t : ℝ}
    (hR : 0 < R) (hCarc : 0 ≤ Carc) (hst : s ≤ t)
    (hFc : ContinuousOn (fun r : ℝ => ‖y r‖) (Set.Icc s t))
    (hWc : ContinuousOn (fun r : ℝ => ‖W r‖) (Set.Icc s t))
    (harc : ∀ σ : ℝ, 0 < σ →
      ∫ r in s..t, ‖W r‖ * (if ‖y r‖ ≤ σ then (1:ℝ) else 0) ≤ Carc * σ) :
    ∫ r in s..t, ‖W r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2) ≤ 6 * Carc / R := by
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
  set big : ℝ → ℝ := fun r => ‖W r‖ * (R⁻¹ ^ 2 * (if ‖y r‖ ≤ R then (1:ℝ) else 0)
      + ∑ k ∈ Finset.range K, ((2:ℝ)^k * R)⁻¹ ^ 2 *
          (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0)) with hbigdef
  have hbig_unfold : big = fun r : ℝ =>
      R⁻¹ ^ 2 * (‖W r‖ * (if ‖y r‖ ≤ R then (1:ℝ) else 0))
      + ∑ k ∈ Finset.range K, ((2:ℝ)^k * R)⁻¹ ^ 2 *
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
      ‖W r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2) ≤ big r := by
    intro r hr
    have hFr : ‖y r‖ ≤ M := hFle r hr
    have hWnn : 0 ≤ ‖W r‖ := norm_nonneg _
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range K, ((2:ℝ)^k * R)⁻¹ ^ 2 *
        (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0) := by
      apply Finset.sum_nonneg
      intro k _
      apply mul_nonneg (by positivity)
      split_ifs <;> norm_num
    rw [hbigdef]
    refine mul_le_mul_of_nonneg_left ?_ hWnn
    by_cases hle : ‖y r‖ ≤ R
    · have h1 : min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2) ≤ R⁻¹ ^ 2 := min_le_left _ _
      have h2 : R⁻¹ ^ 2 * (if ‖y r‖ ≤ R then (1:ℝ) else 0) = R⁻¹ ^ 2 := by
        rw [if_pos hle, mul_one]
      rw [h2]
      have hfirst_nn : 0 ≤ R⁻¹ ^ 2 := by positivity
      linarith
    · push_neg at hle
      obtain ⟨k, hkK, hk1, hk2⟩ := m4_dyadic_shell_exists hR hle (le_trans hFr hMK)
      have hmin : min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2) = ‖y r‖⁻¹ ^ 2 := by
        apply min_eq_right
        exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ hR hle.le) 2
      rw [hmin]
      have hle1 : ‖y r‖⁻¹ ^ 2 ≤ ((2:ℝ)^k * R)⁻¹ ^ 2 := by
        refine pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) ?_ 2
        exact inv_anti₀ (by positivity) hk1.le
      have hterm : ((2:ℝ)^k * R)⁻¹ ^ 2 *
          (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0)
          = ((2:ℝ)^k * R)⁻¹ ^ 2 := by rw [if_pos hk2, mul_one]
      have hmemK : k ∈ Finset.range K := Finset.mem_range.mpr hkK
      have hsingle : ((2:ℝ)^k * R)⁻¹ ^ 2
          ≤ ∑ j ∈ Finset.range K, ((2:ℝ)^j * R)⁻¹ ^ 2 *
              (if ‖y r‖ ≤ (2:ℝ)^(j+1) * R then (1:ℝ) else 0) := by
        rw [← hterm]
        apply Finset.single_le_sum (f := fun j => ((2:ℝ)^j * R)⁻¹ ^ 2 *
          (if ‖y r‖ ≤ (2:ℝ)^(j+1) * R then (1:ℝ) else 0))
        · intro j _
          apply mul_nonneg (by positivity)
          split_ifs <;> norm_num
        · exact hmemK
      have hfirst_nn : 0 ≤ R⁻¹ ^ 2 * (if ‖y r‖ ≤ R then (1:ℝ) else 0) := by
        apply mul_nonneg (by positivity)
        split_ifs <;> norm_num
      calc ‖y r‖⁻¹ ^ 2 ≤ ((2:ℝ)^k * R)⁻¹ ^ 2 := hle1
        _ ≤ ∑ j ∈ Finset.range K, ((2:ℝ)^j * R)⁻¹ ^ 2 *
              (if ‖y r‖ ≤ (2:ℝ)^(j+1) * R then (1:ℝ) else 0) := hsingle
        _ ≤ R⁻¹ ^ 2 * (if ‖y r‖ ≤ R then (1:ℝ) else 0)
              + ∑ j ∈ Finset.range K, ((2:ℝ)^j * R)⁻¹ ^ 2 *
                  (if ‖y r‖ ≤ (2:ℝ)^(j+1) * R then (1:ℝ) else 0) := by linarith
  -- integrability and evaluation of the majorant integral
  have hbig_int : IntervalIntegrable big volume s t := by
    have h1 : IntervalIntegrable (fun r : ℝ =>
        R⁻¹ ^ 2 * (‖W r‖ * (if ‖y r‖ ≤ R then (1:ℝ) else 0))) volume s t :=
      (hint_ind R).const_mul _
    have h2 : IntervalIntegrable (fun r : ℝ =>
        ∑ k ∈ Finset.range K, ((2:ℝ)^k * R)⁻¹ ^ 2 *
          (‖W r‖ * (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0))) volume s t := by
      have h := IntervalIntegrable.sum (μ := volume) (a := s) (b := t) (Finset.range K)
        (f := fun k r => ((2:ℝ)^k * R)⁻¹ ^ 2 *
          (‖W r‖ * (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0)))
        (fun k _ => (hint_ind ((2:ℝ)^(k+1) * R)).const_mul _)
      have hfun : (∑ k ∈ Finset.range K, fun r : ℝ => ((2:ℝ)^k * R)⁻¹ ^ 2 *
          (‖W r‖ * (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0)))
          = fun r : ℝ => ∑ k ∈ Finset.range K, ((2:ℝ)^k * R)⁻¹ ^ 2 *
              (‖W r‖ * (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0)) := by
        funext r
        rw [Finset.sum_apply]
      rwa [hfun] at h
    have := h1.add h2
    rw [hbig_unfold]; exact this
  have hG_int : IntervalIntegrable
      (fun r : ℝ => ‖W r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2)) volume s t := by
    have hmeas : AEStronglyMeasurable
        (fun r : ℝ => ‖W r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2))
        (volume.restrict (Set.Ioc s t)) := by
      have hWm : AEStronglyMeasurable (fun r : ℝ => ‖W r‖) (volume.restrict (Set.Ioc s t)) :=
        (hWc.mono (fun x (hx : x ∈ Set.Ioc s t) => (⟨le_of_lt hx.1, hx.2⟩ : x ∈ Set.Icc s t))).aestronglyMeasurable measurableSet_Ioc
      have hminm : AEStronglyMeasurable
          (fun r : ℝ => min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2)) (volume.restrict (Set.Ioc s t)) := by
        have h1 : AEStronglyMeasurable (fun r : ℝ => ‖y r‖) (volume.restrict (Set.Ioc s t)) :=
          (hFc.mono (fun x (hx : x ∈ Set.Ioc s t) => (⟨le_of_lt hx.1, hx.2⟩ : x ∈ Set.Icc s t))).aestronglyMeasurable measurableSet_Ioc
        have hm1 : Measurable (fun t : ℝ => t⁻¹) := measurable_id.inv
        have hφ : Measurable (fun t : ℝ => min (R⁻¹ ^ 2) (t⁻¹ ^ 2)) := by
          have h2 : Measurable (fun t : ℝ => t⁻¹ ^ 2) :=
            (continuous_pow 2).measurable.comp hm1
          exact measurable_const.min h2
        exact (hφ.comp_aemeasurable h1.aemeasurable).aestronglyMeasurable
      exact hWm.mul hminm
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
    refine Integrable.of_bound hmeas (MW * R⁻¹ ^ 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hmem : r ∈ Set.Icc s t := ⟨le_of_lt hr.1, hr.2⟩
    have h1 : ‖W r‖ ≤ MW := hWle r hmem
    have h2 : |min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2)| ≤ R⁻¹ ^ 2 := by
      rw [abs_of_nonneg (le_min (by positivity) (by positivity))]
      exact min_le_left _ _
    have h3 : 0 ≤ R⁻¹ ^ 2 := by positivity
    calc ‖‖W r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2)‖
        = ‖W r‖ * |min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2)| := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
      _ ≤ MW * R⁻¹ ^ 2 := mul_le_mul h1 h2 (abs_nonneg _) hMW0
  have hmono : ∫ r in s..t, ‖W r‖ * min (R⁻¹ ^ 2) (‖y r‖⁻¹ ^ 2) ≤ ∫ r in s..t, big r := by
    refine intervalIntegral.integral_mono_on hst hG_int hbig_int (fun r hr => ?_)
    exact hpt r hr
  -- compute the majorant integral
  have hbig_eq : ∫ r in s..t, big r
      = R⁻¹ ^ 2 * (∫ r in s..t, ‖W r‖ * (if ‖y r‖ ≤ R then (1:ℝ) else 0))
        + ∑ k ∈ Finset.range K, ((2:ℝ)^k * R)⁻¹ ^ 2 *
            (∫ r in s..t, ‖W r‖ * (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0)) := by
    have h1 : ∫ r in s..t, big r
        = (∫ r in s..t, R⁻¹ ^ 2 * (‖W r‖ * (if ‖y r‖ ≤ R then (1:ℝ) else 0)))
          + ∫ r in s..t, (fun r : ℝ => ∑ k ∈ Finset.range K, ((2:ℝ)^k * R)⁻¹ ^ 2 *
              (‖W r‖ * (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0))) r := by
      have h1 : IntervalIntegrable (fun r : ℝ =>
          R⁻¹ ^ 2 * (‖W r‖ * (if ‖y r‖ ≤ R then (1:ℝ) else 0))) volume s t :=
        (hint_ind R).const_mul _
      have h2 : IntervalIntegrable (fun r : ℝ =>
          ∑ k ∈ Finset.range K, ((2:ℝ)^k * R)⁻¹ ^ 2 *
            (‖W r‖ * (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0))) volume s t := by
        have h := IntervalIntegrable.sum (μ := volume) (a := s) (b := t) (Finset.range K)
          (f := fun k r => ((2:ℝ)^k * R)⁻¹ ^ 2 *
            (‖W r‖ * (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0)))
          (fun k _ => (hint_ind ((2:ℝ)^(k+1) * R)).const_mul _)
        have hfun : (∑ k ∈ Finset.range K, fun r : ℝ => ((2:ℝ)^k * R)⁻¹ ^ 2 *
            (‖W r‖ * (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0)))
            = fun r : ℝ => ∑ k ∈ Finset.range K, ((2:ℝ)^k * R)⁻¹ ^ 2 *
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
  -- bound the sum of the dyadic terms
  have hgeom : ∑ k ∈ Finset.range K, ((2:ℝ)⁻¹)^k ≤ 2 := by
    rw [geom_sum_eq (by norm_num : ((2:ℝ)⁻¹) ≠ 1) K]
    have hval : (((2:ℝ)⁻¹)^K - 1) / ((2:ℝ)⁻¹ - 1) = 2 - 2 * ((2:ℝ)⁻¹)^K := by
      field_simp
      ring
    rw [hval]
    have hpow : 0 < ((2:ℝ)⁻¹)^K := by positivity
    linarith
  have hsum_bound : ∑ k ∈ Finset.range K, ((2:ℝ)^k * R)⁻¹ ^ 2 *
        (∫ r in s..t, ‖W r‖ * (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0))
      ≤ 4 * Carc / R := by
    have hstep : ∀ k ∈ Finset.range K,
        ((2:ℝ)^k * R)⁻¹ ^ 2 *
          (∫ r in s..t, ‖W r‖ * (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0))
        ≤ (2 * Carc / R) * ((2:ℝ)⁻¹)^k := by
      intro k _
      have hσpos : 0 < (2:ℝ)^(k+1) * R := by positivity
      have hb := harc ((2:ℝ)^(k+1) * R) hσpos
      have hnn : 0 ≤ ((2:ℝ)^k * R)⁻¹ ^ 2 := by positivity
      refine (mul_le_mul_of_nonneg_left hb hnn).trans_eq ?_
      have h2k : (2:ℝ)^k ≠ 0 := by positivity
      have hRne : R ≠ 0 := hR.ne'
      have h2 : ((2:ℝ)^k * R)^2 = (2:ℝ)^k * (2:ℝ)^k * R^2 := by ring
      have h3 : ((2:ℝ)^k * R)⁻¹ ^ 2 = 1 / ((2:ℝ)^k * R)^2 := by
        rw [inv_pow, one_div]
      rw [h3, h2, pow_succ]
      have hinv : ((2:ℝ)⁻¹)^k = ((2:ℝ)^k)⁻¹ := by rw [inv_pow]
      rw [hinv]
      field_simp [h2k, hRne]
      ring
    calc ∑ k ∈ Finset.range K, ((2:ℝ)^k * R)⁻¹ ^ 2 *
          (∫ r in s..t, ‖W r‖ * (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0))
        ≤ ∑ k ∈ Finset.range K, (2 * Carc / R) * ((2:ℝ)⁻¹)^k :=
          Finset.sum_le_sum hstep
      _ = (2 * Carc / R) * ∑ k ∈ Finset.range K, ((2:ℝ)⁻¹)^k := by
          rw [Finset.mul_sum]
      _ ≤ (2 * Carc / R) * 2 := by
          apply mul_le_mul_of_nonneg_left hgeom
          positivity
      _ = 4 * Carc / R := by ring
  have hfirst_bound : R⁻¹ ^ 2 *
        (∫ r in s..t, ‖W r‖ * (if ‖y r‖ ≤ R then (1:ℝ) else 0)) ≤ Carc / R := by
    have hb := harc R hR
    have hnn : 0 ≤ R⁻¹ ^ 2 := by positivity
    refine (mul_le_mul_of_nonneg_left hb hnn).trans_eq ?_
    field_simp
  rw [hbig_eq] at hmono
  have htot : R⁻¹ ^ 2 * (∫ r in s..t, ‖W r‖ * (if ‖y r‖ ≤ R then (1:ℝ) else 0))
      + ∑ k ∈ Finset.range K, ((2:ℝ)^k * R)⁻¹ ^ 2 *
          (∫ r in s..t, ‖W r‖ * (if ‖y r‖ ≤ (2:ℝ)^(k+1) * R then (1:ℝ) else 0))
      ≤ Carc / R + 4 * Carc / R := add_le_add hfirst_bound hsum_bound
  have hfin : Carc / R + 4 * Carc / R ≤ 6 * Carc / R := by
    have h1 : 0 ≤ Carc / R := div_nonneg hCarc hR.le
    have e : Carc / R + 4 * Carc / R = 5 * Carc / R := by ring
    have e2 : 6 * Carc / R - 5 * Carc / R = Carc / R := by ring
    linarith
  linarith [hmono, htot, hfin]

end RieszChaos.ProofsB.M6
