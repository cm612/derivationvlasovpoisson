module

public import VPFPChaos.Tracking.F1.CutDecay

/-!
# Block F1: volume lintegral reductions for truncated-kernel moments

This file converts the near-ball radial bounds into volume lintegrals and reduces each
truncated-kernel moment against the spatial marginal to a near-ball volume integral plus the
far decay-profile integral.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- Near-ball integral of the first power of the truncated kernel. -/
lemma trkF1_lintegral_near_one_le (N : ℕ) (hN : 0 < N) :
    (∫⁻ z : Pos, ENNReal.ofReal ((if ‖z‖ ≤ 1 then (trkF1_cut N z) ^ 1 else 0)) ∂volume)
      ≤ ENNReal.ofReal (3 * volume.real (Metric.ball (0 : Pos) 1) * 1) := by
  have hfun : (fun z : Pos => ENNReal.ofReal ((if ‖z‖ ≤ 1 then (trkF1_cut N z) ^ 1 else 0)))
      = fun z => ENNReal.ofReal (trkF1_cutNear N 1 ‖z‖) := by
    funext z
    rw [trkF1_cutNear_apply hN (by norm_num : (0 : ℕ) < 1)]
  rw [hfun, trkF1_radial_lintegral (trkF1_cutNear N 1) (trkF1_cutNear_measurable N 1)
    (trkF1_cutNear_nonneg hN 1) (trkF1_cutNear_integrable N 1 hN (Or.inl rfl))]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun r : ℝ => r ^ 2 * trkF1_cutNear N 1 r :=
    Filter.Eventually.of_forall fun r => mul_nonneg (sq_nonneg r) (trkF1_cutNear_nonneg hN 1 r)
  rw [← ofReal_integral_eq_lintegral_ofReal
    (trkF1_cutNear_integrable N 1 hN (Or.inl rfl)) hnn]
  rw [← ENNReal.ofReal_mul (by
    have := trkF1_unitBall_real_nonneg; positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hV := trkF1_unitBall_real_nonneg
  have hle := trkF1_near_one_integral_le N hN
  calc 3 * volume.real (Metric.ball (0 : Pos) 1) *
        ∫ r in Ioi (0 : ℝ), r ^ 2 * trkF1_cutNear N 1 r
      ≤ 3 * volume.real (Metric.ball (0 : Pos) 1) * 1 := by gcongr
    _ = 3 * volume.real (Metric.ball (0 : Pos) 1) * 1 := rfl

/-- Near-ball integral of the second power of the truncated kernel. -/
lemma trkF1_lintegral_near_two_le (N : ℕ) (hN : 0 < N) :
    (∫⁻ z : Pos, ENNReal.ofReal ((if ‖z‖ ≤ 1 then (trkF1_cut N z) ^ 2 else 0)) ∂volume)
      ≤ ENNReal.ofReal (3 * volume.real (Metric.ball (0 : Pos) 1) * 1) := by
  have hfun : (fun z : Pos => ENNReal.ofReal ((if ‖z‖ ≤ 1 then (trkF1_cut N z) ^ 2 else 0)))
      = fun z => ENNReal.ofReal (trkF1_cutNear N 2 ‖z‖) := by
    funext z
    rw [trkF1_cutNear_apply hN (by norm_num : (0 : ℕ) < 2)]
  rw [hfun, trkF1_radial_lintegral (trkF1_cutNear N 2) (trkF1_cutNear_measurable N 2)
    (trkF1_cutNear_nonneg hN 2) (trkF1_cutNear_integrable N 2 hN (Or.inr (Or.inl rfl)))]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun r : ℝ => r ^ 2 * trkF1_cutNear N 2 r :=
    Filter.Eventually.of_forall fun r => mul_nonneg (sq_nonneg r) (trkF1_cutNear_nonneg hN 2 r)
  rw [← ofReal_integral_eq_lintegral_ofReal
    (trkF1_cutNear_integrable N 2 hN (Or.inr (Or.inl rfl))) hnn]
  rw [← ENNReal.ofReal_mul (by
    have := trkF1_unitBall_real_nonneg; positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hV := trkF1_unitBall_real_nonneg
  have hle := trkF1_near_two_integral_le N hN
  calc 3 * volume.real (Metric.ball (0 : Pos) 1) *
        ∫ r in Ioi (0 : ℝ), r ^ 2 * trkF1_cutNear N 2 r
      ≤ 3 * volume.real (Metric.ball (0 : Pos) 1) * 1 := by gcongr
    _ = 3 * volume.real (Metric.ball (0 : Pos) 1) * 1 := rfl

/-- Near-ball integral of the fourth power of the truncated kernel, `O(N)`. -/
lemma trkF1_lintegral_near_four_le (N : ℕ) (hN : 0 < N) :
    (∫⁻ z : Pos, ENNReal.ofReal ((if ‖z‖ ≤ 1 then (trkF1_cut N z) ^ 4 else 0)) ∂volume)
      ≤ ENNReal.ofReal (3 * volume.real (Metric.ball (0 : Pos) 1) * (2 * (N : ℝ))) := by
  have hfun : (fun z : Pos => ENNReal.ofReal ((if ‖z‖ ≤ 1 then (trkF1_cut N z) ^ 4 else 0)))
      = fun z => ENNReal.ofReal (trkF1_cutNear N 4 ‖z‖) := by
    funext z
    rw [trkF1_cutNear_apply hN (by norm_num : (0 : ℕ) < 4)]
  rw [hfun, trkF1_radial_lintegral (trkF1_cutNear N 4) (trkF1_cutNear_measurable N 4)
    (trkF1_cutNear_nonneg hN 4) (trkF1_cutNear_integrable N 4 hN (Or.inr (Or.inr rfl)))]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun r : ℝ => r ^ 2 * trkF1_cutNear N 4 r :=
    Filter.Eventually.of_forall fun r => mul_nonneg (sq_nonneg r) (trkF1_cutNear_nonneg hN 4 r)
  rw [← ofReal_integral_eq_lintegral_ofReal
    (trkF1_cutNear_integrable N 4 hN (Or.inr (Or.inr rfl))) hnn]
  rw [← ENNReal.ofReal_mul (by
    have := trkF1_unitBall_real_nonneg; positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hV := trkF1_unitBall_real_nonneg
  have hle := trkF1_near_four_integral_le N hN
  calc 3 * volume.real (Metric.ball (0 : Pos) 1) *
        ∫ r in Ioi (0 : ℝ), r ^ 2 * trkF1_cutNear N 4 r
      ≤ 3 * volume.real (Metric.ball (0 : Pos) 1) * (2 * (N : ℝ)) := by gcongr
    _ = 3 * volume.real (Metric.ball (0 : Pos) 1) * (2 * (N : ℝ)) := rfl

/-- The truncated kernel is even. -/
private lemma trkF1_cut_neg (N : ℕ) (z : Pos) : trkF1_cut N (-z) = trkF1_cut N z := by
  simp [trkF1_cut]

/-- Reduction of a `cut`-moment lintegral against the spatial marginal to volume integrals
over the near ball and the far decay profile. -/
lemma trkF1_cut_lintegral_reduction {fIn : Phase → ℝ} (hfm : Measurable fIn)
    {C m : ℝ} (hC : 0 ≤ C) (hm : 3 < m)
    (hρ : ∀ x : Pos, trkF1_rho fIn x ≤
      ENNReal.ofReal (C * (1 + ‖x‖ ^ 2) ^ (-(m / 2))))
    (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : 0 < k) (x : Pos) :
    (∫⁻ y : Pos, ENNReal.ofReal ((trkF1_cut N (x - y)) ^ k)
        ∂(marginalX (initialMeasure fIn)))
      ≤ ENNReal.ofReal C *
        ((∫⁻ z : Pos, ENNReal.ofReal
            ((if ‖z‖ ≤ 1 then (trkF1_cut N z) ^ k else 0)) ∂volume)
          + (∫⁻ y : Pos, ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(m / 2))) ∂volume)) := by
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let F : Pos → ENNReal := fun y => ENNReal.ofReal ((trkF1_cut N (x - y)) ^ k)
  let A : Pos → ENNReal := fun y => ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(m / 2)))
  have hcutm : Measurable (trkF1_cut N) := (trkF1_cut_spec N hN).2.2.2.2
  have hFm : Measurable F := by
    exact ENNReal.measurable_ofReal.comp
      ((hcutm.comp (measurable_const.sub measurable_id)).pow_const k)
  have hAm : Measurable A := ENNReal.measurable_ofReal.comp
    ((measurable_const.add (measurable_norm.pow_const 2)).pow_const _)
  have hρm : Measurable (trkF1_rho fIn) := trkF1_rho_measurable hfm
  -- Step 1: pass to volume using the density bound
  have hstep1 : (∫⁻ y : Pos, F y ∂(marginalX (initialMeasure fIn)))
      ≤ ∫⁻ y : Pos, ENNReal.ofReal (C * (1 + ‖y‖ ^ 2) ^ (-(m / 2))) * F y ∂volume := by
    rw [trkF1_marginalX_eq fIn hfm]
    rw [lintegral_withDensity_eq_lintegral_mul _ hρm hFm]
    exact lintegral_mono fun y => mul_le_mul_of_nonneg_right (hρ y) (zero_le : (0 : ℝ≥0∞) ≤ F y)
  refine hstep1.trans ?_
  -- Step 2: split near and far
  let s : Set Pos := {y : Pos | ‖x - y‖ ≤ 1}
  have hcont : Continuous fun y : Pos => ‖x - y‖ := by fun_prop
  have hs : MeasurableSet s := (isClosed_le hcont continuous_const).measurableSet
  have hsplit := lintegral_add_compl (μ := volume) (fun y : Pos =>
    ENNReal.ofReal (C * (1 + ‖y‖ ^ 2) ^ (-(m / 2))) * F y) hs
  rw [← hsplit]
  have hAle : ∀ y : Pos, (1 + ‖y‖ ^ 2) ^ (-(m / 2)) ≤ 1 := by
    intro y
    have h := Real.rpow_le_rpow_of_nonpos (x := (1 : ℝ)) (y := 1 + ‖y‖ ^ 2)
      (z := -(m / 2)) one_pos (by nlinarith [sq_nonneg ‖y‖]) (by linarith)
    simpa using h
  -- near part
  have hnear : (∫⁻ y in s,
      ENNReal.ofReal (C * (1 + ‖y‖ ^ 2) ^ (-(m / 2))) * F y ∂volume)
      ≤ ENNReal.ofReal C *
        ∫⁻ z : Pos, ENNReal.ofReal ((if ‖z‖ ≤ 1 then (trkF1_cut N z) ^ k else 0)) ∂volume := by
    have hpt1 : ∀ y ∈ s,
        ENNReal.ofReal (C * (1 + ‖y‖ ^ 2) ^ (-(m / 2))) * F y ≤
          ENNReal.ofReal C * F y := by
      intro y _
      refine mul_le_mul_of_nonneg_right ?_ (zero_le : (0 : ℝ≥0∞) ≤ F y)
      have h1 : C * (1 + ‖y‖ ^ 2) ^ (-(m / 2)) ≤ C := by
        simpa using mul_le_mul_of_nonneg_left (hAle y) hC
      exact ENNReal.ofReal_le_ofReal h1
    have hnear1 : (∫⁻ y in s,
        ENNReal.ofReal (C * (1 + ‖y‖ ^ 2) ^ (-(m / 2))) * F y ∂volume)
        ≤ ∫⁻ y in s, ENNReal.ofReal C * F y ∂volume := by
      refine setLIntegral_mono ?_ hpt1
      exact measurable_const.mul hFm
    have hnear2 : (∫⁻ y in s, ENNReal.ofReal C * F y ∂volume)
        = ENNReal.ofReal C * ∫⁻ y in s, F y ∂volume := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    -- identify the near integral with the volume integral over the unit ball
    let g : Pos → ENNReal := fun z =>
      ENNReal.ofReal (if ‖z‖ ≤ 1 then (trkF1_cut N z) ^ k else 0)
    have hgm : Measurable g := by
      unfold g
      refine ENNReal.measurable_ofReal.comp ?_
      exact Measurable.ite (measurableSet_le measurable_norm measurable_const)
        (hcutm.pow_const k) measurable_const
    have hind : (∫⁻ y in s, F y ∂volume) = ∫⁻ z : Pos, g z ∂volume := by
      rw [← lintegral_indicator hs F]
      have hfun : s.indicator F = fun y : Pos => g (y - x) := by
        funext y
        by_cases hy : y ∈ s
        · have hy' : ‖y - x‖ ≤ 1 := by
            have := hy
            dsimp [s] at this
            rw [norm_sub_rev]; exact this
          have hcut : trkF1_cut N (x - y) = trkF1_cut N (y - x) := by
            rw [show x - y = -(y - x) by abel, trkF1_cut_neg]
          simp only [Set.indicator_of_mem hy, F, g, if_pos hy', hcut]
        · have hy' : ¬ ‖y - x‖ ≤ 1 := by
            intro h; apply hy
            dsimp [s]
            rw [← norm_sub_rev y x]
            exact h
          simp only [Set.indicator_of_notMem hy, g, if_neg hy']
          simp
      rw [hfun]
      exact (measurePreserving_sub_right (volume : Measure Pos) x).lintegral_comp hgm
    have hcalc : (∫⁻ y in s, ENNReal.ofReal C * F y ∂volume)
        = ENNReal.ofReal C *
          ∫⁻ z : Pos, ENNReal.ofReal ((if ‖z‖ ≤ 1 then (trkF1_cut N z) ^ k else 0)) ∂volume := by
      rw [hnear2, hind]
    exact hnear1.trans (le_of_eq hcalc)
  -- far part
  have hfar : (∫⁻ y in sᶜ,
      ENNReal.ofReal (C * (1 + ‖y‖ ^ 2) ^ (-(m / 2))) * F y ∂volume)
      ≤ ENNReal.ofReal C *
        ∫⁻ y : Pos, ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(m / 2))) ∂volume := by
    have hpt1 : ∀ y ∈ sᶜ,
        ENNReal.ofReal (C * (1 + ‖y‖ ^ 2) ^ (-(m / 2))) * F y ≤
          ENNReal.ofReal (C * (1 + ‖y‖ ^ 2) ^ (-(m / 2))) := by
      intro y hy
      have hgt : 1 < ‖x - y‖ := by
        have := hy
        simp only [Set.mem_compl_iff, s, Set.mem_setOf_eq, not_le] at this
        exact this
      have hcut_le : trkF1_cut N (x - y) ≤ 1 := by
        have h1 := (trkF1_cut_spec N hN).2.2.1 (x - y)
        have h2 : ‖x - y‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
        exact h1.trans h2.le
      have hcut_nn : 0 ≤ trkF1_cut N (x - y) := (trkF1_cut_spec N hN).1 (x - y)
      have hpow : (trkF1_cut N (x - y)) ^ k ≤ 1 :=
        pow_le_one₀ hcut_nn hcut_le
      have hFle : F y ≤ 1 := by
        simp only [F]
        rw [show (1 : ENNReal) = ENNReal.ofReal 1 by simp]
        exact ENNReal.ofReal_le_ofReal hpow
      simpa using mul_le_mul_of_nonneg_left hFle
        (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (C * (1 + ‖y‖ ^ 2) ^ (-(m / 2))))
    have hfar1 : (∫⁻ y in sᶜ,
        ENNReal.ofReal (C * (1 + ‖y‖ ^ 2) ^ (-(m / 2))) * F y ∂volume)
        ≤ ∫⁻ y in sᶜ, ENNReal.ofReal (C * (1 + ‖y‖ ^ 2) ^ (-(m / 2))) ∂volume := by
      refine setLIntegral_mono ?_ hpt1
      exact ENNReal.measurable_ofReal.comp
        (measurable_const.mul
          ((measurable_const.add (measurable_norm.pow_const 2)).pow_const (-(m / 2))))
    have hfar2 : (∫⁻ y in sᶜ,
        ENNReal.ofReal (C * (1 + ‖y‖ ^ 2) ^ (-(m / 2))) ∂volume)
        ≤ ENNReal.ofReal C *
          ∫⁻ y : Pos, ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(m / 2))) ∂volume := by
      have h1 : (∫⁻ y in sᶜ,
          ENNReal.ofReal (C * (1 + ‖y‖ ^ 2) ^ (-(m / 2))) ∂volume)
          ≤ ∫⁻ y : Pos, ENNReal.ofReal (C * (1 + ‖y‖ ^ 2) ^ (-(m / 2))) ∂volume :=
        setLIntegral_le_lintegral sᶜ _
      have h2 : (∫⁻ y : Pos, ENNReal.ofReal (C * (1 + ‖y‖ ^ 2) ^ (-(m / 2))) ∂volume)
          = ENNReal.ofReal C *
            ∫⁻ y : Pos, ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(m / 2))) ∂volume := by
        have hmul : ∀ y : Pos,
            ENNReal.ofReal (C * (1 + ‖y‖ ^ 2) ^ (-(m / 2))) =
              ENNReal.ofReal C * ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(m / 2))) := by
          intro y
          rw [ENNReal.ofReal_mul hC]
        simp_rw [hmul]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact h1.trans (le_of_eq h2)
    exact hfar1.trans hfar2
  -- combine
  calc (∫⁻ y in s, ENNReal.ofReal (C * (1 + ‖y‖ ^ 2) ^ (-(m / 2))) * F y ∂volume)
        + (∫⁻ y in sᶜ, ENNReal.ofReal (C * (1 + ‖y‖ ^ 2) ^ (-(m / 2))) * F y ∂volume)
      ≤ (ENNReal.ofReal C *
          ∫⁻ z : Pos, ENNReal.ofReal ((if ‖z‖ ≤ 1 then (trkF1_cut N z) ^ k else 0)) ∂volume)
        + ENNReal.ofReal C *
          ∫⁻ y : Pos, ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(m / 2))) ∂volume :=
        add_le_add hnear hfar
    _ = ENNReal.ofReal C *
        ((∫⁻ z : Pos, ENNReal.ofReal ((if ‖z‖ ≤ 1 then (trkF1_cut N z) ^ k else 0)) ∂volume)
          + (∫⁻ y : Pos, ENNReal.ofReal ((1 + ‖y‖ ^ 2) ^ (-(m / 2))) ∂volume)) := by
        rw [mul_add]

end VPFPChaos.Tracking.F1
