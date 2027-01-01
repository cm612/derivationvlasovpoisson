module

public import VPFPChaos.Tracking.A4.KernelIntegral

/-!
# A4 support: radial density integral bound

For a density `ρ` on positions with `0 ≤ ρ ≤ C_ρ` and total mass at most `M_ρ`,
the cubic radial kernel `x ↦ (a + |y - x|)^{-3}` is integrable against `ρ` with bound
`(4π C_ρ + M_ρ) log(e + a⁻¹)`.  This is the radial analogue of
`trkA4_lintegral_fderiv_mul_le` used when applying the sharp pointwise gradient bound
against the spatial-density bound of `trkA4_weight_density`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal

/-- Density integral bound for the cubic radial kernel. -/
lemma trkA4_lintegral_radial_neg_three_mul_le
    (a : ℝ) (ha : 0 < a) (y : Pos) (ρ : Pos → ℝ)
    (hρm : Measurable ρ) (hρnn : ∀ x, 0 ≤ ρ x)
    (Cρ Mρ : ℝ) (hCρ : 0 ≤ Cρ) (hMρ : 0 ≤ Mρ)
    (hρb : ∀ x, ρ x ≤ Cρ)
    (hmass : ∫⁻ x : Pos, ENNReal.ofReal (ρ x) ∂volume ≤ ENNReal.ofReal Mρ) :
    (∫⁻ x : Pos,
        ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ)) * ρ x) ∂volume) ≤
      ENNReal.ofReal ((4 * Real.pi * Cρ + Mρ) *
        Real.log (Real.exp 1 + a⁻¹)) := by
  let L : ℝ := Real.log (Real.exp 1 + a⁻¹)
  have hL1 : 1 ≤ L := by
    have hinv : 0 < a⁻¹ := inv_pos.mpr ha
    have harg : Real.exp 1 ≤ Real.exp 1 + a⁻¹ := by linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 + a⁻¹) := Real.log_le_log (Real.exp_pos 1) harg
  have hL0 : 0 ≤ L := by linarith
  let F : Pos → ℝ≥0∞ := fun x =>
    ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ)) * ρ x)
  let G : Pos → ℝ≥0∞ := fun x =>
    ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ)) * Cρ)
  -- split into unit ball and complement
  have hsplit : (∫⁻ x : Pos, F x ∂volume) =
      (∫⁻ x in ball y 1, F x ∂volume) + (∫⁻ x in (ball y 1)ᶜ, F x ∂volume) :=
    (lintegral_add_compl F measurableSet_ball).symm
  -- inner ball
  let H : Pos → ℝ≥0∞ := fun x =>
    ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ)) * Cρ)
  have hF_le_H : ∀ x ∈ ball y 1, F x ≤ H x := by
    intro x _
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : 0 ≤ (a + ‖y - x‖) ^ (-(3 : ℝ)) :=
      Real.rpow_nonneg (by linarith [norm_nonneg (y - x)]) _
    exact mul_le_mul_of_nonneg_left (hρb x) hpow
  have hH_meas : Measurable H := by
    have hnorm : Continuous (fun x : Pos => a + ‖y - x‖) :=
      continuous_const.add (continuous_norm.comp (continuous_const.sub continuous_id))
    have hpow : Continuous (fun x : Pos => (a + ‖y - x‖) ^ (-(3 : ℝ))) :=
      hnorm.rpow_const (fun x => Or.inl (ne_of_gt (by
        have := norm_nonneg (y - x); linarith)))
    exact ENNReal.measurable_ofReal.comp ((hpow.mul continuous_const).measurable)
  have hinner_le_H : (∫⁻ x in ball y 1, F x ∂volume) ≤
      ∫⁻ x in ball y 1, H x ∂volume :=
    setLIntegral_mono hH_meas hF_le_H
  have hH_eq : ∀ x : Pos, H x =
      ENNReal.ofReal Cρ * ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ))) := by
    intro x
    have hpow : 0 ≤ (a + ‖y - x‖) ^ (-(3 : ℝ)) :=
      Real.rpow_nonneg (by linarith [norm_nonneg (y - x)]) _
    change ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ)) * Cρ) =
      ENNReal.ofReal Cρ * ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ)))
    rw [show (a + ‖y - x‖) ^ (-(3 : ℝ)) * Cρ = Cρ * (a + ‖y - x‖) ^ (-(3 : ℝ)) by ring]
    rw [ENNReal.ofReal_mul hCρ]
  have hHmeas2 : Measurable (fun x : Pos =>
      ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ)))) := by
    have hnorm : Continuous (fun x : Pos => a + ‖y - x‖) :=
      continuous_const.add (continuous_norm.comp (continuous_const.sub continuous_id))
    have hpow : Continuous (fun x : Pos => (a + ‖y - x‖) ^ (-(3 : ℝ))) :=
      hnorm.rpow_const (fun x => Or.inl (ne_of_gt (by
        have := norm_nonneg (y - x); linarith)))
    exact ENNReal.measurable_ofReal.comp hpow.measurable
  have hH_int : (∫⁻ x in ball y 1, H x ∂volume) =
      ENNReal.ofReal Cρ *
        (∫⁻ x in ball y 1, ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ))) ∂volume) := by
    have hcongr : (∫⁻ x in ball y 1, H x ∂volume) =
        ∫⁻ x in ball y 1,
          ENNReal.ofReal Cρ * ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ))) ∂volume := by
      apply setLIntegral_congr_fun measurableSet_ball
      intro x _
      exact hH_eq x
    rw [hcongr, lintegral_const_mul _ hHmeas2]
  have hrad_int : Integrable (fun x : Pos => (a + ‖y - x‖) ^ (-(3 : ℝ)))
      (volume.restrict (ball y 1)) :=
    trkA4_integrableOn_radial_neg_three a ha y
  have hH_ofReal : (∫⁻ x in ball y 1,
      ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ))) ∂volume) =
      ENNReal.ofReal (∫ x in ball y 1, (a + ‖y - x‖) ^ (-(3 : ℝ)) ∂volume) := by
    symm
    exact ofReal_integral_eq_lintegral_ofReal hrad_int
      (Filter.Eventually.of_forall fun x => Real.rpow_nonneg
        (by linarith [norm_nonneg (y - x)]) _)
  have hrad_bound : (∫ x in ball y 1, (a + ‖y - x‖) ^ (-(3 : ℝ)) ∂volume) ≤
      4 * Real.pi * L := by
    rw [trkA4_ball_shift a y]
    exact trkA4_radial_ball_bound a ha
  have hinner_final : (∫⁻ x in ball y 1, F x ∂volume) ≤
      ENNReal.ofReal (4 * Real.pi * Cρ * L) := by
    refine hinner_le_H.trans (hH_int ▸ ?_)
    rw [hH_ofReal]
    calc ENNReal.ofReal Cρ * ENNReal.ofReal
          (∫ x in ball y 1, (a + ‖y - x‖) ^ (-(3 : ℝ)) ∂volume)
        ≤ ENNReal.ofReal Cρ * ENNReal.ofReal (4 * Real.pi * L) := by gcongr
      _ = ENNReal.ofReal (4 * Real.pi * Cρ * L) := by
          rw [← ENNReal.ofReal_mul hCρ]
          congr 1
          ring
  -- outer part
  have hF_le_outer : ∀ x ∈ (ball y 1)ᶜ, F x ≤ ENNReal.ofReal (ρ x) := by
    intro x hx
    refine ENNReal.ofReal_le_ofReal ?_
    have hbase1 : 1 ≤ a + ‖y - x‖ := by
      have hx' : 1 ≤ ‖y - x‖ := by
        rw [norm_sub_rev]
        exact le_of_not_gt (by simpa [mem_ball, dist_eq_norm] using hx)
      linarith [norm_nonneg (y - x)]
    have hpow_le : (a + ‖y - x‖) ^ (-(3 : ℝ)) ≤ 1 := by
      have hpos : 0 < a + ‖y - x‖ := lt_of_lt_of_le zero_lt_one hbase1
      rw [Real.rpow_neg hpos.le]
      have hcube : 1 ≤ (a + ‖y - x‖) ^ (3 : ℝ) := by
        have : 1 ≤ (a + ‖y - x‖) ^ (3 : ℕ) := by
          simpa using one_le_pow₀ hbase1
        simpa [Real.rpow_natCast] using this
      exact inv_le_one_of_one_le₀ hcube
    have hpow_nn : 0 ≤ (a + ‖y - x‖) ^ (-(3 : ℝ)) :=
      Real.rpow_nonneg (by linarith [norm_nonneg (y - x)]) _
    nlinarith [hpow_le, hpow_nn, hρnn x]
  have hρ_meas : Measurable (fun x : Pos => ENNReal.ofReal (ρ x)) :=
    ENNReal.measurable_ofReal.comp hρm
  have houter_le : (∫⁻ x in (ball y 1)ᶜ, F x ∂volume) ≤
      ∫⁻ x in (ball y 1)ᶜ, ENNReal.ofReal (ρ x) ∂volume :=
    setLIntegral_mono hρ_meas hF_le_outer
  have houter_mass : (∫⁻ x in (ball y 1)ᶜ, ENNReal.ofReal (ρ x) ∂volume) ≤
      ENNReal.ofReal Mρ := by
    calc (∫⁻ x in (ball y 1)ᶜ, ENNReal.ofReal (ρ x) ∂volume)
        ≤ ∫⁻ x : Pos, ENNReal.ofReal (ρ x) ∂volume := by
          rw [← lintegral_indicator measurableSet_ball.compl]
          exact lintegral_mono (fun x => by
            by_cases hx : x ∈ (ball y 1)ᶜ <;> simp [Set.indicator, hx])
      _ ≤ ENNReal.ofReal Mρ := hmass
  have houter_final : (∫⁻ x in (ball y 1)ᶜ, F x ∂volume) ≤
      ENNReal.ofReal (Mρ * L) := by
    calc (∫⁻ x in (ball y 1)ᶜ, F x ∂volume)
        ≤ ∫⁻ x in (ball y 1)ᶜ, ENNReal.ofReal (ρ x) ∂volume := houter_le
      _ ≤ ENNReal.ofReal Mρ := houter_mass
      _ ≤ ENNReal.ofReal (Mρ * L) := by
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith [hL1, hMρ]
  -- combine
  have hsum : (∫⁻ x in ball y 1, F x ∂volume) + (∫⁻ x in (ball y 1)ᶜ, F x ∂volume) ≤
      ENNReal.ofReal (4 * Real.pi * Cρ * L) + ENNReal.ofReal (Mρ * L) :=
    add_le_add hinner_final houter_final
  have hcombine : ENNReal.ofReal (4 * Real.pi * Cρ * L) + ENNReal.ofReal (Mρ * L) =
      ENNReal.ofReal ((4 * Real.pi * Cρ + Mρ) * L) := by
    rw [← ENNReal.ofReal_add]
    · congr 1; ring
    · positivity
    · positivity
  calc (∫⁻ x : Pos,
        ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ)) * ρ x) ∂volume)
      = (∫⁻ x in ball y 1, F x ∂volume) + (∫⁻ x in (ball y 1)ᶜ, F x ∂volume) := hsplit
    _ ≤ ENNReal.ofReal ((4 * Real.pi * Cρ + Mρ) * L) := hsum.trans (le_of_eq hcombine)

end VPFPChaos.Tracking.A4
