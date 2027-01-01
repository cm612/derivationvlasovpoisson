module

public import VPFPChaos.Tracking.A4.KernelGlobal

/-!
# A4 support: density-integral bound for the mollified second Riesz kernel

Splitting the integral against a bounded finite-mass density into the unit ball (where
the cubic radial bound gives a logarithmic loss) and its complement (where the cubic
decay is bounded by the mass) yields
`∫ ‖D(K * φ_a)(y - x)‖ ρ(x) dx ≤ C (4π C_ρ + M_ρ) log(e + a⁻¹)`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface


/-- `(a + |y - x|)⁻³` is integrable on the unit ball around `y`. -/
lemma trkA4_integrableOn_radial_neg_three (a : ℝ) (ha : 0 < a) (y : Pos) :
    IntegrableOn (fun x : Pos => (a + ‖y - x‖) ^ (-(3 : ℝ))) (ball y 1) volume := by
  have hvol : volume (ball y 1) < ⊤ := by
    rw [EuclideanSpace.volume_ball_fin_three y 1]
    simp
  have hcont : Continuous (fun x : Pos => (a + ‖y - x‖) ^ (-(3 : ℝ))) := by
    have hnorm : Continuous (fun x : Pos => a + ‖y - x‖) :=
      continuous_const.add (continuous_norm.comp (continuous_const.sub continuous_id))
    exact hnorm.rpow_const (fun x => Or.inl (ne_of_gt (by
      have := norm_nonneg (y - x)
      linarith)))
  refine IntegrableOn.of_bound hvol hcont.aestronglyMeasurable (a ^ (-(3 : ℝ))) ?_
  refine Filter.Eventually.of_forall (fun x => ?_)
  have hbase : a ≤ a + ‖y - x‖ := by linarith [norm_nonneg (y - x)]
  have hpow : (a + ‖y - x‖) ^ (-(3 : ℝ)) ≤ a ^ (-(3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos ha hbase (by norm_num)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [norm_nonneg (y - x)]) _)]
  exact hpow

/-- Local density bound: `‖D K_a(y-x)‖` integrated against a bounded finite-mass density
`ρ` is at most `C (4π C_ρ + M_ρ) log(e + a⁻¹)`, uniformly in `a` and `y`. -/
lemma trkA4_lintegral_fderiv_mul_le {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : ℝ), 0 < a → ∀ (y : Pos) (ρ : Pos → ℝ),
        Measurable ρ → (∀ x, 0 ≤ ρ x) →
        ∀ (Cρ Mρ : ℝ), 0 ≤ Cρ → 0 ≤ Mρ →
          (∀ x, ρ x ≤ Cρ) →
          (∫⁻ x : Pos, ENNReal.ofReal (ρ x) ∂volume ≤ ENNReal.ofReal Mρ) →
          (∫⁻ x : Pos,
              ENNReal.ofReal (‖fderiv ℝ (trkA4_convK φ a) (y - x)‖ * ρ x) ∂volume) ≤
            ENNReal.ofReal (C * (4 * Real.pi * Cρ + Mρ) *
              Real.log (Real.exp 1 + a⁻¹)) := by
  obtain ⟨Cg, hCg0, hCg⟩ := trkA4_convK_fderiv_global_bound hφ
  refine ⟨Cg, hCg0, fun a ha y ρ hρm hρnn Cρ Mρ hCρ hMρ hρb hmass => ?_⟩
  have hL1 : 1 ≤ Real.log (Real.exp 1 + a⁻¹) := by
    have hinv : 0 < a⁻¹ := inv_pos.mpr ha
    have harg : Real.exp 1 ≤ Real.exp 1 + a⁻¹ := by linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 + a⁻¹) :=
        Real.log_le_log (Real.exp_pos 1) harg
  -- Step 1: dominate by the global `(a+|y-x|)⁻³` bound.
  let F : Pos → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (‖fderiv ℝ (trkA4_convK φ a) (y - x)‖ * ρ x)
  let G : Pos → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (Cg * (a + ‖y - x‖) ^ (-(3 : ℝ)) * ρ x)
  have hFG : F ≤ G := by
    intro x
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hCg a ha (y - x)
    have hh : 0 ≤ (a + ‖y - x‖) ^ (-(3 : ℝ)) :=
      Real.rpow_nonneg (by linarith [norm_nonneg (y - x)]) _
    nlinarith [hρnn x, hCg0, norm_nonneg (y - x), mul_le_mul_of_nonneg_right h1 (hρnn x)]
  have hstep1 : (∫⁻ x : Pos,
      ENNReal.ofReal (‖fderiv ℝ (trkA4_convK φ a) (y - x)‖ * ρ x) ∂volume) ≤
      ∫⁻ x : Pos, G x ∂volume := lintegral_mono hFG
  -- split into the unit ball and its complement
  have hsplit : (∫⁻ x : Pos, G x ∂volume) =
      (∫⁻ x in ball y 1, G x ∂volume) + (∫⁻ x in (ball y 1)ᶜ, G x ∂volume) :=
    (lintegral_add_compl G measurableSet_ball).symm
  -- inner ball
  let H : Pos → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (Cg * (a + ‖y - x‖) ^ (-(3 : ℝ)) * Cρ)
  have hG_le_H : ∀ x ∈ ball y 1, G x ≤ H x := by
    intro x hx
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : 0 ≤ (a + ‖y - x‖) ^ (-(3 : ℝ)) :=
      Real.rpow_nonneg (by linarith [norm_nonneg (y - x)]) _
    have hCgpow : 0 ≤ Cg * (a + ‖y - x‖) ^ (-(3 : ℝ)) := mul_nonneg hCg0 hpow
    exact mul_le_mul_of_nonneg_left (hρb x) hCgpow
  have hH_meas : Measurable H := by
    have hnorm : Continuous (fun x : Pos => a + ‖y - x‖) :=
      continuous_const.add (continuous_norm.comp (continuous_const.sub continuous_id))
    have hpow : Continuous (fun x : Pos => (a + ‖y - x‖) ^ (-(3 : ℝ))) :=
      hnorm.rpow_const (fun x => Or.inl (ne_of_gt (by
        have := norm_nonneg (y - x); linarith)))
    exact ENNReal.measurable_ofReal.comp
      ((continuous_const.mul hpow).mul continuous_const |>.measurable)
  have hinner_le_H : (∫⁻ x in ball y 1, G x ∂volume) ≤
      ∫⁻ x in ball y 1, H x ∂volume :=
    setLIntegral_mono hH_meas hG_le_H
  -- express `H` through a constant times `ofReal ((a+|y-x|)⁻³)`
  let cE : ℝ≥0∞ := ENNReal.ofReal (Cg * Cρ)
  have hH_eq : ∀ x : Pos, H x = cE * ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ))) := by
    intro x
    have hCgCρ : 0 ≤ Cg * Cρ := mul_nonneg hCg0 hCρ
    have hpow : 0 ≤ (a + ‖y - x‖) ^ (-(3 : ℝ)) :=
      Real.rpow_nonneg (by linarith [norm_nonneg (y - x)]) _
    have heq : Cg * (a + ‖y - x‖) ^ (-(3 : ℝ)) * Cρ =
        (Cg * Cρ) * (a + ‖y - x‖) ^ (-(3 : ℝ)) := by ring
    change ENNReal.ofReal (Cg * (a + ‖y - x‖) ^ (-(3 : ℝ)) * Cρ) =
      cE * ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ)))
    rw [heq, ENNReal.ofReal_mul hCgCρ]
  have hHmeas2 : Measurable (fun x : Pos => ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ)))) := by
    have hnorm : Continuous (fun x : Pos => a + ‖y - x‖) :=
      continuous_const.add (continuous_norm.comp (continuous_const.sub continuous_id))
    have hpow : Continuous (fun x : Pos => (a + ‖y - x‖) ^ (-(3 : ℝ))) :=
      hnorm.rpow_const (fun x => Or.inl (ne_of_gt (by
        have := norm_nonneg (y - x); linarith)))
    exact ENNReal.measurable_ofReal.comp hpow.measurable
  have hH_int : (∫⁻ x in ball y 1, H x ∂volume) =
      cE * (∫⁻ x in ball y 1, ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ))) ∂volume) := by
    have hcongr : (∫⁻ x in ball y 1, H x ∂volume) =
        ∫⁻ x in ball y 1, cE * ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ))) ∂volume := by
      apply setLIntegral_congr_fun measurableSet_ball
      intro x _
      exact hH_eq x
    rw [hcongr]
    rw [lintegral_const_mul _ hHmeas2]
  have hrad_int : Integrable (fun x : Pos => (a + ‖y - x‖) ^ (-(3 : ℝ)))
      (volume.restrict (ball y 1)) :=
    trkA4_integrableOn_radial_neg_three a ha y
  have hH_ofReal : (∫⁻ x in ball y 1, ENNReal.ofReal ((a + ‖y - x‖) ^ (-(3 : ℝ))) ∂volume) =
      ENNReal.ofReal (∫ x in ball y 1, (a + ‖y - x‖) ^ (-(3 : ℝ)) ∂volume) := by
    symm
    exact ofReal_integral_eq_lintegral_ofReal hrad_int
      (Filter.Eventually.of_forall fun x => Real.rpow_nonneg
        (by linarith [norm_nonneg (y - x)]) _)
  have hrad_bound : (∫ x in ball y 1, (a + ‖y - x‖) ^ (-(3 : ℝ)) ∂volume) ≤
      4 * Real.pi * Real.log (Real.exp 1 + a⁻¹) := by
    rw [trkA4_ball_shift a y]
    exact trkA4_radial_ball_bound a ha
  have hinner_final : (∫⁻ x in ball y 1, H x ∂volume) ≤
      ENNReal.ofReal (Cg * (4 * Real.pi * Cρ) * Real.log (Real.exp 1 + a⁻¹)) := by
    rw [hH_int, hH_ofReal]
    calc cE * ENNReal.ofReal (∫ x in ball y 1, (a + ‖y - x‖) ^ (-(3 : ℝ)) ∂volume)
        ≤ cE * ENNReal.ofReal (4 * Real.pi * Real.log (Real.exp 1 + a⁻¹)) := by
          gcongr
      _ = ENNReal.ofReal (Cg * (4 * Real.pi * Cρ) * Real.log (Real.exp 1 + a⁻¹)) := by
          have hCgCρ : 0 ≤ Cg * Cρ := mul_nonneg hCg0 hCρ
          have hpos : 0 ≤ 4 * Real.pi * Real.log (Real.exp 1 + a⁻¹) := by positivity
          have hle : 4 * Real.pi * Cρ * Real.log (Real.exp 1 + a⁻¹) =
              Cρ * (4 * Real.pi * Real.log (Real.exp 1 + a⁻¹)) := by ring
          rw [show Cg * (4 * Real.pi * Cρ) * Real.log (Real.exp 1 + a⁻¹) =
              (Cg * Cρ) * (4 * Real.pi * Real.log (Real.exp 1 + a⁻¹)) by ring]
          rw [ENNReal.ofReal_mul hCgCρ]
  -- outer part
  have hG_le_outer : ∀ x ∈ (ball y 1)ᶜ, G x ≤ ENNReal.ofReal (Cg * ρ x) := by
    intro x hx
    refine ENNReal.ofReal_le_ofReal ?_
    have hx' : 1 ≤ ‖y - x‖ := by
      have hx1 : ¬ ‖x - y‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hx
      have hx2 : ¬ ‖y - x‖ < 1 := by simpa [norm_sub_rev] using hx1
      linarith
    have hbase1 : 1 ≤ a + ‖y - x‖ := by linarith [norm_nonneg (y - x)]
    have hpow_le : (a + ‖y - x‖) ^ (-(3 : ℝ)) ≤ 1 := by
      have hpos : 0 < a + ‖y - x‖ := lt_of_lt_of_le zero_lt_one hbase1
      rw [Real.rpow_neg hpos.le]
      have hcube : 1 ≤ (a + ‖y - x‖) ^ (3 : ℝ) := by
        have : 1 ≤ (a + ‖y - x‖) ^ (3 : ℕ) := by
          simpa using one_le_pow₀ hbase1
        simpa [Real.rpow_natCast] using this
      exact inv_le_one_of_one_le₀ hcube
    have hpow_nn : 0 ≤ (a + ‖y - x‖) ^ (-(3 : ℝ)) := Real.rpow_nonneg (by linarith [norm_nonneg (y - x)]) _
    have hρx : 0 ≤ ρ x := hρnn x
    nlinarith [hCg0, hpow_le, hpow_nn, hρx, mul_le_mul_of_nonneg_right hpow_le hρx,
      mul_nonneg hCg0 hρx]
  have hG_outer_meas : Measurable (fun x : Pos => ENNReal.ofReal (Cg * ρ x)) := by
    exact ENNReal.measurable_ofReal.comp (hρm.const_mul Cg)
  have houter_le : (∫⁻ x in (ball y 1)ᶜ, G x ∂volume) ≤
      ∫⁻ x in (ball y 1)ᶜ, ENNReal.ofReal (Cg * ρ x) ∂volume :=
    setLIntegral_mono hG_outer_meas hG_le_outer
  have houter_eq : (∫⁻ x in (ball y 1)ᶜ, ENNReal.ofReal (Cg * ρ x) ∂volume) =
      ENNReal.ofReal Cg * (∫⁻ x in (ball y 1)ᶜ, ENNReal.ofReal (ρ x) ∂volume) := by
    have hρmeas : Measurable (fun x : Pos => ENNReal.ofReal (ρ x)) :=
      ENNReal.measurable_ofReal.comp hρm
    have heq : ∀ x : Pos, ENNReal.ofReal (Cg * ρ x) =
        ENNReal.ofReal Cg * ENNReal.ofReal (ρ x) := fun x => ENNReal.ofReal_mul hCg0
    simp_rw [heq]
    rw [lintegral_const_mul _ hρmeas]
  have houter_mass : (∫⁻ x in (ball y 1)ᶜ, ENNReal.ofReal (ρ x) ∂volume) ≤
      ENNReal.ofReal Mρ := by
    calc (∫⁻ x in (ball y 1)ᶜ, ENNReal.ofReal (ρ x) ∂volume)
        ≤ ∫⁻ x : Pos, ENNReal.ofReal (ρ x) ∂volume := by
          rw [← lintegral_indicator measurableSet_ball.compl]
          exact lintegral_mono (fun x => by
            by_cases hx : x ∈ (ball y 1)ᶜ <;> simp [Set.indicator, hx])
      _ ≤ ENNReal.ofReal Mρ := hmass
  have houter_final : (∫⁻ x in (ball y 1)ᶜ, G x ∂volume) ≤
      ENNReal.ofReal (Cg * Mρ * Real.log (Real.exp 1 + a⁻¹)) := by
    calc (∫⁻ x in (ball y 1)ᶜ, G x ∂volume)
        ≤ ∫⁻ x in (ball y 1)ᶜ, ENNReal.ofReal (Cg * ρ x) ∂volume := houter_le
      _ = ENNReal.ofReal Cg * (∫⁻ x in (ball y 1)ᶜ, ENNReal.ofReal (ρ x) ∂volume) := houter_eq
      _ ≤ ENNReal.ofReal Cg * ENNReal.ofReal Mρ := by gcongr
      _ = ENNReal.ofReal (Cg * Mρ) := by rw [ENNReal.ofReal_mul hCg0]
      _ ≤ ENNReal.ofReal (Cg * Mρ * Real.log (Real.exp 1 + a⁻¹)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hCgM : 0 ≤ Cg * Mρ := mul_nonneg hCg0 hMρ
          nlinarith [hL1, hCgM]
  -- combine
  have hsum : (∫⁻ x in ball y 1, G x ∂volume) + (∫⁻ x in (ball y 1)ᶜ, G x ∂volume) ≤
      ENNReal.ofReal (Cg * (4 * Real.pi * Cρ) * Real.log (Real.exp 1 + a⁻¹)) +
        ENNReal.ofReal (Cg * Mρ * Real.log (Real.exp 1 + a⁻¹)) :=
    add_le_add (hinner_le_H.trans hinner_final) houter_final
  have hcombine : ENNReal.ofReal (Cg * (4 * Real.pi * Cρ) * Real.log (Real.exp 1 + a⁻¹)) +
        ENNReal.ofReal (Cg * Mρ * Real.log (Real.exp 1 + a⁻¹)) =
      ENNReal.ofReal (Cg * (4 * Real.pi * Cρ + Mρ) * Real.log (Real.exp 1 + a⁻¹)) := by
    rw [← ENNReal.ofReal_add]
    · congr 1
      ring
    · positivity
    · positivity
  rw [hsplit] at hstep1
  exact hstep1.trans (hsum.trans (le_of_eq hcombine))

end VPFPChaos.Tracking.A4
