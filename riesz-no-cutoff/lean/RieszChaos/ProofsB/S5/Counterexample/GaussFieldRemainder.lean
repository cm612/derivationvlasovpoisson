module
public import RieszChaos.ProofsB.S5.Counterexample.GaussFieldIntegrals
/-! Remainder estimate for the Gaussian Riesz field. -/
@[expose] public section
open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace NNReal
namespace S5Counterexample
open RieszChaos RieszChaos.ProofsB RieszChaos.Geometry

/-- Local (near) part of the Taylor remainder estimate for the Gaussian field. -/
lemma exists_gaussField_remainder_near_bound {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x0 w : Pos), 0 < ‖w‖ → ‖w‖ ≤ 1 / 3 →
      (∫ y in Metric.ball x0 (3 * ‖w‖), gaussPos y *
          ‖rieszKernel α (x0 + w - y) - rieszKernel α (x0 - y) -
            DKsmooth α (x0 - y) w‖ ∂(volume : Measure Pos)) ≤
        C * ‖w‖ ^ (3 - α) := by
  have hRiesz : IsRieszExponent α := ⟨hα1, by linarith⟩
  let M : ℝ := gaussPos 0
  let r1 : ℝ := M * (4 * Real.pi * (4 : ℝ) ^ (3 - α) / (3 - α))
  let r2 : ℝ := M * (4 * Real.pi * (3 : ℝ) ^ (3 - α) / (3 - α))
  let r3 : ℝ := M * ((2 + α) * (4 * Real.pi * (3 : ℝ) ^ (2 - α) / (2 - α)))
  refine ⟨r1 + r2 + r3, ?_, fun x0 w hr0 hr1 => ?_⟩
  · have hM0 : 0 ≤ M := (gaussPos_pos 0).le
    have h3 : 0 < 3 - α := by linarith
    have h2 : 0 < 2 - α := by linarith
    have hpi : 0 < Real.pi := Real.pi_pos
    dsimp [r1, r2, r3]
    positivity
  · set r := ‖w‖
    set A : Set Pos := Metric.ball x0 (3 * r)
    let R : Pos → Pos := fun y =>
      rieszKernel α (x0 + w - y) - rieszKernel α (x0 - y) - DKsmooth α (x0 - y) w
    let f : Pos → ℝ := fun y => gaussPos y * ‖R y‖
    let H : Pos → ℝ := fun y =>
      gaussPos y * ‖rieszKernel α (x0 + w - y)‖ +
        gaussPos y * ‖rieszKernel α (x0 - y)‖ +
        (gaussPos y * ‖DKsmooth α (x0 - y)‖) * r
    have hAmeas : MeasurableSet A := measurableSet_ball
    have hfint : Integrable f volume := by
      -- norm of the integrable vector remainder
      let Aint : Pos → Pos := fun y => gaussPos y • rieszKernel α (x0 + w - y)
      let Bint : Pos → Pos := fun y => gaussPos y • rieszKernel α (x0 - y)
      let Cint : Pos → Pos := fun y => gaussPos y • (DKsmooth α (x0 - y) w)
      have hAi : Integrable Aint volume := gaussField_integrand_integrable hRiesz (x0 + w)
      have hBi : Integrable Bint volume := gaussField_integrand_integrable hRiesz x0
      have hLi := gaussFieldDeriv_integrand_integrable hα1 hα2 x0
      have hCi : Integrable Cint volume := hLi.apply_continuousLinearMap w
      have hsub : Integrable (fun y : Pos => Aint y - Bint y - Cint y) volume :=
        (hAi.sub hBi).sub hCi
      refine hsub.norm.congr (Filter.Eventually.of_forall fun y => ?_)
      change ‖Aint y - Bint y - Cint y‖ = f y
      simp only [Aint, Bint, Cint, f, R, Aint, Bint, Cint]
      have h1 : gaussPos y • rieszKernel α (x0 + w - y) -
          gaussPos y • rieszKernel α (x0 - y) -
          gaussPos y • (DKsmooth α (x0 - y) w) =
          gaussPos y • (rieszKernel α (x0 + w - y) - rieszKernel α (x0 - y) -
            DKsmooth α (x0 - y) w) := by
        rw [smul_sub, smul_sub]
      rw [h1, norm_smul, Real.norm_of_nonneg (gaussPos_nonneg y)]
    have hHint : Integrable H volume := by
      have h1 : Integrable (fun y : Pos => gaussPos y * ‖rieszKernel α (x0 + w - y)‖)
          volume := integrable_gaussPos_mul_normK hRiesz (x0 + w)
      have h2 : Integrable (fun y : Pos => gaussPos y * ‖rieszKernel α (x0 - y)‖)
          volume := integrable_gaussPos_mul_normK hRiesz x0
      have h3 : Integrable (fun y : Pos => (gaussPos y * ‖DKsmooth α (x0 - y)‖) * r)
          volume := (integrable_gaussPos_mul_normDK hα1 hα2 x0).mul_const r
      refine (h1.add h2).add h3 |>.congr (Filter.Eventually.of_forall fun y => ?_)
      dsimp [H]
    have hHnonneg : 0 ≤ᵐ[volume.restrict A] H :=
      Filter.Eventually.of_forall fun y => by
        dsimp [H]
        have hg := gaussPos_nonneg y
        have hn1 : 0 ≤ ‖rieszKernel α (x0 + w - y)‖ := norm_nonneg _
        have hn2 : 0 ≤ ‖rieszKernel α (x0 - y)‖ := norm_nonneg _
        have hn3 : 0 ≤ ‖DKsmooth α (x0 - y)‖ := norm_nonneg _
        have hr : 0 ≤ r := norm_nonneg w
        positivity
    have hleH : (∫ y in A, f y ∂(volume : Measure Pos)) ≤
        ∫ y in A, H y ∂(volume : Measure Pos) := by
      refine setIntegral_mono_on (hfint.integrableOn) (hHint.integrableOn) hAmeas ?_
      intro y hy
      dsimp [f, H, R]
      have hg := gaussPos_nonneg y
      have htri := norm_sub_le (rieszKernel α (x0 + w - y) - rieszKernel α (x0 - y))
        (DKsmooth α (x0 - y) w)
      have htri1 := norm_sub_le (rieszKernel α (x0 + w - y)) (rieszKernel α (x0 - y))
      have hop : ‖DKsmooth α (x0 - y) w‖ ≤ ‖DKsmooth α (x0 - y)‖ * r := by
        simpa [r] using ContinuousLinearMap.le_opNorm (DKsmooth α (x0 - y)) w
      calc gaussPos y * ‖rieszKernel α (x0 + w - y) - rieszKernel α (x0 - y) -
            DKsmooth α (x0 - y) w‖
          ≤ gaussPos y * (‖rieszKernel α (x0 + w - y)‖ +
              ‖rieszKernel α (x0 - y)‖ + ‖DKsmooth α (x0 - y) w‖) := by
            exact mul_le_mul_of_nonneg_left (by linarith) hg
        _ ≤ gaussPos y * (‖rieszKernel α (x0 + w - y)‖ +
              ‖rieszKernel α (x0 - y)‖ + ‖DKsmooth α (x0 - y)‖ * r) := by
            exact mul_le_mul_of_nonneg_left (by linarith) hg
        _ = H y := by
            dsimp [H]
            ring
    -- the three terms
    have hG1 : (∫ y in A, gaussPos y * ‖rieszKernel α (x0 + w - y)‖
        ∂(volume : Measure Pos)) ≤
        M * (4 * Real.pi * (4 * r) ^ (3 - α) / (3 - α)) := by
      have hsub : A ⊆ Metric.ball (x0 + w) (4 * r) := by
        intro y hy
        have hyx : ‖y - x0‖ < 3 * r := by simpa [A, Metric.mem_ball, dist_eq_norm] using hy
        have hrew : y - (x0 + w) = (y - x0) - w := by abel
        rw [Metric.mem_ball, dist_eq_norm, hrew]
        have hle := norm_sub_le (y - x0) w
        have hw : ‖w‖ = r := rfl
        rw [hw] at hle
        linarith
      have hmono : (∫ y in A, gaussPos y * ‖rieszKernel α (x0 + w - y)‖
          ∂(volume : Measure Pos)) ≤
          ∫ y in Metric.ball (x0 + w) (4 * r),
            gaussPos y * ‖rieszKernel α ((x0 + w) - y)‖ ∂(volume : Measure Pos) := by
        refine setIntegral_mono_set (integrable_gaussPos_mul_normK hRiesz (x0 + w)).integrableOn
          (Filter.Eventually.of_forall fun y => mul_nonneg (gaussPos_nonneg y) (norm_nonneg _))
          (Filter.Eventually.of_forall fun y hy => hsub hy)
      exact hmono.trans (setIntegral_ball_gaussPos_normK_le hRiesz (x0 + w) (by positivity))
    have hG2 : (∫ y in A, gaussPos y * ‖rieszKernel α (x0 - y)‖
        ∂(volume : Measure Pos)) ≤
        M * (4 * Real.pi * (3 * r) ^ (3 - α) / (3 - α)) := by
      have hsub : A = Metric.ball x0 (3 * r) := rfl
      rw [hsub]
      exact setIntegral_ball_gaussPos_normK_le hRiesz x0 (by positivity)
    have hG3 : (∫ y in A, (gaussPos y * ‖DKsmooth α (x0 - y)‖) * r
        ∂(volume : Measure Pos)) ≤
        r * (M * ((2 + α) * (4 * Real.pi * (3 * r) ^ (2 - α) / (2 - α)))) := by
      have hsub : A = Metric.ball x0 (3 * r) := rfl
      rw [hsub]
      have hconst : (∫ y in Metric.ball x0 (3 * r),
          (gaussPos y * ‖DKsmooth α (x0 - y)‖) * r ∂(volume : Measure Pos)) =
          r * (∫ y in Metric.ball x0 (3 * r),
            gaussPos y * ‖DKsmooth α (x0 - y)‖ ∂(volume : Measure Pos)) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with y
        ring
      rw [hconst]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_ball_gaussPos_normDK_le hα1 hα2 x0 (by positivity)) (norm_nonneg w)
    have hsum : (∫ y in A, H y ∂(volume : Measure Pos)) =
        (∫ y in A, gaussPos y * ‖rieszKernel α (x0 + w - y)‖ ∂(volume : Measure Pos)) +
        (∫ y in A, gaussPos y * ‖rieszKernel α (x0 - y)‖ ∂(volume : Measure Pos)) +
        (∫ y in A, (gaussPos y * ‖DKsmooth α (x0 - y)‖) * r ∂(volume : Measure Pos)) := by
      let g1 : Pos → ℝ := fun y => gaussPos y * ‖rieszKernel α (x0 + w - y)‖
      let g2 : Pos → ℝ := fun y => gaussPos y * ‖rieszKernel α (x0 - y)‖
      let g3 : Pos → ℝ := fun y => (gaussPos y * ‖DKsmooth α (x0 - y)‖) * r
      have hg1 : Integrable g1 (volume.restrict A) :=
        (integrable_gaussPos_mul_normK hRiesz (x0 + w)).integrableOn
      have hg2 : Integrable g2 (volume.restrict A) :=
        (integrable_gaussPos_mul_normK hRiesz x0).integrableOn
      have hg3 : Integrable g3 (volume.restrict A) :=
        ((integrable_gaussPos_mul_normDK hα1 hα2 x0).mul_const r).integrableOn
      have hstep1 := integral_add (μ := volume.restrict A)
        (f := fun y => g1 y + g2 y) (g := g3) (hg1.add hg2) hg3
      have hstep2 := integral_add (μ := volume.restrict A)
        (f := g1) (g := g2) hg1 hg2
      have hcomb := hstep1.trans
        (congrArg (fun z => z + ∫ y in A, g3 y ∂(volume : Measure Pos)) hstep2)
      simpa [H, g1, g2, g3] using hcomb
    -- put the powers together
    have hpow4 : (4 * r) ^ (3 - α) = (4 : ℝ) ^ (3 - α) * r ^ (3 - α) :=
      Real.mul_rpow (by norm_num) (norm_nonneg w)
    have hpow3 : (3 * r) ^ (3 - α) = (3 : ℝ) ^ (3 - α) * r ^ (3 - α) :=
      Real.mul_rpow (by norm_num) (norm_nonneg w)
    have hpow3b : (3 * r) ^ (2 - α) = (3 : ℝ) ^ (2 - α) * r ^ (2 - α) :=
      Real.mul_rpow (by norm_num) (norm_nonneg w)
    have hrpow : r ^ (2 - α) * r = r ^ (3 - α) := by
      calc r ^ (2 - α) * r = r ^ (2 - α) * r ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = r ^ (2 - α + 1) := (Real.rpow_add hr0 _ _).symm
        _ = r ^ (3 - α) := by congr 1; ring
    have h1t : M * (4 * Real.pi * (4 * r) ^ (3 - α) / (3 - α)) =
        r1 * r ^ (3 - α) := by
      dsimp [r1]
      rw [hpow4]
      ring
    have h2t : M * (4 * Real.pi * (3 * r) ^ (3 - α) / (3 - α)) =
        r2 * r ^ (3 - α) := by
      dsimp [r2]
      rw [hpow3]
      ring
    have h3t : r * (M * ((2 + α) * (4 * Real.pi * (3 * r) ^ (2 - α) / (2 - α)))) =
        r3 * r ^ (3 - α) := by
      dsimp [r3]
      rw [hpow3b]
      have hrcomm : r * r ^ (2 - α) = r ^ (3 - α) := by
        rw [mul_comm, hrpow]
      calc r * (M * ((2 + α) * (4 * Real.pi * ((3 : ℝ) ^ (2 - α) * r ^ (2 - α)) /
              (2 - α))))
          = (M * ((2 + α) * (4 * Real.pi * (3 : ℝ) ^ (2 - α) / (2 - α)))) *
              (r * r ^ (2 - α)) := by ring
        _ = (M * ((2 + α) * (4 * Real.pi * (3 : ℝ) ^ (2 - α) / (2 - α)))) *
              r ^ (3 - α) := by rw [hrcomm]
    have ht1 : (∫ y in A, gaussPos y * ‖rieszKernel α (x0 + w - y)‖
        ∂(volume : Measure Pos)) ≤ r1 * r ^ (3 - α) := hG1.trans_eq h1t
    have ht2 : (∫ y in A, gaussPos y * ‖rieszKernel α (x0 - y)‖
        ∂(volume : Measure Pos)) ≤ r2 * r ^ (3 - α) := hG2.trans_eq h2t
    have ht3 : (∫ y in A, (gaussPos y * ‖DKsmooth α (x0 - y)‖) * r
        ∂(volume : Measure Pos)) ≤ r3 * r ^ (3 - α) := hG3.trans_eq h3t
    calc (∫ y in A, f y ∂(volume : Measure Pos))
        ≤ ∫ y in A, H y ∂(volume : Measure Pos) := hleH
      _ = _ := hsum
      _ ≤ r1 * r ^ (3 - α) + r2 * r ^ (3 - α) + r3 * r ^ (3 - α) := by
          exact add_le_add (add_le_add ht1 ht2) ht3
      _ = (r1 + r2 + r3) * r ^ (3 - α) := by ring


lemma integrable_gaussField_remainder {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (x0 w : Pos) :
    Integrable (fun y : Pos => gaussPos y *
      ‖rieszKernel α (x0 + w - y) - rieszKernel α (x0 - y) -
        DKsmooth α (x0 - y) w‖) (volume : Measure Pos) := by
  have hRiesz : IsRieszExponent α := ⟨hα1, by linarith⟩
  let Aint : Pos → Pos := fun y => gaussPos y • rieszKernel α (x0 + w - y)
  let Bint : Pos → Pos := fun y => gaussPos y • rieszKernel α (x0 - y)
  let Cint : Pos → Pos := fun y => gaussPos y • (DKsmooth α (x0 - y) w)
  have hAi : Integrable Aint volume := gaussField_integrand_integrable hRiesz (x0 + w)
  have hBi : Integrable Bint volume := gaussField_integrand_integrable hRiesz x0
  have hLi := gaussFieldDeriv_integrand_integrable hα1 hα2 x0
  have hCi : Integrable Cint volume := hLi.apply_continuousLinearMap w
  have hsub : Integrable (fun y : Pos => Aint y - Bint y - Cint y) volume :=
    (hAi.sub hBi).sub hCi
  refine hsub.norm.congr (Filter.Eventually.of_forall fun y => ?_)
  change ‖Aint y - Bint y - Cint y‖ = _
  have h1 : gaussPos y • rieszKernel α (x0 + w - y) -
      gaussPos y • rieszKernel α (x0 - y) -
      gaussPos y • (DKsmooth α (x0 - y) w) =
      gaussPos y • (rieszKernel α (x0 + w - y) - rieszKernel α (x0 - y) -
        DKsmooth α (x0 - y) w) := by
    rw [smul_sub, smul_sub]
  rw [h1, norm_smul, Real.norm_of_nonneg (gaussPos_nonneg y)]

/-- Far part of the Taylor remainder estimate for the Gaussian field. -/
lemma exists_gaussField_remainder_far_bound {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x0 w : Pos), 0 < ‖w‖ → ‖w‖ ≤ 1 / 3 →
      (∫ y in (Metric.ball x0 (3 * ‖w‖))ᶜ, gaussPos y *
          ‖rieszKernel α (x0 + w - y) - rieszKernel α (x0 - y) -
            DKsmooth α (x0 - y) w‖ ∂(volume : Measure Pos)) ≤
        C * ‖w‖ ^ (3 - α) := by
  obtain ⟨Ctay, hCtay0, hCtay⟩ := exists_norm_rieszKernel_taylor_le α hα1.le
  let M : ℝ := gaussPos 0
  let C1 : ℝ := M * (4 * Real.pi * (3 / 2 : ℝ) ^ (1 - α) / (α - 1))
  refine ⟨Ctay * (C1 + 1), ?_, fun x0 w hr0 hr1 => ?_⟩
  · have hM0 : 0 ≤ M := (gaussPos_pos 0).le
    have hαm1 : 0 < α - 1 := by linarith
    dsimp [C1]
    positivity
  · set r := ‖w‖
    set A : Set Pos := Metric.ball x0 (3 * r)
    have hAmeas : MeasurableSet A := measurableSet_ball
    let R : Pos → Pos := fun y =>
      rieszKernel α (x0 + w - y) - rieszKernel α (x0 - y) - DKsmooth α (x0 - y) w
    let f : Pos → ℝ := fun y => gaussPos y * ‖R y‖
    let F : Pos → ℝ := fun y => gaussPos y * ‖x0 - y‖ ^ (-(α + 2))
    have hq_pos : 0 < α + 2 := by linarith
    have h3r_pos : 0 < 3 * r := by positivity
    have hpoint : ∀ y ∈ Aᶜ, f y ≤ Ctay * r ^ 2 * F y := by
      intro y hy
      have hdist : 3 * r ≤ ‖x0 - y‖ := by
        have hnot : ¬ dist y x0 < 3 * r := by simpa [A, Metric.mem_ball] using hy
        have hge : 3 * r ≤ dist y x0 := le_of_not_gt hnot
        simpa [dist_eq_norm, norm_sub_rev] using hge
      set a : Pos := x0 - y
      have ha_ne : a ≠ 0 := by
        intro h0
        have ha_eq : ‖a‖ = ‖x0 - y‖ := rfl
        have hna : ‖a‖ = 0 := by rw [h0, norm_zero]
        linarith
      have hw3 : ‖w‖ ≤ ‖a‖ / 3 := by
        have hwa : ‖a‖ = ‖x0 - y‖ := rfl
        have hwr : ‖w‖ = r := rfl
        rw [hwa, hwr]
        linarith
      have htay := hCtay (a := a) (w := w) ha_ne hw3
      have hDK_eq : DKsmooth α a = fderiv ℝ (rieszKernel α) a :=
        DKsmooth_of_ne_zero ha_ne
      have hR_eq : R y = rieszKernel α (a + w) - rieszKernel α a -
          fderiv ℝ (rieszKernel α) a w := by
        dsimp [R, a]
        rw [show x0 + w - y = (x0 - y) + w by abel, hDK_eq]
      have hnormR : ‖R y‖ ≤ Ctay * ‖a‖ ^ (-(α + 2)) * ‖w‖ ^ 2 := by
        rw [hR_eq]
        exact htay
      have hnormR' : ‖R y‖ ≤ Ctay * r ^ 2 * ‖x0 - y‖ ^ (-(α + 2)) := by
        have hw2 : ‖w‖ ^ 2 = r ^ 2 := rfl
        have han : ‖a‖ = ‖x0 - y‖ := rfl
        rw [hw2, han] at hnormR
        linarith
      dsimp [f, F]
      have hg := gaussPos_nonneg y
      calc gaussPos y * ‖R y‖
          ≤ gaussPos y * (Ctay * r ^ 2 * ‖x0 - y‖ ^ (-(α + 2))) :=
            mul_le_mul_of_nonneg_left hnormR' hg
        _ = Ctay * r ^ 2 * (gaussPos y * ‖x0 - y‖ ^ (-(α + 2))) := by ring
    have hFint : IntegrableOn F Aᶜ volume := by
      have hbase : IntegrableOn (fun y : Pos => gaussPos y * ‖x0 - y‖ ^ (-(α + 2)))
          {y : Pos | 3 * r ≤ ‖x0 - y‖} volume :=
        integrableOn_gaussPos_mul_rpow_ge x0 hq_pos h3r_pos
      have hsub : Aᶜ ⊆ {y : Pos | 3 * r ≤ ‖x0 - y‖} := by
        intro y hy
        have hnot : ¬ dist y x0 < 3 * r := by simpa [A, Metric.mem_ball] using hy
        have hge : 3 * r ≤ dist y x0 := le_of_not_gt hnot
        show 3 * r ≤ ‖x0 - y‖
        simpa [dist_eq_norm, norm_sub_rev] using hge
      exact hbase.mono_set hsub
    have hfint : Integrable f volume := integrable_gaussField_remainder hα1 hα2 x0 w
    have hmono : (∫ y in Aᶜ, f y ∂(volume : Measure Pos)) ≤
        ∫ y in Aᶜ, Ctay * r ^ 2 * F y ∂(volume : Measure Pos) := by
      refine setIntegral_mono_on hfint.integrableOn (hFint.const_mul (Ctay * r ^ 2))
        (MeasurableSet.compl hAmeas) ?_
      intro y hy
      have := hpoint y hy
      linarith
    have hconst : (∫ y in Aᶜ, Ctay * r ^ 2 * F y ∂(volume : Measure Pos)) =
        Ctay * r ^ 2 * (∫ y in Aᶜ, F y ∂(volume : Measure Pos)) := by
      rw [integral_const_mul]
    -- split the complement at radius one
    let B : Set Pos := Metric.ball x0 1
    let T1 : Set Pos := Aᶜ ∩ B
    let T2 : Set Pos := Aᶜ ∩ Bᶜ
    have hBmeas : MeasurableSet B := measurableSet_ball
    have hT1int : IntegrableOn F T1 volume := hFint.mono_set (by intro y hy; exact hy.1)
    have hT2int : IntegrableOn F T2 volume := hFint.mono_set (by intro y hy; exact hy.1)
    have hsplit : (∫ y in Aᶜ, F y ∂(volume : Measure Pos)) =
        (∫ y in T1, F y ∂(volume : Measure Pos)) +
          (∫ y in T2, F y ∂(volume : Measure Pos)) := by
      have hdisj : Disjoint T1 T2 := by
        rw [Set.disjoint_left]
        intro y hy1 hy2
        exact hy2.2 hy1.2
      have hT2meas : MeasurableSet T2 :=
        MeasurableSet.inter (MeasurableSet.compl hAmeas) (MeasurableSet.compl hBmeas)
      have h := setIntegral_union hdisj hT2meas hT1int hT2int
      have hset : T1 ∪ T2 = Aᶜ := by
        ext y
        by_cases hy : y ∈ B <;> simp [T1, T2, hy]
      rw [hset] at h
      exact h
    -- first piece: annulus `3r/2 < |x0-y| < 1`
    let U : Set Pos := {y : Pos | 3 * r / 2 < ‖x0 - y‖ ∧ ‖x0 - y‖ < 1}
    have hT1subU : T1 ⊆ U := by
      intro y hy
      have hyAc : y ∈ Aᶜ := hy.1
      have hyB : y ∈ B := hy.2
      have hge : 3 * r / 2 < ‖x0 - y‖ := by
        have hnot : ¬ dist y x0 < 3 * r := by simpa [A, Metric.mem_ball] using hyAc
        have hge' : 3 * r ≤ dist y x0 := le_of_not_gt hnot
        have hdist' : 3 * r ≤ ‖x0 - y‖ := by simpa [dist_eq_norm, norm_sub_rev] using hge'
        linarith
      have hlt : ‖x0 - y‖ < 1 := by
        have hlt' : dist y x0 < 1 := by simpa [B, Metric.mem_ball] using hyB
        simpa [dist_eq_norm, norm_sub_rev] using hlt'
      exact ⟨hge, hlt⟩
    have hUint : IntegrableOn F U volume := by
      have hbase : IntegrableOn (fun y : Pos => gaussPos y * ‖x0 - y‖ ^ (-(α + 2)))
          {y : Pos | 3 * r / 2 ≤ ‖x0 - y‖} volume :=
        integrableOn_gaussPos_mul_rpow_ge x0 hq_pos (by positivity)
      refine hbase.mono_set ?_
      intro y hy
      exact le_of_lt hy.1
    have hmonoT1 : (∫ y in T1, F y ∂(volume : Measure Pos)) ≤
        ∫ y in U, F y ∂(volume : Measure Pos) := by
      refine setIntegral_mono_set hUint (Filter.Eventually.of_forall fun y =>
        mul_nonneg (gaussPos_nonneg y) (Real.rpow_nonneg (norm_nonneg _) _))
        (Filter.Eventually.of_forall fun y hy => hT1subU hy)
    have hann := setIntegral_gaussPos_mul_rpow_annulus_le x0 (q := α + 2)
      (a := 3 * r / 2) (b := 1) hq_pos (by linarith) (by positivity) (by linarith)
    have hann' : (∫ y in U, F y ∂(volume : Measure Pos)) ≤ C1 * r ^ (1 - α) := by
      refine hann.trans ?_
      have hexp : 3 - (α + 2) = 1 - α := by ring
      rw [hexp]
      have h1pow : (1 : ℝ) ^ (1 - α) = 1 := Real.one_rpow _
      rw [h1pow]
      have hmul : (3 * r / 2) ^ (1 - α) =
          (3 / 2 : ℝ) ^ (1 - α) * r ^ (1 - α) := by
        have hrew : 3 * r / 2 = (3 / 2 : ℝ) * r := by ring
        rw [hrew, Real.mul_rpow (by norm_num) (norm_nonneg w)]
      rw [hmul]
      set A0 : ℝ := (3 / 2 : ℝ) ^ (1 - α) * r ^ (1 - α)
      have hne : (1 - α) ≠ 0 := by linarith
      have hne2 : (α - 1) ≠ 0 := by linarith
      have hfrac : (4 * Real.pi * (1 - A0)) / (1 - α) =
          (4 * Real.pi * A0) / (α - 1) - (4 * Real.pi) / (α - 1) := by
        field_simp [hne, hne2]
        ring
      have hfrac_le : (4 * Real.pi * (1 - A0)) / (1 - α) ≤
          (4 * Real.pi * A0) / (α - 1) := by
        rw [hfrac]
        have hnonneg : 0 ≤ (4 * Real.pi) / (α - 1) := by positivity
        linarith
      have hfinaleq : gaussPos 0 * ((4 * Real.pi * A0) / (α - 1)) =
          C1 * r ^ (1 - α) := by
        dsimp [C1, A0]
        ring
      calc gaussPos 0 * (4 * Real.pi * (1 - A0) / (1 - α))
          ≤ gaussPos 0 * ((4 * Real.pi * A0) / (α - 1)) :=
            mul_le_mul_of_nonneg_left hfrac_le (gaussPos_nonneg 0)
        _ = C1 * r ^ (1 - α) := hfinaleq
    -- second piece: tail `1 ≤ |x0-y|`
    have hT2sub : T2 ⊆ {y : Pos | 1 ≤ ‖x0 - y‖} := by
      intro y hy
      have hyBc : y ∈ Bᶜ := hy.2
      have hnot : ¬ dist y x0 < 1 := by simpa [B, Metric.mem_ball] using hyBc
      have hge : 1 ≤ dist y x0 := le_of_not_gt hnot
      show 1 ≤ ‖x0 - y‖
      simpa [dist_eq_norm, norm_sub_rev] using hge
    have hSint : IntegrableOn F {y : Pos | 1 ≤ ‖x0 - y‖} volume :=
      integrableOn_gaussPos_mul_rpow_ge x0 hq_pos zero_lt_one
    have hmonoT2 : (∫ y in T2, F y ∂(volume : Measure Pos)) ≤
        ∫ y in {y : Pos | 1 ≤ ‖x0 - y‖}, F y ∂(volume : Measure Pos) := by
      refine setIntegral_mono_set hSint (Filter.Eventually.of_forall fun y =>
        mul_nonneg (gaussPos_nonneg y) (Real.rpow_nonneg (norm_nonneg _) _))
        (Filter.Eventually.of_forall fun y hy => hT2sub hy)
    have htail := setIntegral_gaussPos_mul_rpow_compl_le_one x0 (q := α + 2) (by linarith)
    have hT1le : (∫ y in T1, F y ∂(volume : Measure Pos)) ≤ C1 * r ^ (1 - α) :=
      hmonoT1.trans hann'
    have hT2le : (∫ y in T2, F y ∂(volume : Measure Pos)) ≤ 1 :=
      hmonoT2.trans htail
    have hFle : (∫ y in Aᶜ, F y ∂(volume : Measure Pos)) ≤
        C1 * r ^ (1 - α) + 1 := by
      rw [hsplit]
      exact add_le_add hT1le hT2le
    -- combine the powers
    have hrpow_mul : r ^ 2 * r ^ (1 - α) = r ^ (3 - α) := by
      have h2 : r ^ 2 = r ^ (2 : ℝ) := (Real.rpow_two r).symm
      rw [h2]
      calc r ^ (2 : ℝ) * r ^ (1 - α) = r ^ (2 + (1 - α)) := (Real.rpow_add hr0 _ _).symm
        _ = r ^ (3 - α) := by congr 1; ring
    have hr2_le : r ^ 2 ≤ r ^ (3 - α) := by
      have hle1 : r ≤ 1 := by linarith
      have hexp : 3 - α ≤ 2 := by linarith
      have h := Real.rpow_le_rpow_of_exponent_ge hr0 hle1 hexp
      rwa [Real.rpow_two] at h
    calc (∫ y in Aᶜ, f y ∂(volume : Measure Pos))
        ≤ ∫ y in Aᶜ, Ctay * r ^ 2 * F y ∂(volume : Measure Pos) := hmono
      _ = Ctay * r ^ 2 * (∫ y in Aᶜ, F y ∂(volume : Measure Pos)) := hconst
      _ ≤ Ctay * r ^ 2 * (C1 * r ^ (1 - α) + 1) := by
          exact mul_le_mul_of_nonneg_left hFle (mul_nonneg hCtay0 (sq_nonneg r))
      _ = Ctay * C1 * (r ^ 2 * r ^ (1 - α)) + Ctay * r ^ 2 := by ring
      _ = Ctay * C1 * r ^ (3 - α) + Ctay * r ^ 2 := by rw [hrpow_mul]
      _ ≤ Ctay * C1 * r ^ (3 - α) + Ctay * r ^ (3 - α) := by
          exact add_le_add (le_refl (Ctay * C1 * r ^ (3 - α)))
            (mul_le_mul_of_nonneg_left hr2_le hCtay0)
      _ = Ctay * (C1 + 1) * r ^ (3 - α) := by ring

end S5Counterexample
