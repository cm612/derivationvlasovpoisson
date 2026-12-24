module

public import ChaosF.Setting.Basic
public import ChaosF.Level1.Proofs.FirstOrderHelpers
public import ChaosF.Level1.Proofs.TaylorBall
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

@[expose] public section

/-! Proof of `first_order_cancellation` (Part F, Level 1, 1.2b). Frozen statement: `ChaosF/Level1/Shells.lean`. -/

open MeasureTheory Set Metric
open scoped ENNReal

namespace ChaosF.Proofs

theorem first_order_cancellation_proof {ρ K₂ : ℝ} (hρ : 0 < ρ) (D : Pos → Pos) (hDc : Continuous D)
    (hsupp : ∀ x, ρ < ‖x‖ → D x = 0) (hodd : ∀ x, D (-x) = -D x)
    (hdiff : ∀ x, x ≠ 0 → DifferentiableAt ℝ D x) (hint : Integrable (fun x => ‖fderiv ℝ D x‖))
    (T : Pos → (Pos →L[ℝ] Pos)) (hT : ContDiffOn ℝ 2 T (closedBall 0 ρ))
    (hT2 : ∀ x ∈ closedBall (0 : Pos) ρ, ‖iteratedFDerivWithin ℝ 2 T (closedBall 0 ρ) x‖ ≤ K₂) :
    ‖∫ Y, ∑ m : Fin 3, inner ℝ (fderiv ℝ D Y (EuclideanSpace.single m 1)) (T Y (EuclideanSpace.single m 1))‖ ≤
      2 * K₂ * ρ ^ 2 * ∫ Y, ‖fderiv ℝ D Y‖ := by
  have hK0 : 0 ≤ K₂ := le_trans (norm_nonneg _) (hT2 0 (mem_closedBall_self hρ.le))
  -- the derivative of `D` vanishes outside the ball
  have hAzero : ∀ Y : Pos, ρ < ‖Y‖ → fderiv ℝ D Y = 0 := by
    intro Y hY
    have hopen : IsOpen {z : Pos | ρ < ‖z‖} := isOpen_lt continuous_const continuous_norm
    have hev : D =ᶠ[nhds Y] fun _ => (0 : Pos) := by
      filter_upwards [hopen.mem_nhds hY] with z hz
      exact hsupp z hz
    rw [hev.fderiv_eq]
    simp
  -- the derivative is even off `0`
  have hEven : ∀ Y : Pos, Y ≠ 0 → fderiv ℝ D (-Y) = fderiv ℝ D Y := by
    intro Y hY
    have h1 : HasFDerivAt (fun x => D (-x)) ((fderiv ℝ D (-Y)).comp (-(ContinuousLinearMap.id ℝ Pos))) Y :=
      (hdiff (-Y) (neg_ne_zero.2 hY)).hasFDerivAt.comp Y (hasFDerivAt_id Y).neg
    have hfun : (fun x => D (-x)) = fun x => -D x := funext hodd
    have h2 : HasFDerivAt (fun x => D (-x)) (-(fderiv ℝ D Y)) Y := by
      rw [hfun]; exact (hdiff Y hY).hasFDerivAt.neg
    have h3 := h1.unique h2
    refine ContinuousLinearMap.ext fun v => ?_
    have h4 := congrArg (fun M : Pos →L[ℝ] Pos => M v) h3
    simpa [ContinuousLinearMap.comp_apply, map_neg] using h4
  -- the three pieces of the integrand
  set T0 : Pos →L[ℝ] Pos := T 0 with hT0
  set L : Pos →L[ℝ] (Pos →L[ℝ] Pos) := fderiv ℝ T 0 with hL
  set R : Pos → (Pos →L[ℝ] Pos) := fun Y => T Y - T0 - L Y with hR
  set S : Set Pos := ball (0 : Pos) ρ with hS
  let G0 : Pos → ℝ := fun Y => ∑ m : Fin 3, inner ℝ (fderiv ℝ D Y (EuclideanSpace.single m 1)) (T0 (EuclideanSpace.single m 1))
  let G1 : Pos → ℝ := fun Y => ∑ m : Fin 3, inner ℝ (fderiv ℝ D Y (EuclideanSpace.single m 1)) (L Y (EuclideanSpace.single m 1))
  let G2 : Pos → ℝ := fun Y => ∑ m : Fin 3, inner ℝ (fderiv ℝ D Y (EuclideanSpace.single m 1)) (R Y (EuclideanSpace.single m 1))
  let F : Pos → ℝ := fun Y => ∑ m : Fin 3, inner ℝ (fderiv ℝ D Y (EuclideanSpace.single m 1)) (T Y (EuclideanSpace.single m 1))
  have hTdec : ∀ Y u, T Y u = R Y u + T0 u + L Y u := by
    intro Y u; simp [hR]; abel
  have hsplit : ∀ Y, F Y = G0 Y + G1 Y + G2 Y := by
    intro Y
    simp only [F, G0, G1, G2, hTdec, inner_add_right, Finset.sum_add_distrib]
    ring
  -- values outside the ball
  have hF_out : ∀ Y, ρ < ‖Y‖ → F Y = 0 := fun Y hY => by simp [F, hAzero Y hY]
  have hG0_out : ∀ Y, ρ < ‖Y‖ → G0 Y = 0 := fun Y hY => by simp [G0, hAzero Y hY]
  have hG1_out : ∀ Y, ρ < ‖Y‖ → G1 Y = 0 := fun Y hY => by simp [G1, hAzero Y hY]
  have hG2_out : ∀ Y, ρ < ‖Y‖ → G2 Y = 0 := fun Y hY => by simp [G2, hAzero Y hY]
  -- reduction of integrals over all of `Pos` to the ball
  have ball_eq : ∀ H : Pos → ℝ, (∀ Y, ρ < ‖Y‖ → H Y = 0) → ∫ Y in S, H Y = ∫ Y, H Y := by
    intro H hH
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    have hsph : volume (sphere (0 : Pos) ρ) = 0 := Measure.addHaar_sphere _ _ _
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hsph] with Y hYs hYS
    apply hH
    have h1 : ρ ≤ ‖Y‖ := not_lt.1 (fun h => hYS (by simpa [hS, mem_ball_zero_iff] using h))
    have h2 : ‖Y‖ ≠ ρ := fun h => hYs (by simpa [mem_sphere_zero_iff_norm] using h)
    exact lt_of_le_of_ne h1 (Ne.symm h2)
  -- measurability
  have hAm : ∀ u : Pos, Measurable (fun Y => fderiv ℝ D Y u) := fun u =>
    (continuous_eval_const u).measurable.comp (measurable_fderiv ℝ D)
  have hAint : ∀ u : Pos, Integrable (fun Y => fderiv ℝ D Y u) := by
    intro u
    refine Integrable.mono' (hint.mul_const ‖u‖) (hAm u).aestronglyMeasurable (ae_of_all _ fun Y => ?_)
    exact (fderiv ℝ D Y).le_opNorm u
  have hinner_int : ∀ (c u : Pos), Integrable (fun Y => inner ℝ (fderiv ℝ D Y u) c) := by
    intro c u
    have h := (innerSL ℝ c).integrable_comp (hAint u)
    refine h.congr (ae_of_all _ fun Y => ?_)
    simp only [innerSL_apply_apply]
    exact real_inner_comm _ _
  have hinner_meas : ∀ (c u : Pos), Measurable (fun Y => inner ℝ (fderiv ℝ D Y u) c) := fun c u =>
    (hAm u).inner measurable_const
  -- the zeroth term: integrable, integral zero
  have hG0int : Integrable G0 := by
    refine Integrable.mono' (hint.mul_const (3 * ‖T0‖)) ?_ (ae_of_all _ fun Y => ?_)
    · exact (Finset.measurable_sum _ fun m _ => hinner_meas _ _).aestronglyMeasurable
    · simp only [G0]
      rw [Real.norm_eq_abs]
      have h1 := trace_bound (fderiv ℝ D Y) T0
      have e : 3 * ‖fderiv ℝ D Y‖ * ‖T0‖ = ‖fderiv ℝ D Y‖ * (3 * ‖T0‖) := by ring
      linarith
  have hI0 : ∫ Y, G0 Y = 0 := by
    have hterm : ∀ m : Fin 3, ∫ Y, inner ℝ (fderiv ℝ D Y (EuclideanSpace.single m 1)) (T0 (EuclideanSpace.single m 1)) = 0 := by
      intro m
      have hc := integral_inner (𝕜 := ℝ) (hAint (EuclideanSpace.single m 1)) (T0 (EuclideanSpace.single m 1))
      have hz := integral_fderiv_vec_zero hρ D hDc hsupp hdiff hint (EuclideanSpace.single m 1)
      calc ∫ Y, inner ℝ (fderiv ℝ D Y (EuclideanSpace.single m 1)) (T0 (EuclideanSpace.single m 1))
          = ∫ Y, inner ℝ (T0 (EuclideanSpace.single m 1)) (fderiv ℝ D Y (EuclideanSpace.single m 1)) := by
            congr 1; funext Y; exact real_inner_comm _ _
        _ = inner ℝ (T0 (EuclideanSpace.single m 1)) (∫ Y, fderiv ℝ D Y (EuclideanSpace.single m 1)) := hc
        _ = 0 := by rw [hz]; simp
    simp only [G0]
    rw [integral_finsetSum]
    · simp only [hterm, Finset.sum_const_zero]
    · intro m _
      exact hinner_int _ _
  -- the linear term: odd, hence integral zero
  have hG1_odd : ∀ Y, G1 (-Y) = -G1 Y := by
    intro Y
    by_cases hY : Y = 0
    · subst hY; simp [G1]
    · simp [G1, hEven Y hY, inner_neg_right, Finset.sum_neg_distrib]
  have hI1 : ∫ Y, G1 Y = 0 := by
    have h := integral_neg_eq_self G1 volume
    simp only [hG1_odd, integral_neg] at h
    linarith
  have hLm : ∀ u : Pos, Measurable (fun Y => L Y u) := fun u =>
    (continuous_eval_const u).measurable.comp L.continuous.measurable
  have hG1int : Integrable G1 := by
    refine Integrable.mono' (hint.mul_const (3 * ‖L‖ * ρ)) ?_ (ae_of_all _ fun Y => ?_)
    · exact (Finset.measurable_sum _ fun m _ => (hAm _).inner (hLm _)).aestronglyMeasurable
    · by_cases hY : ρ < ‖Y‖
      · simp only [G1, hAzero Y hY]
        simp
      · push Not at hY
        simp only [G1]
        rw [Real.norm_eq_abs]
        have h1 := trace_bound (fderiv ℝ D Y) (L Y)
        have h2 : ‖L Y‖ ≤ ‖L‖ * ρ := by
          have := L.le_opNorm Y
          have h3 : ‖L‖ * ‖Y‖ ≤ ‖L‖ * ρ := mul_le_mul_of_nonneg_left hY (norm_nonneg L)
          linarith
        have h4 : 3 * ‖fderiv ℝ D Y‖ * ‖L Y‖ ≤ 3 * ‖fderiv ℝ D Y‖ * (‖L‖ * ρ) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        have e : 3 * ‖fderiv ℝ D Y‖ * (‖L‖ * ρ) = ‖fderiv ℝ D Y‖ * (3 * ‖L‖ * ρ) := by ring
        linarith
  -- the remainder on the ball
  have hRbound : ∀ Y ∈ S, ‖G2 Y‖ ≤ 3 / 2 * K₂ * ρ ^ 2 * ‖fderiv ℝ D Y‖ := by
    intro Y hY
    have hYb : ‖Y‖ < ρ := by simpa [hS, mem_ball_zero_iff] using hY
    have hRb : ‖R Y‖ ≤ K₂ / 2 * ‖Y‖ ^ 2 := taylor_rem_ball hρ T hT hT2 Y hYb
    have h1 := trace_bound (fderiv ℝ D Y) (R Y)
    have hsq : ‖Y‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hYb.le 2
    have h2 : ‖R Y‖ ≤ K₂ / 2 * ρ ^ 2 := le_trans hRb (mul_le_mul_of_nonneg_left hsq (by linarith))
    have h3 : 3 * ‖fderiv ℝ D Y‖ * ‖R Y‖ ≤ 3 * ‖fderiv ℝ D Y‖ * (K₂ / 2 * ρ ^ 2) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have e : 3 * ‖fderiv ℝ D Y‖ * (K₂ / 2 * ρ ^ 2) = 3 / 2 * K₂ * ρ ^ 2 * ‖fderiv ℝ D Y‖ := by ring
    have hG2 : G2 Y = ∑ m : Fin 3, inner ℝ (fderiv ℝ D Y (EuclideanSpace.single m 1)) (R Y (EuclideanSpace.single m 1)) := rfl
    rw [hG2, Real.norm_eq_abs]
    linarith
  -- the remainder term on the ball: measurability and integrability
  have hTc : ∀ u : Pos, ContinuousOn (fun Y => T Y u) S := fun u =>
    (hT.continuousOn.mono ball_subset_closedBall).clm_apply continuousOn_const
  have hRm : ∀ u : Pos, AEStronglyMeasurable (fun Y => R Y u) (volume.restrict S) := by
    intro u
    have h1 : (fun Y => R Y u) = fun Y => (T Y u - T0 u) - L Y u := by
      funext Y; simp [hR]
    rw [h1]
    exact (((hTc u).aestronglyMeasurable measurableSet_ball).sub aestronglyMeasurable_const).sub
      (hLm u).aestronglyMeasurable.restrict
  have hG2m : AEStronglyMeasurable G2 (volume.restrict S) := by
    have h : ∀ m ∈ (Finset.univ : Finset (Fin 3)), AEStronglyMeasurable
        (fun Y => inner ℝ (fderiv ℝ D Y (EuclideanSpace.single m 1)) (R Y (EuclideanSpace.single m 1)))
        (volume.restrict S) := fun m _ => ((hAm _).aestronglyMeasurable.restrict).inner (hRm _)
    have := Finset.aestronglyMeasurable_sum Finset.univ h
    convert this using 1
    funext Y
    simp [G2, Finset.sum_apply]
  have hG2bd : ∀ᵐ Y ∂(volume.restrict S), ‖G2 Y‖ ≤ 3 / 2 * K₂ * ρ ^ 2 * ‖fderiv ℝ D Y‖ :=
    (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun Y hY => hRbound Y hY)
  have hG2int : Integrable G2 (volume.restrict S) :=
    Integrable.mono' ((hint.const_mul (3 / 2 * K₂ * ρ ^ 2)).integrableOn) hG2m hG2bd
  -- reduction of the whole integral to the remainder on the ball
  have hFS : ∫ Y, F Y = ∫ Y in S, G2 Y := by
    rw [← ball_eq F hF_out]
    have e1 : ∫ Y in S, F Y = ∫ Y in S, (G0 Y + G1 Y + G2 Y) :=
      setIntegral_congr_fun measurableSet_ball (fun Y _ => hsplit Y)
    have hG01 : Integrable (fun Y => G0 Y + G1 Y) := hG0int.add hG1int
    have e2 : ∫ Y in S, (G0 Y + G1 Y + G2 Y) = (∫ Y in S, (G0 Y + G1 Y)) + ∫ Y in S, G2 Y :=
      integral_add hG01.integrableOn hG2int
    rw [e1, e2, integral_add hG0int.integrableOn hG1int.integrableOn, ball_eq G0 hG0_out,
      ball_eq G1 hG1_out, hI0, hI1]
    ring
  show ‖∫ Y, F Y‖ ≤ 2 * K₂ * ρ ^ 2 * ∫ Y, ‖fderiv ℝ D Y‖
  rw [hFS]
  have hc : 0 ≤ 3 / 2 * K₂ * ρ ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hK0) (sq_nonneg _)
  have hI : 0 ≤ ∫ Y, ‖fderiv ℝ D Y‖ := integral_nonneg fun Y => norm_nonneg _
  have hX : 0 ≤ K₂ * ρ ^ 2 := mul_nonneg hK0 (sq_nonneg _)
  calc ‖∫ Y in S, G2 Y‖
      ≤ ∫ Y in S, 3 / 2 * K₂ * ρ ^ 2 * ‖fderiv ℝ D Y‖ :=
        norm_integral_le_of_norm_le ((hint.const_mul _).integrableOn) hG2bd
    _ ≤ ∫ Y, 3 / 2 * K₂ * ρ ^ 2 * ‖fderiv ℝ D Y‖ :=
        setIntegral_le_integral (hint.const_mul _) (ae_of_all _ fun Y => mul_nonneg hc (norm_nonneg _))
    _ = 3 / 2 * K₂ * ρ ^ 2 * ∫ Y, ‖fderiv ℝ D Y‖ := integral_const_mul _ _
    _ ≤ 2 * K₂ * ρ ^ 2 * ∫ Y, ‖fderiv ℝ D Y‖ := by nlinarith [mul_nonneg hX hI]

end ChaosF.Proofs