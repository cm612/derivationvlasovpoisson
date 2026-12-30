module

public import RieszChaos.ProofsB.S2.S2SpeedInt
public import RieszChaos.ProofsB.S2.S2Scale
public import RieszChaos.ProofsB.S2.S2Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.PeakFunction
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Auxiliary integrals for the first conditional mean

Two elementary estimates:
* the radial integral of `|Y|^{-α}` over a small ball scales as `B^{3-α}`;
* the `W`-integral of `(1 + |ξ₂ - W|²)^{-2} B_l(W)^{1+d}` is bounded by
  `C l^{1+d}`, using `s2_speed_ball_integral_le` and the integrable velocity
  envelope.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos

/-- Integral of `|Y|^{-α}` over the closed ball of radius `2 B`. -/
lemma s2_closedBall_rpow_integral_le {α d B : ℝ} (hα0 : 0 < α) (hα3 : α < 3)
    (hd2 : d ≤ 2 - α) (hB0 : 0 < B) (hB1 : B ≤ 1) :
    (∫ Y : Pos, (Metric.closedBall (0 : Pos) (2 * B)).indicator
        (fun Y : Pos => ‖Y‖ ^ (-α)) Y ∂(volume : Measure Pos))
      ≤ ((3 : ℝ) ^ (3 - α) * SwarmM10.ballRpowIntegral α) * B ^ (1 + d) := by
  have hsub : Metric.closedBall (0 : Pos) (2 * B) ⊆ Metric.ball (0 : Pos) (3 * B) := by
    intro Y hY
    rw [Metric.mem_closedBall, dist_zero_right] at hY
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  let f : Pos → ℝ := fun Y => ‖Y‖ ^ (-α)
  have hf_nonneg : ∀ Y : Pos, 0 ≤ f Y := fun Y => Real.rpow_nonneg (norm_nonneg Y) _
  have hbig_int : Integrable ((Metric.ball (0 : Pos) (3 * B)).indicator f) volume := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact SwarmM10.integrableOn_rpow_norm_ball (α := α) (r := 3 * B) hα3
  have hsmall_meas : AEStronglyMeasurable
      ((Metric.closedBall (0 : Pos) (2 * B)).indicator f) volume :=
    ((measurable_norm.pow_const (-α)).indicator measurableSet_closedBall).aestronglyMeasurable
  have hle_pt : ∀ Y : Pos,
      (Metric.closedBall (0 : Pos) (2 * B)).indicator f Y ≤
        (Metric.ball (0 : Pos) (3 * B)).indicator f Y := by
    intro Y
    by_cases hY : Y ∈ Metric.closedBall (0 : Pos) (2 * B)
    · have hY' : Y ∈ Metric.ball (0 : Pos) (3 * B) := hsub hY
      rw [Set.indicator_of_mem hY, Set.indicator_of_mem hY']
    · rw [Set.indicator_of_notMem hY]
      exact Set.indicator_nonneg (fun _ _ => hf_nonneg Y) Y
  have hsmall_int : Integrable ((Metric.closedBall (0 : Pos) (2 * B)).indicator f) volume := by
    refine hbig_int.mono' hsmall_meas (Eventually.of_forall fun Y => ?_)
    have h1 := hle_pt Y
    have h2 : 0 ≤ (Metric.closedBall (0 : Pos) (2 * B)).indicator f Y :=
      Set.indicator_nonneg (fun _ _ => hf_nonneg Y) Y
    have h3 : 0 ≤ (Metric.ball (0 : Pos) (3 * B)).indicator f Y :=
      Set.indicator_nonneg (fun _ _ => hf_nonneg Y) Y
    rw [Real.norm_eq_abs, abs_of_nonneg h2]
    exact h1
  have hmono : (∫ Y : Pos, (Metric.closedBall (0 : Pos) (2 * B)).indicator f Y ∂volume)
      ≤ ∫ Y : Pos, (Metric.ball (0 : Pos) (3 * B)).indicator f Y ∂volume :=
    integral_mono hsmall_int hbig_int hle_pt
  have hball_eq := SwarmM10.ball_rpow_integral_eq (α := α) (r := 3 * B) (by positivity)
  have hball_nonneg : 0 ≤ SwarmM10.ballRpowIntegral α := SwarmM10.ballRpowIntegral_nonneg α
  have h3B : (3 * B) ^ (3 - α) * SwarmM10.ballRpowIntegral α
      ≤ ((3 : ℝ) ^ (3 - α) * SwarmM10.ballRpowIntegral α) * B ^ (1 + d) := by
    rw [Real.mul_rpow (by norm_num) hB0.le]
    have hpow : B ^ (3 - α) ≤ B ^ (1 + d) :=
      Real.rpow_le_rpow_of_exponent_ge hB0 hB1 (by linarith)
    have hpow_nonneg : 0 ≤ B ^ (3 - α) := Real.rpow_nonneg hB0.le _
    have h3_nonneg : 0 ≤ (3 : ℝ) ^ (3 - α) := Real.rpow_nonneg (by norm_num) _
    calc (3 : ℝ) ^ (3 - α) * B ^ (3 - α) * SwarmM10.ballRpowIntegral α
        = (3 : ℝ) ^ (3 - α) * (B ^ (3 - α) * SwarmM10.ballRpowIntegral α) := by ring
      _ ≤ (3 : ℝ) ^ (3 - α) * (B ^ (1 + d) * SwarmM10.ballRpowIntegral α) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow hball_nonneg) h3_nonneg
      _ = ((3 : ℝ) ^ (3 - α) * SwarmM10.ballRpowIntegral α) * B ^ (1 + d) := by ring
  calc (∫ Y : Pos, (Metric.closedBall (0 : Pos) (2 * B)).indicator f Y ∂volume)
      ≤ ∫ Y : Pos, (Metric.ball (0 : Pos) (3 * B)).indicator f Y ∂volume := hmono
    _ = (3 * B) ^ (3 - α) * SwarmM10.ballRpowIntegral α := by
        simpa [f] using hball_eq
    _ ≤ ((3 : ℝ) ^ (3 - α) * SwarmM10.ballRpowIntegral α) * B ^ (1 + d) := h3B

/-- The `W`-integral of `(1+|ξ₂-W|²)^{-2} B_l(W)^{1+d}` is `O(l^{1+d})`. -/
lemma s2_W_rho_integral_bound {row : ScalesRow} (hrow : IsSignScaleRow row) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {lval : ℝ}, IsS2Radius row N lval → ∀ ξ₂ : Pos,
        (∫ W : Pos, (1 + ‖ξ₂ - W‖ ^ 2) ^ (-2 : ℝ) *
            (predictionRadius row N lval W) ^ (1 + (row.d : ℝ)) ∂(volume : Measure Pos))
          ≤ C * lval ^ (1 + (row.d : ℝ)) := by
  obtain ⟨hd0, hd5⟩ := s2_row_d_nonneg_and_lt_half hrow
  set d : ℝ := (row.d : ℝ) with hddef
  let q : ℝ := predictionP row * (1 + d)
  have hq0 : 0 ≤ q := by
    have := (s2_predictionP_pos hrow).le
    dsimp [q]
    positivity
  have hq3 : q < 3 := by
    dsimp [q, predictionP, d]
    have h1d : 0 < 1 - (row.d : ℝ) := by linarith
    rw [one_div, inv_mul_eq_div, div_lt_iff₀ h1d]
    linarith
  let V : ℝ := (volume : Measure Pos).real (Metric.ball (0 : Pos) 1)
  have hV0 : 0 ≤ V := measureReal_nonneg
  let I2 : ℝ := ∫ v : Pos, (1 + ‖v‖ ^ 2) ^ (-2 : ℝ) ∂(volume : Measure Pos)
  have hI20 : 0 ≤ I2 := integral_nonneg fun v => by positivity
  let CW : ℝ := 3 * V * (1 / 3 + (Real.sqrt 2) ^ q / (3 - q)) +
    (Real.sqrt 2) ^ q * I2
  have hCW0 : 0 ≤ CW := by
    have hsqrtq : 0 ≤ (Real.sqrt 2) ^ q := Real.rpow_nonneg (Real.sqrt_nonneg 2) _
    have hden : 0 < 3 - q := by linarith
    dsimp [CW]
    positivity
  refine ⟨CW, hCW0, ?_⟩
  intro N hN lval hlval ξ₂
  have hN1 : 1 ≤ N := by omega
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact s2_signB_pos row hN
    · exact s2_signBPrime_pos row hN
  have hlh : lval < signH row N := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact (s2_radius_lt_h hrow hN).1
    · exact (s2_radius_lt_h hrow hN).2
  have hθ0 : 0 < predictionTheta row N lval := s2_predictionTheta_pos row hN1 hlpos
  have hθ1 : predictionTheta row N lval ≤ 1 :=
    (s2_predictionTheta_lt_one hrow hN1 hlpos hlh).le
  have hRcont : Continuous (fun W : Pos => s2RhoR (predictionTheta row N lval) ‖W‖ ^ (-q)) := by
    unfold s2RhoR
    refine Continuous.rpow_const ?_ ?_
    · refine Continuous.sqrt ?_
      refine Continuous.div ?_ ?_ ?_
      · exact continuous_const.add ((continuous_norm).pow 2)
      · exact continuous_const.add ((continuous_norm).pow 2)
      · intro W; positivity
    · intro W; left; exact (s2RhoR_pos hθ0).ne'
  have hRpos : ∀ W : Pos, 0 < s2RhoR (predictionTheta row N lval) ‖W‖ :=
    fun W => s2RhoR_pos hθ0
  have hRge_theta : ∀ W : Pos,
      predictionTheta row N lval ≤ s2RhoR (predictionTheta row N lval) ‖W‖ :=
    fun W => s2RhoR_ge_theta hθ0 hθ1
  have hRle_theta : ∀ W : Pos,
      s2RhoR (predictionTheta row N lval) ‖W‖ ^ (-q) ≤ predictionTheta row N lval ^ (-q) := by
    intro W
    exact Real.rpow_le_rpow_of_nonpos hθ0 (hRge_theta W) (by linarith : -q ≤ 0)
  have hRnonneg : ∀ W : Pos, 0 ≤ s2RhoR (predictionTheta row N lval) ‖W‖ ^ (-q) :=
    fun W => Real.rpow_nonneg (hRpos W).le _
  have hweight_int : Integrable (fun W : Pos => (1 + ‖ξ₂ - W‖ ^ 2) ^ (-2 : ℝ)) volume := by
    have h0 : Integrable (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) volume :=
      ProofsB.integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)
    simpa using h0.comp_sub_left ξ₂
  have hweight_val : (∫ W : Pos, (1 + ‖ξ₂ - W‖ ^ 2) ^ (-2 : ℝ) ∂volume) = I2 := by
    have h := MeasureTheory.integral_sub_left_eq_self
      (fun v : Pos => (1 + ‖v‖ ^ 2) ^ (-2 : ℝ)) volume ξ₂
    exact h
  have hProd_int : Integrable (fun W : Pos =>
      (1 + ‖ξ₂ - W‖ ^ 2) ^ (-2 : ℝ) *
        s2RhoR (predictionTheta row N lval) ‖W‖ ^ (-q)) volume := by
    have hmeas : AEStronglyMeasurable (fun W : Pos =>
        (1 + ‖ξ₂ - W‖ ^ 2) ^ (-2 : ℝ) *
          s2RhoR (predictionTheta row N lval) ‖W‖ ^ (-q)) volume :=
      (hweight_int.aestronglyMeasurable.mul hRcont.aestronglyMeasurable)
    refine Integrable.mono' (hweight_int.const_mul (predictionTheta row N lval ^ (-q))) hmeas ?_
    refine Eventually.of_forall fun W => ?_
    have hw0 : 0 ≤ (1 + ‖ξ₂ - W‖ ^ 2) ^ (-2 : ℝ) :=
      Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖ξ₂ - W‖ ^ 2) _
    have hr := hRle_theta W
    have hR0 := hRnonneg W
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw0 hR0)]
    calc (1 + ‖ξ₂ - W‖ ^ 2) ^ (-2 : ℝ) *
          s2RhoR (predictionTheta row N lval) ‖W‖ ^ (-q)
        = (1 + ‖ξ₂ - W‖ ^ 2) ^ (-2 : ℝ) *
            s2RhoR (predictionTheta row N lval) ‖W‖ ^ (-q) := rfl
      _ ≤ (1 + ‖ξ₂ - W‖ ^ 2) ^ (-2 : ℝ) * predictionTheta row N lval ^ (-q) :=
          mul_le_mul_of_nonneg_left hr hw0
      _ = predictionTheta row N lval ^ (-q) * (1 + ‖ξ₂ - W‖ ^ 2) ^ (-2 : ℝ) := by ring
  have hball_fin : (volume : Measure Pos) (Metric.closedBall (0 : Pos) 1) < ⊤ :=
    (isCompact_closedBall (0 : Pos) 1).measure_lt_top
  have hR_ball_int : IntegrableOn
      (fun W : Pos => s2RhoR (predictionTheta row N lval) ‖W‖ ^ (-q))
      (Metric.closedBall (0 : Pos) 1) volume := by
    refine MeasureTheory.IntegrableOn.of_bound hball_fin
      ((hRcont.aestronglyMeasurable).restrict) (predictionTheta row N lval ^ (-q)) ?_
    filter_upwards with W
    rw [Real.norm_eq_abs, abs_of_nonneg (hRnonneg W)]
    exact hRle_theta W
  have hsmall_mono : (∫ W in Metric.closedBall (0 : Pos) 1,
        (1 + ‖ξ₂ - W‖ ^ 2) ^ (-2 : ℝ) *
          s2RhoR (predictionTheta row N lval) ‖W‖ ^ (-q) ∂volume)
      ≤ ∫ W in Metric.closedBall (0 : Pos) 1,
          s2RhoR (predictionTheta row N lval) ‖W‖ ^ (-q) ∂volume := by
    refine setIntegral_mono_on hProd_int.integrableOn hR_ball_int measurableSet_closedBall ?_
    intro W hW
    have hwle : (1 + ‖ξ₂ - W‖ ^ 2) ^ (-2 : ℝ) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ 1 + ‖ξ₂ - W‖ ^ 2 := by nlinarith [sq_nonneg ‖ξ₂ - W‖]
      exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
    have hr0 := hRnonneg W
    calc (1 + ‖ξ₂ - W‖ ^ 2) ^ (-2 : ℝ) *
          s2RhoR (predictionTheta row N lval) ‖W‖ ^ (-q)
        ≤ 1 * s2RhoR (predictionTheta row N lval) ‖W‖ ^ (-q) :=
          mul_le_mul_of_nonneg_right hwle hr0
      _ = s2RhoR (predictionTheta row N lval) ‖W‖ ^ (-q) := one_mul _
  have hball_bound : (∫ W in Metric.closedBall (0 : Pos) 1,
        s2RhoR (predictionTheta row N lval) ‖W‖ ^ (-q) ∂volume)
      ≤ 3 * V * (1 / 3 + (Real.sqrt 2) ^ q / (3 - q)) := by
    have hspeed := s2_speed_ball_integral_le (θ := predictionTheta row N lval) (q := q)
      hθ0 hθ1 hq0 hq3
    have hind : (∫ W in Metric.closedBall (0 : Pos) 1,
          s2RhoR (predictionTheta row N lval) ‖W‖ ^ (-q) ∂volume)
        = ∫ W : Pos, (Metric.closedBall (0 : Pos) 1).indicator
            (fun W : Pos => s2RhoR (predictionTheta row N lval) ‖W‖ ^ (-q)) W
              ∂(volume : Measure Pos) := by
      rw [integral_indicator measurableSet_closedBall]
    rw [hind]
    simpa [V] using hspeed
  have hRcompl : ∀ W ∈ (Metric.closedBall (0 : Pos) 1)ᶜ,
      s2RhoR (predictionTheta row N lval) ‖W‖ ^ (-q) ≤ (Real.sqrt 2) ^ q := by
    intro W hW
    have hW1 : 1 < ‖W‖ := by
      have hnot : ¬ ‖W‖ ≤ 1 := by
        intro hle
        apply hW
        simpa [Metric.mem_closedBall, dist_eq_zero, dist_eq_norm] using hle
      exact lt_of_not_ge hnot
    have hWsq : 1 < ‖W‖ ^ 2 := by nlinarith [norm_nonneg W]
    have hsq : (1 / 2 : ℝ) ≤ s2RhoR (predictionTheta row N lval) ‖W‖ ^ 2 := by
      unfold s2RhoR
      rw [Real.sq_sqrt (by positivity)]
      have hden : 0 < 1 + ‖W‖ ^ 2 := by positivity
      have hnum : ‖W‖ ^ 2 ≤ predictionTheta row N lval ^ 2 + ‖W‖ ^ 2 := by
        nlinarith [sq_nonneg (predictionTheta row N lval)]
      have hfrac : (1 / 2 : ℝ) ≤ ‖W‖ ^ 2 / (1 + ‖W‖ ^ 2) := by
        rw [le_div_iff₀ hden]
        nlinarith
      have hdenle : 1 + ‖W‖ ^ 2 ≤ 2 * ‖W‖ ^ 2 := by linarith
      have hfrac2 : ‖W‖ ^ 2 / (1 + ‖W‖ ^ 2) ≤
          (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) / (1 + ‖W‖ ^ 2) := by
        exact div_le_div_of_nonneg_right hnum hden.le
      exact hfrac.trans hfrac2
    have hinv_sq : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hρge : (Real.sqrt 2)⁻¹ ≤ s2RhoR (predictionTheta row N lval) ‖W‖ := by
      have hleft : 0 ≤ (Real.sqrt 2)⁻¹ := by positivity
      exact (sq_le_sq₀ hleft (hRpos W).le).mp (by rw [hinv_sq]; exact hsq)
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (Real.sqrt 2)⁻¹)
      hρge (by linarith : -q ≤ 0)
    have heq : ((Real.sqrt 2)⁻¹) ^ (-q) = (Real.sqrt 2) ^ q := by
      rw [Real.inv_rpow (Real.sqrt_nonneg 2)]
      rw [← Real.rpow_neg (Real.sqrt_nonneg 2)]
      congr 1
      ring
    rwa [heq] at hpow
  have hcomp_mono : (∫ W in (Metric.closedBall (0 : Pos) 1)ᶜ,
        (1 + ‖ξ₂ - W‖ ^ 2) ^ (-2 : ℝ) *
          s2RhoR (predictionTheta row N lval) ‖W‖ ^ (-q) ∂volume)
      ≤ ∫ W in (Metric.closedBall (0 : Pos) 1)ᶜ,
          (1 + ‖ξ₂ - W‖ ^ 2) ^ (-2 : ℝ) * (Real.sqrt 2) ^ q ∂volume := by
    have hRHS_int : IntegrableOn (fun W : Pos =>
        (1 + ‖ξ₂ - W‖ ^ 2) ^ (-2 : ℝ) * (Real.sqrt 2) ^ q)
        (Metric.closedBall (0 : Pos) 1)ᶜ volume :=
      (hweight_int.mul_const ((Real.sqrt 2) ^ q)).integrableOn
    refine setIntegral_mono_on hProd_int.integrableOn hRHS_int measurableSet_closedBall.compl ?_
    intro W hW
    have hw0 : 0 ≤ (1 + ‖ξ₂ - W‖ ^ 2) ^ (-2 : ℝ) :=
      Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖ξ₂ - W‖ ^ 2) _
    exact mul_le_mul_of_nonneg_left (hRcompl W hW) hw0
  have hcomp_val : (∫ W in (Metric.closedBall (0 : Pos) 1)ᶜ,
          (1 + ‖ξ₂ - W‖ ^ 2) ^ (-2 : ℝ) * (Real.sqrt 2) ^ q ∂volume)
      ≤ (Real.sqrt 2) ^ q * I2 := by
    have h1 : (∫ W in (Metric.closedBall (0 : Pos) 1)ᶜ,
          (1 + ‖ξ₂ - W‖ ^ 2) ^ (-2 : ℝ) * (Real.sqrt 2) ^ q ∂volume)
        = (Real.sqrt 2) ^ q *
            ∫ W in (Metric.closedBall (0 : Pos) 1)ᶜ,
              (1 + ‖ξ₂ - W‖ ^ 2) ^ (-2 : ℝ) ∂volume := by
      simp_rw [mul_comm _ ((Real.sqrt 2) ^ q)]
      rw [integral_const_mul]
    rw [h1]
    have hle : (∫ W in (Metric.closedBall (0 : Pos) 1)ᶜ,
          (1 + ‖ξ₂ - W‖ ^ 2) ^ (-2 : ℝ) ∂volume) ≤ I2 := by
      have h := setIntegral_le_integral (μ := volume) (s := (Metric.closedBall (0 : Pos) 1)ᶜ)
        hweight_int (Eventually.of_forall fun W =>
          Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖ξ₂ - W‖ ^ 2) _)
      rwa [hweight_val] at h
    exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (Real.sqrt_nonneg 2) _)
  have hsplit := MeasureTheory.integral_add_compl
    (μ := (volume : Measure Pos)) (s := Metric.closedBall (0 : Pos) 1) measurableSet_closedBall hProd_int
  have hI_bound : (∫ W : Pos, (1 + ‖ξ₂ - W‖ ^ 2) ^ (-2 : ℝ) *
        s2RhoR (predictionTheta row N lval) ‖W‖ ^ (-q) ∂volume) ≤ CW := by
    rw [← hsplit]
    calc (∫ W in Metric.closedBall (0 : Pos) 1,
          (1 + ‖ξ₂ - W‖ ^ 2) ^ (-2 : ℝ) *
            s2RhoR (predictionTheta row N lval) ‖W‖ ^ (-q) ∂volume) +
        (∫ W in (Metric.closedBall (0 : Pos) 1)ᶜ,
          (1 + ‖ξ₂ - W‖ ^ 2) ^ (-2 : ℝ) *
            s2RhoR (predictionTheta row N lval) ‖W‖ ^ (-q) ∂volume)
        ≤ 3 * V * (1 / 3 + (Real.sqrt 2) ^ q / (3 - q)) +
            (Real.sqrt 2) ^ q * I2 := by
          have h1 := hsmall_mono.trans hball_bound
          exact add_le_add h1 (hcomp_mono.trans hcomp_val)
      _ = CW := rfl
  have hBpow_eq : ∀ W : Pos, (predictionRadius row N lval W) ^ (1 + d) =
      lval ^ (1 + d) * s2RhoR (predictionTheta row N lval) ‖W‖ ^ (-q) := by
    intro W
    have hρpos : 0 < predictionRho row N lval W := predictionRho_pos row N lval W hθ0
    unfold predictionRadius
    rw [Real.mul_rpow hlpos.le (Real.rpow_nonneg hρpos.le _)]
    congr 1
    calc (predictionRho row N lval W ^ (-predictionP row)) ^ (1 + d)
        = predictionRho row N lval W ^ ((-predictionP row) * (1 + d)) := by
          rw [← Real.rpow_mul hρpos.le]
      _ = predictionRho row N lval W ^ (-(predictionP row * (1 + d))) := by
          congr 1
          ring
      _ = predictionRho row N lval W ^ (-q) := rfl
      _ = s2RhoR (predictionTheta row N lval) ‖W‖ ^ (-q) := by
          rw [s2_predictionRho_eq_s2RhoR]
  calc (∫ W : Pos, (1 + ‖ξ₂ - W‖ ^ 2) ^ (-2 : ℝ) *
        (predictionRadius row N lval W) ^ (1 + d) ∂volume)
      = ∫ W : Pos, lval ^ (1 + d) * ((1 + ‖ξ₂ - W‖ ^ 2) ^ (-2 : ℝ) *
          s2RhoR (predictionTheta row N lval) ‖W‖ ^ (-q)) ∂volume := by
        refine integral_congr_ae (Eventually.of_forall fun W => ?_)
        dsimp only
        rw [hBpow_eq W]
        ring
    _ = lval ^ (1 + d) * ∫ W : Pos, (1 + ‖ξ₂ - W‖ ^ 2) ^ (-2 : ℝ) *
          s2RhoR (predictionTheta row N lval) ‖W‖ ^ (-q) ∂volume := by
        rw [integral_const_mul]
    _ ≤ lval ^ (1 + d) * CW := by
        exact mul_le_mul_of_nonneg_left hI_bound (Real.rpow_nonneg hlpos.le _)
    _ = CW * lval ^ (1 + d) := by ring

/-- Integrability of `|x - y|^{-α}` on a closed ball around `x`. -/
lemma s2_shifted_closedBall_rpow_integrable {α : ℝ} (hα3 : α < 3) (x : Pos) (r : ℝ)
    (hr : 0 ≤ r) :
    Integrable (fun y : Pos =>
        (Metric.closedBall x r).indicator (fun y : Pos => ‖x - y‖ ^ (-α)) y)
      (volume : Measure Pos) := by
  let f0 : Pos → ℝ := fun y =>
    (Metric.closedBall (0 : Pos) r).indicator (fun y : Pos => ‖y‖ ^ (-α)) y
  have hsub : Metric.closedBall (0 : Pos) r ⊆ Metric.ball (0 : Pos) (r + 1) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have h0_on : IntegrableOn (fun y : Pos => ‖y‖ ^ (-α))
      (Metric.closedBall (0 : Pos) r) volume :=
    (SwarmM10.integrableOn_rpow_norm_ball (α := α) (r := r + 1) hα3).mono_set hsub
  have h0 : Integrable f0 volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr h0_on
  have hcomp : Integrable (fun y : Pos => f0 (x - y)) volume := h0.comp_sub_left x
  refine hcomp.congr (Eventually.of_forall fun y => ?_)
  dsimp only [f0]
  by_cases hy : y ∈ Metric.closedBall x r
  · have hmem : x - y ∈ Metric.closedBall (0 : Pos) r := by
      rw [Metric.mem_closedBall] at hy ⊢
      rwa [dist_zero_right, norm_sub_rev]
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hmem]
  · have hmem : x - y ∉ Metric.closedBall (0 : Pos) r := by
      intro h
      apply hy
      rw [Metric.mem_closedBall] at h ⊢
      rwa [dist_zero_right, norm_sub_rev] at h
    rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hmem]

/-- Translation invariance of the closed-ball radial integral of `|·|^{-α}`. -/
lemma s2_integral_closedBall_sub_rpow (α r : ℝ) (x : Pos) :
    (∫ y : Pos,
        (Metric.closedBall x r).indicator (fun y : Pos => ‖x - y‖ ^ (-α)) y
          ∂(volume : Measure Pos))
      = ∫ Y : Pos,
          (Metric.closedBall (0 : Pos) r).indicator (fun Y : Pos => ‖Y‖ ^ (-α)) Y
            ∂(volume : Measure Pos) := by
  let F : Pos → ℝ := fun Y =>
    (Metric.closedBall (0 : Pos) r).indicator (fun Y : Pos => ‖Y‖ ^ (-α)) Y
  have hfun : (fun y : Pos =>
      (Metric.closedBall x r).indicator (fun y : Pos => ‖x - y‖ ^ (-α)) y)
      = fun y => F (x - y) := by
    funext y
    dsimp only [F]
    by_cases hy : y ∈ Metric.closedBall x r
    · have hmem : x - y ∈ Metric.closedBall (0 : Pos) r := by
        rw [Metric.mem_closedBall] at hy ⊢
        rwa [dist_zero_right, norm_sub_rev]
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hmem]
    · have hmem : x - y ∉ Metric.closedBall (0 : Pos) r := by
        intro h
        apply hy
        rw [Metric.mem_closedBall] at h ⊢
        rwa [dist_zero_right, norm_sub_rev] at h
      rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hmem]
  rw [hfun]
  exact MeasureTheory.integral_sub_left_eq_self F volume x

end RieszChaos
