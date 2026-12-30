module

public import RieszChaos.ProofsB.Sign.SignSwitchGeom

/-!
# Slice-volume and weight estimates for the switch visit bound
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology BigOperators InnerProductSpace

namespace RieszChaos

noncomputable def subLeftEquiv (x : Pos) : Pos ≃ᵐ Pos :=
  (MeasurableEquiv.neg Pos).trans (MeasurableEquiv.addLeft x)

lemma subLeftEquiv_apply (x t : Pos) : subLeftEquiv x t = x - t := by
  simp [subLeftEquiv, sub_eq_add_neg]

lemma measurePreserving_subLeftEquiv (x : Pos) :
    MeasurePreserving (subLeftEquiv x) (volume : Measure Pos) volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.neg Pos) (volume : Measure Pos) volume :=
    Measure.measurePreserving_neg volume
  have h2 : MeasurePreserving (MeasurableEquiv.addLeft x) (volume : Measure Pos) volume :=
    measurePreserving_add_left volume x
  exact h2.comp h1

lemma isClosed_tube (W : Pos) (R T : ℝ) :
    IsClosed {Y : Pos | ∃ τ ∈ Set.Icc (-T) T, ‖Y + τ • W‖ ≤ R} := by
  have hcompact : IsCompact (Set.Icc (-T) T ×ˢ Metric.closedBall (0 : Pos) R) :=
    isCompact_Icc.prod (isCompact_closedBall (0 : Pos) R)
  have hcont : Continuous (fun p : ℝ × Pos => p.2 - p.1 • W) :=
    continuous_snd.sub (continuous_fst.smul continuous_const)
  have himg : (fun p : ℝ × Pos => p.2 - p.1 • W) ''
        (Set.Icc (-T) T ×ˢ Metric.closedBall (0 : Pos) R)
      = {Y : Pos | ∃ τ ∈ Set.Icc (-T) T, ‖Y + τ • W‖ ≤ R} := by
    ext Y
    constructor
    · rintro ⟨p, ⟨hp, hz⟩, rfl⟩
      refine ⟨p.1, hp, ?_⟩
      have hz' : ‖p.2‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      simpa [sub_eq_add_neg, add_assoc] using hz'
    · rintro ⟨τ, hτ, hY⟩
      refine ⟨(τ, Y + τ • W), ⟨hτ, ?_⟩, ?_⟩
      · simpa [Metric.mem_closedBall, dist_eq_norm] using hY
      · change (Y + τ • W) - τ • W = Y
        rw [add_sub_cancel_right]
  rw [← himg]
  exact (hcompact.image hcont).isClosed

lemma switchS_slice_measure_le {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (zi : Phase) (vk : Pos) :
    volume.real {xk : Pos | switchS row N zi (xk, vk) = 1}
      ≤ 5400 * signM row N *
          (predictionRho row N (signB row N) (velocity zi - vk)) ^ (-2 * predictionP row) *
          (1 + ‖velocity zi - vk‖) := by
  set W : Pos := velocity zi - vk
  set B : ℝ := predictionRadius row N (signB row N) W
  set m : ℝ := signm row N
  set b : ℝ := signB row N
  have hbpos : 0 < b := signB_pos row hN
  have hmpos : 0 < m := signm_pos row hN
  have hBpos : 0 < B := by
    simpa [B] using predictionRadius_pos row hN hbpos W
  have hBle : B ≤ m := by
    simpa [B, m] using predictionRadius_le_signm hrow hN W
  have hρpos : 0 < predictionRho row N (signB row N) W :=
    predictionRho_pos row N (signB row N) W (predictionTheta_pos row hN hbpos)
  let e := subLeftEquiv (position zi)
  let tube : Set Pos := {Y : Pos | ∃ τ ∈ Set.Icc (-(3 * m)) (3 * m), ‖Y + τ • W‖ ≤ 3 * B}
  have htube_closed : IsClosed tube := isClosed_tube W (3 * B) (3 * m)
  have hmeas_tube : MeasurableSet tube := htube_closed.measurableSet
  have hsub : {xk : Pos | switchS row N zi (xk, vk) = 1} ⊆ e ⁻¹' tube := by
    intro xk hxk
    have hcond0 : (if switchMinimum row N (position zi - position (xk, vk))
          (velocity zi - velocity (xk, vk)) ≤ 8 then (1 : ℝ) else 0) = 1 := by
      simpa [switchS] using hxk
    have hcond : switchMinimum row N (position zi - xk) (velocity zi - vk) ≤ 8 := by
      by_cases hle : switchMinimum row N (position zi - position (xk, vk))
          (velocity zi - velocity (xk, vk)) ≤ 8
      · simpa [position, velocity] using hle
      · rw [if_neg hle] at hcond0
        norm_num at hcond0
    have hgeom := switchMinimum_le_eight_geometry hN hcond
    simp only [Set.mem_preimage, tube, Set.mem_setOf_eq]
    refine ⟨switchMinimizer row N (position zi - xk) W, ?_, ?_⟩
    · rw [Set.mem_Icc]
      have h1 := hgeom.1
      rw [abs_le] at h1
      exact h1
    · have hY : e xk = position zi - xk := by
        rw [subLeftEquiv_apply]
      rw [hY]
      simpa [B, W] using hgeom.2
  have hmp := measurePreserving_subLeftEquiv (position zi)
  have hpre_real : volume.real (e ⁻¹' tube) = volume.real tube := by
    have hmap := MeasureTheory.map_measureReal_apply (μ := (volume : Measure Pos))
      e.measurable hmeas_tube
    rw [hmp.map_eq] at hmap
    exact hmap.symm
  have htube_fin : volume tube ≠ ⊤ := by
    have hsubball : tube ⊆ Metric.closedBall (0 : Pos) (3 * B + 3 * m * ‖W‖) := by
      intro Y hY
      obtain ⟨τ, hτ, hnorm⟩ := hY
      rw [Metric.mem_closedBall, dist_zero_right]
      have hYeq : Y = (Y + τ • W) - τ • W := by abel
      calc ‖Y‖ = ‖(Y + τ • W) - τ • W‖ := congrArg norm hYeq
        _ ≤ ‖Y + τ • W‖ + ‖τ • W‖ := norm_sub_le _ _
        _ ≤ 3 * B + |τ| * ‖W‖ := by
            have h1 : ‖τ • W‖ = |τ| * ‖W‖ := by rw [norm_smul, Real.norm_eq_abs]
            rw [h1]
            linarith [hnorm]
        _ ≤ 3 * B + 3 * m * ‖W‖ := by
            have hτabs : |τ| ≤ 3 * m := by
              rw [abs_le]
              exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
            have hmul := mul_le_mul_of_nonneg_right hτabs (norm_nonneg W)
            linarith
    exact ne_top_of_le_ne_top
      (measure_closedBall_lt_top (μ := (volume : Measure Pos)) (x := (0 : Pos))
        (r := 3 * B + 3 * m * ‖W‖)).ne (measure_mono hsubball)
  have hpre_fin : volume (e ⁻¹' tube) ≠ ⊤ := by
    rw [← Measure.map_apply e.measurable hmeas_tube, hmp.map_eq]
    exact htube_fin
  have htube_bound := tube_volume_real_le W (R := 3 * B) (T := 3 * m)
    (by positivity) (by positivity)
  have hcalc : 200 * (3 * B) ^ 2 * (3 * B + 3 * m * ‖W‖)
      ≤ 5400 * signM row N *
          (predictionRho row N (signB row N) W) ^ (-2 * predictionP row) * (1 + ‖W‖) := by
    have hB_eq : B = b * (predictionRho row N (signB row N) W) ^ (-predictionP row) := rfl
    have hsignM : signM row N = m * b ^ 2 := rfl
    have hρpow : (predictionRho row N (signB row N) W) ^ (-2 * predictionP row)
        = ((predictionRho row N (signB row N) W) ^ (-predictionP row)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρpos.le]
      congr 1
      ring
    have hmB : m * B ^ 2 = signM row N *
        (predictionRho row N (signB row N) W) ^ (-2 * predictionP row) := by
      rw [hsignM, hρpow, hB_eq]
      ring
    have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
    have hWnn : 0 ≤ ‖W‖ := norm_nonneg W
    have h1 : 3 * B + 3 * m * ‖W‖ ≤ 3 * m + 3 * m * ‖W‖ := by
      nlinarith [hBle]
    have h2 : 200 * (3 * B) ^ 2 * (3 * B + 3 * m * ‖W‖)
        ≤ 200 * (3 * B) ^ 2 * (3 * m + 3 * m * ‖W‖) := by
      gcongr
    have h3 : 200 * (3 * B) ^ 2 * (3 * m + 3 * m * ‖W‖)
        = 5400 * (m * B ^ 2) * (1 + ‖W‖) := by ring
    calc 200 * (3 * B) ^ 2 * (3 * B + 3 * m * ‖W‖)
        ≤ 200 * (3 * B) ^ 2 * (3 * m + 3 * m * ‖W‖) := h2
      _ = 5400 * (m * B ^ 2) * (1 + ‖W‖) := h3
      _ = 5400 * signM row N *
            (predictionRho row N (signB row N) W) ^ (-2 * predictionP row) * (1 + ‖W‖) := by
          rw [hmB]
          ring
  calc volume.real {xk : Pos | switchS row N zi (xk, vk) = 1}
      ≤ volume.real (e ⁻¹' tube) := measureReal_mono hsub hpre_fin
    _ = volume.real tube := hpre_real
    _ ≤ 200 * (3 * B) ^ 2 * (3 * B + 3 * m * ‖W‖) := htube_bound
    _ ≤ 5400 * signM row N *
          (predictionRho row N (signB row N) W) ^ (-2 * predictionP row) * (1 + ‖W‖) := hcalc


lemma rho_pow_eq (row : ScalesRow) (N : ℕ) (lval : ℝ) (W : Pos) :
    (predictionRho row N lval W) ^ (-2 * predictionP row) =
      ((predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) / (1 + ‖W‖ ^ 2)) ^ (-predictionP row) := by
  unfold predictionRho
  have hx : 0 ≤ (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) / (1 + ‖W‖ ^ 2) := by positivity
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  congr 1
  ring

lemma div_two_pow_neg_mul {x p : ℝ} (hx : 0 < x) :
    (x ^ 2 / 2) ^ (-p) = (1 / 2 : ℝ) ^ (-p) * x ^ (-2 * p) := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
  rw [show x ^ 2 / 2 = x ^ 2 * (1 / 2) by ring]
  rw [Real.mul_rpow hx2.le (by norm_num)]
  have h1 : (x ^ 2) ^ (-p) = x ^ (-2 * p) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]
    congr 1
    ring
  rw [h1, mul_comm]


lemma switch_weight_le_A {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {W : Pos}
    (hUθ : ‖W‖ ≤ predictionTheta row N (signB row N)) :
    (1 + ‖W‖) * (predictionRho row N (signB row N) W) ^ (-2 * predictionP row)
      ≤ 2 * (1 / 2 : ℝ) ^ (-predictionP row) *
          (predictionTheta row N (signB row N)) ^ (-2 * predictionP row) := by
  have hbpos : 0 < signB row N := signB_pos row hN
  have hθpos : 0 < predictionTheta row N (signB row N) := predictionTheta_pos row hN hbpos
  have hθ1 : predictionTheta row N (signB row N) ≤ 1 := predictionTheta_le_one hrow hN
  have hp0 : 0 < predictionP row := predictionP_pos hrow
  let θ := predictionTheta row N (signB row N)
  let p := predictionP row
  let U := ‖W‖
  have hU0 : 0 ≤ U := norm_nonneg _
  have hU1 : U ≤ 1 := le_trans hUθ hθ1
  have hθsq1 : θ ^ 2 ≤ 1 := by nlinarith [sq_nonneg θ, hθpos, hθ1]
  have hρeq := rho_pow_eq row N (signB row N) W
  have hratio_ge : θ ^ 2 / 2 ≤ (θ ^ 2 + U ^ 2) / (1 + U ^ 2) := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 1 + U ^ 2)]
    have hU2 : U ^ 2 ≤ 1 := by nlinarith [hU0, hU1]
    nlinarith [hθsq1, hU2, hU0, sq_nonneg θ, sq_nonneg U]
  have hpow : ((θ ^ 2 + U ^ 2) / (1 + U ^ 2)) ^ (-p) ≤ (θ ^ 2 / 2) ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hratio_ge (by linarith : -p ≤ 0)
  have hhalf := div_two_pow_neg_mul (p := p) hθpos
  rw [show (1 + ‖W‖) * (predictionRho row N (signB row N) W) ^ (-2 * predictionP row)
      = (1 + U) * (predictionRho row N (signB row N) W) ^ (-2 * p) from rfl, hρeq]
  calc (1 + U) * ((θ ^ 2 + U ^ 2) / (1 + U ^ 2)) ^ (-p)
      ≤ (1 + U) * (θ ^ 2 / 2) ^ (-p) :=
        mul_le_mul_of_nonneg_left hpow (by linarith [hU0])
    _ ≤ 2 * (θ ^ 2 / 2) ^ (-p) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
    _ = 2 * ((1 / 2 : ℝ) ^ (-p) * θ ^ (-2 * p)) := by rw [hhalf]
    _ = 2 * (1 / 2 : ℝ) ^ (-predictionP row) *
          (predictionTheta row N (signB row N)) ^ (-2 * predictionP row) := by
        simp [θ, p]; ring

lemma switch_weight_le_B {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) {W : Pos}
    (hθU : predictionTheta row N (signB row N) ≤ ‖W‖) (hU1 : ‖W‖ ≤ 1) :
    (1 + ‖W‖) * (predictionRho row N (signB row N) W) ^ (-2 * predictionP row)
      ≤ 2 * (1 / 2 : ℝ) ^ (-predictionP row) * ‖W‖ ^ (-2 * predictionP row) := by
  have hbpos : 0 < signB row N := signB_pos row hN
  have hθpos : 0 < predictionTheta row N (signB row N) := predictionTheta_pos row hN hbpos
  have hp0 : 0 < predictionP row := predictionP_pos hrow
  let θ := predictionTheta row N (signB row N)
  let p := predictionP row
  let U := ‖W‖
  have hU0 : 0 ≤ U := norm_nonneg _
  have hUpos : 0 < U := lt_of_lt_of_le hθpos hθU
  have hU2le : U ^ 2 ≤ 1 := by nlinarith [hU0, hU1]
  have hρeq := rho_pow_eq row N (signB row N) W
  have hratio_ge : U ^ 2 / 2 ≤ (θ ^ 2 + U ^ 2) / (1 + U ^ 2) := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 1 + U ^ 2)]
    nlinarith [hU2le, hU0, sq_nonneg U, sq_nonneg θ]
  have hpow : ((θ ^ 2 + U ^ 2) / (1 + U ^ 2)) ^ (-p) ≤ (U ^ 2 / 2) ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hratio_ge (by linarith : -p ≤ 0)
  have hhalf := div_two_pow_neg_mul (p := p) hUpos
  rw [show (1 + ‖W‖) * (predictionRho row N (signB row N) W) ^ (-2 * predictionP row)
      = (1 + U) * (predictionRho row N (signB row N) W) ^ (-2 * p) from rfl, hρeq]
  calc (1 + U) * ((θ ^ 2 + U ^ 2) / (1 + U ^ 2)) ^ (-p)
      ≤ (1 + U) * (U ^ 2 / 2) ^ (-p) :=
        mul_le_mul_of_nonneg_left hpow (by linarith [hU0])
    _ ≤ 2 * (U ^ 2 / 2) ^ (-p) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith
    _ = 2 * ((1 / 2 : ℝ) ^ (-p) * U ^ (-2 * p)) := by rw [hhalf]
    _ = 2 * (1 / 2 : ℝ) ^ (-predictionP row) * ‖W‖ ^ (-2 * predictionP row) := by
        simp [U, p]; ring

lemma switch_weight_le_C {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (vi vk : Pos) (hUge : 1 ≤ ‖vi - vk‖) :
    (1 + ‖vi - vk‖) * (predictionRho row N (signB row N) (vi - vk)) ^ (-2 * predictionP row)
      ≤ (1 / 2 : ℝ) ^ (-predictionP row) * (1 + ‖vi‖) * (1 + ‖vk‖) := by
  have hbpos : 0 < signB row N := signB_pos row hN
  have hθpos : 0 < predictionTheta row N (signB row N) := predictionTheta_pos row hN hbpos
  have hθ1 : predictionTheta row N (signB row N) ≤ 1 := predictionTheta_le_one hrow hN
  have hp0 : 0 < predictionP row := predictionP_pos hrow
  let θ := predictionTheta row N (signB row N)
  let p := predictionP row
  let U := ‖vi - vk‖
  let C0 := (1 / 2 : ℝ) ^ (-p)
  have hC0nn : 0 ≤ C0 := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hρeq := rho_pow_eq row N (signB row N) (vi - vk)
  have hθsq1 : θ ^ 2 ≤ 1 := by nlinarith [sq_nonneg θ, hθpos, hθ1]
  have hratio_ge : (1 / 2 : ℝ) ≤ (θ ^ 2 + U ^ 2) / (1 + U ^ 2) := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 1 + U ^ 2)]
    have hU2 : 1 ≤ U ^ 2 := by nlinarith [hUge, norm_nonneg (vi - vk)]
    nlinarith [sq_nonneg θ, hθsq1, hU2]
  have hpow : ((θ ^ 2 + U ^ 2) / (1 + U ^ 2)) ^ (-p) ≤ C0 :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hratio_ge (by linarith : -p ≤ 0)
  have htri : U ≤ ‖vi‖ + ‖vk‖ := norm_sub_le vi vk
  have hle1U : 1 + U ≤ (1 + ‖vi‖) * (1 + ‖vk‖) := by
    nlinarith [norm_nonneg vi, norm_nonneg vk]
  rw [show (1 + ‖vi - vk‖) * (predictionRho row N (signB row N) (vi - vk)) ^ (-2 * predictionP row)
      = (1 + U) * (predictionRho row N (signB row N) (vi - vk)) ^ (-2 * p) from rfl, hρeq]
  calc (1 + U) * ((θ ^ 2 + U ^ 2) / (1 + U ^ 2)) ^ (-p)
      ≤ (1 + U) * C0 := by
        apply mul_le_mul_of_nonneg_left hpow (by linarith [norm_nonneg (vi - vk)])
    _ ≤ ((1 + ‖vi‖) * (1 + ‖vk‖)) * C0 :=
        mul_le_mul_of_nonneg_right hle1U hC0nn
    _ = (1 / 2 : ℝ) ^ (-predictionP row) * (1 + ‖vi‖) * (1 + ‖vk‖) := by
        simp [C0, p]; ring

lemma switch_weight_pointwise_global {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (vi vk : Pos) :
    (1 + ‖vi - vk‖) * (predictionRho row N (signB row N) (vi - vk)) ^ (-2 * predictionP row)
      ≤ 2 * (1 / 2 : ℝ) ^ (-predictionP row) *
          (predictionTheta row N (signB row N)) ^ (-2 * predictionP row)
        + (1 / 2 : ℝ) ^ (-predictionP row) * (1 + ‖vi‖) * (1 + ‖vk‖) := by
  have hbpos : 0 < signB row N := signB_pos row hN
  have hθpos : 0 < predictionTheta row N (signB row N) := predictionTheta_pos row hN hbpos
  have hθ1 : predictionTheta row N (signB row N) ≤ 1 := predictionTheta_le_one hrow hN
  have hp0 : 0 < predictionP row := predictionP_pos hrow
  have hp3 : 2 * predictionP row < 3 := predictionP_two_mul_lt_three hrow
  let θ := predictionTheta row N (signB row N)
  let p := predictionP row
  let U := ‖vi - vk‖
  let C0 := (1 / 2 : ℝ) ^ (-p)
  have hC0pos : 0 < C0 := Real.rpow_pos_of_pos (by norm_num) _
  have hC0nonneg : 0 ≤ C0 := hC0pos.le
  have hρeq := rho_pow_eq row N (signB row N) (vi - vk)
  have hU0 : 0 ≤ U := norm_nonneg _
  have hratio_nonneg : 0 ≤ (θ ^ 2 + U ^ 2) / (1 + U ^ 2) := by positivity
  -- basic upper bound: ratio ≤ 2 always when θ ≤ 1
  have hθsq1 : θ ^ 2 ≤ 1 := by nlinarith [sq_nonneg θ, hθpos, hθ1]
  have hratio_le_two : (θ ^ 2 + U ^ 2) / (1 + U ^ 2) ≤ 2 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 1 + U ^ 2)]
    nlinarith [hU0, sq_nonneg U]
  -- lower bounds in the two cases
  by_cases hU1 : U ≤ 1
  · -- then weight ≤ 2 * C0 * θ^{-2p}
    have hratio_ge : θ ^ 2 / 2 ≤ (θ ^ 2 + U ^ 2) / (1 + U ^ 2) := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < 1 + U ^ 2)]
      have hU2 : U ^ 2 ≤ 1 := by nlinarith [hU0, hU1]
      nlinarith [hθsq1, hU2, hU0, sq_nonneg θ, sq_nonneg U]
    have hpow : ((θ ^ 2 + U ^ 2) / (1 + U ^ 2)) ^ (-p) ≤
        (θ ^ 2 / 2) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hratio_ge (by linarith : -p ≤ 0)
    have hhalf := div_two_pow_neg_mul (p := p) hθpos
    have hweight : (1 + U) * (predictionRho row N (signB row N) (vi - vk)) ^ (-2 * p)
        ≤ 2 * C0 * θ ^ (-2 * p) := by
      rw [hρeq]
      have h1U : 1 + U ≤ 2 := by linarith
      calc (1 + U) * ((θ ^ 2 + U ^ 2) / (1 + U ^ 2)) ^ (-p)
          ≤ (1 + U) * (θ ^ 2 / 2) ^ (-p) := by
            apply mul_le_mul_of_nonneg_left hpow (by linarith [hU0])
        _ ≤ 2 * (θ ^ 2 / 2) ^ (-p) := by
            apply mul_le_mul_of_nonneg_right h1U (by positivity)
        _ = 2 * (C0 * θ ^ (-2 * p)) := by rw [hhalf]
        _ = 2 * C0 * θ ^ (-2 * p) := by ring
    have hsecond_nonneg : 0 ≤ C0 * (1 + ‖vi‖) * (1 + ‖vk‖) := by positivity
    calc (1 + ‖vi - vk‖) * (predictionRho row N (signB row N) (vi - vk)) ^ (-2 * predictionP row)
        = (1 + U) * (predictionRho row N (signB row N) (vi - vk)) ^ (-2 * p) := rfl
      _ ≤ 2 * C0 * θ ^ (-2 * p) := hweight
      _ ≤ 2 * C0 * θ ^ (-2 * p) + C0 * (1 + ‖vi‖) * (1 + ‖vk‖) := by linarith
  · -- U ≥ 1
    have hUge : 1 ≤ U := le_of_not_ge hU1
    have hθU : θ ≤ U := le_trans hθ1 hUge
    have hratio_ge : (1 / 2 : ℝ) ≤ (θ ^ 2 + U ^ 2) / (1 + U ^ 2) := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < 1 + U ^ 2)]
      have hU2 : 1 ≤ U ^ 2 := by nlinarith [hUge, hU0]
      nlinarith [sq_nonneg θ, hU2, hθsq1]
    have hpow : ((θ ^ 2 + U ^ 2) / (1 + U ^ 2)) ^ (-p) ≤ (1 / 2 : ℝ) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hratio_ge (by linarith : -p ≤ 0)
    have hweight : (1 + U) * (predictionRho row N (signB row N) (vi - vk)) ^ (-2 * p)
        ≤ C0 * (1 + ‖vi‖) * (1 + ‖vk‖) := by
      rw [hρeq]
      have hle1U : 1 + U ≤ (1 + ‖vi‖) * (1 + ‖vk‖) := by
        have htri : U ≤ ‖vi‖ + ‖vk‖ := norm_sub_le vi vk
        nlinarith [norm_nonneg vi, norm_nonneg vk]
      calc (1 + U) * ((θ ^ 2 + U ^ 2) / (1 + U ^ 2)) ^ (-p)
          ≤ (1 + U) * C0 := by
            apply mul_le_mul_of_nonneg_left hpow (by linarith [hU0])
        _ ≤ ((1 + ‖vi‖) * (1 + ‖vk‖)) * C0 := by
            apply mul_le_mul_of_nonneg_right hle1U hC0nonneg
        _ = C0 * (1 + ‖vi‖) * (1 + ‖vk‖) := by ring
    have hfirst_nonneg : 0 ≤ 2 * C0 * θ ^ (-2 * p) := by positivity
    calc (1 + ‖vi - vk‖) * (predictionRho row N (signB row N) (vi - vk)) ^ (-2 * predictionP row)
        = (1 + U) * (predictionRho row N (signB row N) (vi - vk)) ^ (-2 * p) := rfl
      _ ≤ C0 * (1 + ‖vi‖) * (1 + ‖vk‖) := hweight
      _ ≤ 2 * C0 * θ ^ (-2 * p) + C0 * (1 + ‖vi‖) * (1 + ‖vk‖) := by linarith

lemma aestronglyMeasurable_norm_rpow_neg (c : ℝ) :
    AEStronglyMeasurable (fun x : Pos => ‖x‖ ^ c) (volume : Measure Pos) := by
  have hs : MeasurableSet ({0}ᶜ : Set Pos) := (isClosed_singleton).measurableSet.compl
  have hcont : ContinuousOn (fun x : Pos => ‖x‖ ^ c) ({0}ᶜ : Set Pos) := by
    intro x hx
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    exact (continuous_norm.continuousAt.rpow_const (Or.inl hpos.ne')).continuousWithinAt
  have hae : AEStronglyMeasurable (fun x : Pos => ‖x‖ ^ c)
      ((volume : Measure Pos).restrict ({0}ᶜ : Set Pos)) :=
    hcont.aestronglyMeasurable hs
  have hvol0 : (volume : Measure Pos) ({0} : Set Pos) = 0 := by simp
  have hsae : ∀ᵐ x ∂(volume : Measure Pos), x ∈ ({0}ᶜ : Set Pos) := by
    rw [ae_iff]
    simp [hvol0]
  have hres : (volume : Measure Pos).restrict ({0}ᶜ : Set Pos) = (volume : Measure Pos) :=
    Measure.restrict_eq_self_of_ae_mem hsae
  rwa [hres] at hae

lemma integrableOn_closedBall_norm_rpow {p : ℝ} (hp : 2 * p < 3) :
    IntegrableOn (fun x : Pos => ‖x‖ ^ (-2 * p)) (Metric.closedBall (0 : Pos) 1) volume := by
  have hdecay : ∀ᵐ x ∂(volume : Measure Pos).restrict (Metric.ball (0 : Pos) 2),
      ‖‖x‖ ^ (-2 * p)‖ ≤ 1 * ‖x‖ ^ (-(2 * p)) := by
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), one_mul]
    rw [show -2 * p = -(2 * p) by ring]
  have hball := integrableOn_ball_of_norm_le_rpow (μ := (volume : Measure Pos))
    (E := Pos) (F := ℝ) (f := fun x : Pos => ‖x‖ ^ (-2 * p)) (C := 1) (α := 2 * p) (r := 2)
    (by simp [Pos, finrank_euclideanSpace]) (by simpa using hp) hdecay
    (aestronglyMeasurable_norm_rpow_neg (-2 * p))
  exact hball.mono_set (Metric.closedBall_subset_ball (by norm_num))



end RieszChaos
