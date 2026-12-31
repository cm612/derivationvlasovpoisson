module
public import RieszChaos.ProofsB.S3.MixGoodFieldLip

public import RieszChaos.ProofsB.S2.S2Layer
public import RieszChaos.ProofsB.S2.S2ODE
public import RieszChaos.ProofsB.S2.S2Scale
public import RieszChaos.ProofsB.S2.S2Defs
public import RieszChaos.ProofsB.S2.S2CapsTools
public import RieszChaos.ProofsB.S2.S2Uniform
public import RieszChaos.ProofsB.S2.S2CapFArith
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

/-- Eventual smallness of the time scale `h` for the ODE constants. -/
lemma s2_capf_eventually_small_h {row : ScalesRow} (hrow : IsSignScaleRow row) {L : ℝ}
    (hL : 0 ≤ L) :
    ∀ᶠ N : ℕ in atTop,
      L * signH row N ≤ 1 / 8 ∧ L * signH row N ^ 2 ≤ 1 / 8 := by
  have ht := s2_signH_tendsto_zero hrow
  have h1 : Tendsto (fun N : ℕ => L * signH row N) atTop (𝓝 0) := by
    simpa using ht.const_mul L
  have h2 : Tendsto (fun N : ℕ => L * signH row N ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun N : ℕ => signH row N ^ 2) atTop (𝓝 0) := by
      have := ht.pow 2
      simpa using this
    simpa using hsq.const_mul L
  have hev1 : ∀ᶠ N : ℕ in atTop, dist (L * signH row N) 0 < 1 / 8 :=
    h1.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8))
  have hev2 : ∀ᶠ N : ℕ in atTop, dist (L * signH row N ^ 2) 0 < 1 / 8 :=
    h2.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8))
  filter_upwards [hev1, hev2, eventually_ge_atTop 1] with N hN1 hN2 hNge
  have hsN : 0 ≤ signH row N := (s2_signH_pos row hNge).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hL hsN)] at hN1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hL (sq_nonneg _))] at hN2
  exact ⟨le_of_lt hN1, le_of_lt hN2⟩

/-- If `‖W‖ < θ_l`, then `B_l(W) ≥ h θ_l / 4`. -/
lemma s2_radius_ge_h_theta_div4 {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ}
    (hN1 : 1 ≤ N) {lval : ℝ} (hlpos : 0 < lval) (hlh : lval < signH row N) (W : Pos)
    (hWlt : ‖W‖ < predictionTheta row N lval) :
    signH row N * predictionTheta row N lval / 4 ≤ predictionRadius row N lval W := by
  have hθ0 : 0 < predictionTheta row N lval := s2_predictionTheta_pos row hN1 hlpos
  have hθ1 : predictionTheta row N lval ≤ 1 :=
    (s2_predictionTheta_lt_one hrow hN1 hlpos hlh).le
  have hρle : predictionRho row N lval W ≤ 2 * predictionTheta row N lval := by
    have hsq : predictionRho row N lval W ^ 2 ≤ (2 * predictionTheta row N lval) ^ 2 := by
      rw [s2_predictionRho_sq]
      have hsqW : ‖W‖ ^ 2 ≤ predictionTheta row N lval ^ 2 := by
        simpa using pow_le_pow_left₀ (norm_nonneg W) hWlt.le 2
      have hden : (1 : ℝ) ≤ 1 + ‖W‖ ^ 2 := by nlinarith [sq_nonneg ‖W‖]
      calc (predictionTheta row N lval ^ 2 + ‖W‖ ^ 2) / (1 + ‖W‖ ^ 2)
          ≤ predictionTheta row N lval ^ 2 + ‖W‖ ^ 2 := by
            rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + ‖W‖ ^ 2)]
            nlinarith [sq_nonneg ‖W‖, sq_nonneg (predictionTheta row N lval)]
        _ ≤ 4 * predictionTheta row N lval ^ 2 := by nlinarith
        _ = (2 * predictionTheta row N lval) ^ 2 := by ring
    exact (sq_le_sq₀ (le_of_lt (predictionRho_pos row N lval W hθ0))
      (by positivity)).mp hsq
  have hρpos : 0 < predictionRho row N lval W := predictionRho_pos row N lval W hθ0
  have hp0 : 0 < predictionP row := s2_predictionP_pos hrow
  have hBge1 : lval * (2 * predictionTheta row N lval) ^ (-predictionP row) ≤
      predictionRadius row N lval W := by
    change lval * (2 * predictionTheta row N lval) ^ (-predictionP row) ≤
      lval * predictionRho row N lval W ^ (-predictionP row)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hρpos hρle (by linarith : -predictionP row ≤ 0)) hlpos.le
  have hl_theta : lval * predictionTheta row N lval ^ (-predictionP row) =
      signH row N * predictionTheta row N lval := by
    calc lval * predictionTheta row N lval ^ (-predictionP row)
        = (signH row N * predictionTheta row N lval ^ (1 + predictionP row)) *
            predictionTheta row N lval ^ (-predictionP row) := by
            rw [← s2_lval_eq_h_theta_one_add_p hrow hN1 hlpos hlh]
      _ = signH row N * (predictionTheta row N lval ^ (1 + predictionP row) *
            predictionTheta row N lval ^ (-predictionP row)) := by ring
      _ = signH row N * predictionTheta row N lval := by
            rw [← Real.rpow_add hθ0]
            have hzero : (1 + predictionP row) + -predictionP row = 1 := by ring
            rw [hzero, Real.rpow_one]
  have h2pow : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-predictionP row) := by
    have hp2 : predictionP row ≤ 2 := s2_predictionP_le_two hrow
    have hexp : (-2 : ℝ) ≤ -predictionP row := by linarith
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    have hval : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num [Real.rpow_natCast]
    rwa [hval] at h
  have hpow2 : (2 * predictionTheta row N lval) ^ (-predictionP row) =
      (2 : ℝ) ^ (-predictionP row) * predictionTheta row N lval ^ (-predictionP row) := by
    rw [Real.mul_rpow (by norm_num) hθ0.le]
  have hmul : signH row N * predictionTheta row N lval / 4 =
      (1 / 4 : ℝ) * (lval * predictionTheta row N lval ^ (-predictionP row)) := by
    rw [hl_theta]; ring
  rw [hmul]
  calc (1 / 4 : ℝ) * (lval * predictionTheta row N lval ^ (-predictionP row))
      ≤ (2 : ℝ) ^ (-predictionP row) * (lval * predictionTheta row N lval ^ (-predictionP row)) := by
          exact mul_le_mul_of_nonneg_right h2pow
            (mul_nonneg hlpos.le (Real.rpow_nonneg hθ0.le _))
    _ = lval * ((2 : ℝ) ^ (-predictionP row) * predictionTheta row N lval ^ (-predictionP row)) := by
          ring
    _ ≤ predictionRadius row N lval W := by
          rw [← hpow2]
          exact hBge1

set_option maxHeartbeats 700000 in
/-- Deterministic `eq:caps`, force bound:
`∫_0^h |Q_l| du ≲ l^{-1+d}`, uniformly in the initial marks and in the
starting time `s`. -/
theorem mix_caps_force
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hflat : FlatProfile α T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {row : ScalesRow} (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd2 : (row.d : ℝ) ≤ 2 - α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ lval : ℝ, IsS2Radius row N lval →
      ∀ s ∈ profileTimeInterval T,
      ∀ (hs : s + signH row N ∈ profileTimeInterval T),
      ∀ zi zk : Phase,
        ∫ u in (0 : ℝ)..(signH row N),
            ‖predictionQ α χ row N lval
              (position (Φ (s + u) s zi) - position (Φ (s + u) s zk))
              (velocity (Φ (s + u) s zi) - velocity (Φ (s + u) s zk))‖
          ∂(volume : Measure ℝ)
          ≤ C * lval ^ (-1 + (row.d : ℝ)) := by
  obtain ⟨L, hL0, hL⟩ := mix_s2_field_lipschitz hα hflat hframe
  obtain ⟨hd0, hd5⟩ := s2_row_d_nonneg_and_lt_half hrow
  have hd1 : (row.d : ℝ) < 1 := by linarith
  obtain ⟨Cq, hCq0, hCq⟩ := s2_predictionQ_bracket_uniform hα hχ row hd1
  have hαpos : 0 < α := hα.pos
  have hαm1 : 0 < α - 1 := by linarith [hα.one_lt]
  let Carith1 : ℝ := (16 : ℝ) ^ α * 16 / (α - 1)
  let Carith2 : ℝ := (4 : ℝ) ^ α
  have hCarith1_nonneg : 0 ≤ Carith1 := by positivity
  have hCarith2_nonneg : 0 ≤ Carith2 := by positivity
  let C : ℝ := max (Cq * 9 * Carith1) (Cq * Carith2)
  have hC0 : 0 ≤ C := le_trans (mul_nonneg (mul_nonneg hCq0 (by norm_num)) hCarith1_nonneg)
    (le_max_left _ _)
  refine ⟨C, hC0, ?_⟩
  filter_upwards [s2_capf_eventually_small_h hrow hL0, eventually_ge_atTop 2] with N hsmall hN
  obtain ⟨hLh, hLh2⟩ := hsmall
  intro lval hlval s hs hs' zi zk
  have hN1 : 1 ≤ N := by omega
  have hhpos : 0 < signH row N := s2_signH_pos row hN1
  have hh : 0 ≤ signH row N := hhpos.le
  have hh1 : signH row N ≤ 1 := s2_signH_le_one hrow hN1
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
  let Y : ℝ → Pos := fun u => s2RelPos Φ s zi zk u
  let W : ℝ → Pos := fun u => s2RelVel Φ s zi zk u
  let Afun : ℝ → Pos := fun u =>
    rieszField α f (s + u) (position (Φ (s + u) s zi)) -
      rieszField α f (s + u) (position (Φ (s + u) s zk))
  have hder := s2_rel_hasDerivWithin (f := f) hframe hh hs hs' zi zk
  have hX : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      HasDerivWithinAt Y (W u) (Set.Icc 0 (signH row N)) u := hder.1
  have hV : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      HasDerivWithinAt W (Afun u) (Set.Icc 0 (signH row N)) u := hder.2
  have hA : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N), ‖Afun u‖ ≤ L * ‖Y u‖ := by
    intro u hu
    have hsu : s + u ∈ profileTimeInterval T := by
      constructor
      · linarith [hs.1, hu.1]
      · linarith [hs'.2, hu.2]
    have hx := hL (s + u) hsu (position (Φ (s + u) s zi))
      (position (Φ (s + u) s zk))
    simpa [Afun, Y, s2RelPos] using hx
  have hYcont : ContinuousOn Y (Set.Icc (0 : ℝ) (signH row N)) :=
    fun u hu => (hX u hu).continuousWithinAt
  have hWcont : ContinuousOn W (Set.Icc (0 : ℝ) (signH row N)) :=
    fun u hu => (hV u hu).continuousWithinAt
  have hIcc_fin : (volume : Measure ℝ) (Set.Icc (0 : ℝ) (signH row N)) < ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  let Qpair : Pos × Pos → Pos := fun p => predictionQ α χ row N lval p.1 p.2
  have hQpair_cont : Continuous Qpair := continuous_predictionQ hχ row N lval
  have hQcont : ContinuousOn
      (fun u : ℝ => predictionQ α χ row N lval (Y u) (W u))
      (Set.Icc (0 : ℝ) (signH row N)) := by
    have hpair : ContinuousOn (fun u : ℝ => (Y u, W u)) (Set.Icc (0 : ℝ) (signH row N)) :=
      hYcont.prodMk hWcont
    have h1 : ContinuousOn (fun u : ℝ => Qpair (Y u, W u))
        (Set.Icc (0 : ℝ) (signH row N)) :=
      hQpair_cont.comp_continuousOn hpair
    convert h1 using 1
  have hQmeas : AEStronglyMeasurable
      (fun u : ℝ => ‖predictionQ α χ row N lval (Y u) (W u)‖)
      ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) (signH row N))) :=
    (hQcont.norm).aestronglyMeasurable measurableSet_Icc
  have hQbracket : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖predictionQ α χ row N lval (Y u) (W u)‖ ≤
        Cq * (predictionRadius row N lval (W u) + ‖Y u‖) ^ (-α) :=
    fun u _ => hCq hN1 hlpos hlh.le (Y u) (W u)
  have hQint : IntegrableOn
      (fun u : ℝ => ‖predictionQ α χ row N lval (Y u) (W u)‖)
      (Set.Icc (0 : ℝ) (signH row N)) (volume : Measure ℝ) := by
    refine MeasureTheory.IntegrableOn.of_bound hIcc_fin hQmeas
      (Cq * lval ^ (-α)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have h1 := hQbracket u hu
    have hBge : lval ≤ predictionRadius row N lval (W u) :=
      s2_predictionRadius_ge_lval hrow hlpos (W u) hθ0 hθ1
    have hbase_pos : 0 < predictionRadius row N lval (W u) + ‖Y u‖ := by
      have : 0 ≤ ‖Y u‖ := norm_nonneg _
      linarith [s2_predictionRadius_pos row hN1 hlpos (W u)]
    have hbase_l : lval ≤ predictionRadius row N lval (W u) + ‖Y u‖ := by
      have : 0 ≤ ‖Y u‖ := norm_nonneg _
      linarith
    have hpow : (predictionRadius row N lval (W u) + ‖Y u‖) ^ (-α) ≤ lval ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hlpos hbase_l (by linarith : -α ≤ 0)
    have hnonneg : 0 ≤ (predictionRadius row N lval (W u) + ‖Y u‖) ^ (-α) :=
      Real.rpow_nonneg hbase_pos.le _
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    calc ‖predictionQ α χ row N lval (Y u) (W u)‖
        ≤ Cq * (predictionRadius row N lval (W u) + ‖Y u‖) ^ (-α) := h1
      _ ≤ Cq * lval ^ (-α) := mul_le_mul_of_nonneg_left hpow hCq0
  rw [intervalIntegral.integral_of_le hh]
  rw [← integral_Icc_eq_integral_Ioc]
  change (∫ u in Set.Icc (0 : ℝ) (signH row N),
      ‖predictionQ α χ row N lval (Y u) (W u)‖ ∂(volume : Measure ℝ)) ≤ _
  by_cases hcase : ∃ u0 ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖Y u0‖ ≤ ‖W u0‖ ∧ predictionTheta row N lval ≤ ‖W u0‖
  · obtain ⟨u0, hu0, halign, hUθ⟩ := hcase
    have hspeed_bounds := s2_case1_speed_bounds
      (X := Y) (V := W) (A := Afun) (h := signH row N) (L := L)
      hhpos hh1 hL0 hLh hLh2 hX hV hA hu0 halign
    have hspeed := hspeed_bounds.1
    have hWle := hspeed_bounds.2.1
    have hYle := hspeed_bounds.2.2
    set U : ℝ := ‖W u0‖ with hUdef
    have hUpos : 0 < U := lt_of_lt_of_le hθ0 hUθ
    set B0 : ℝ := predictionRadius row N lval (W u0) with hB0def
    have hB0pos : 0 < B0 := s2_predictionRadius_pos row hN1 hlpos (W u0)
    set Bmin : ℝ := B0 / 16 with hBmindef
    have hBminpos : 0 < Bmin := by positivity
    have hBmin_le : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        Bmin ≤ predictionRadius row N lval (W u) := by
      intro u hu
      have hge : U / 2 ≤ ‖W u‖ := by linarith [hspeed u hu]
      have hcomp := s2_radius_comparable hrow hN1 hlpos hlh
        (Uvec := W u0) (rvec := W u) (U := U) (r := ‖W u‖)
        rfl rfl hUθ hge (hWle u hu)
      simpa [Bmin, B0] using hcomp
    have hpoint : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        ‖predictionQ α χ row N lval (Y u) (W u)‖ ≤
          Cq * (Bmin + ‖Y u‖) ^ (-α) := by
      intro u hu
      have h1 := hQbracket u hu
      have hBge_u := hBmin_le u hu
      have hbase_pos : 0 < Bmin + ‖Y u‖ := by
        have : 0 ≤ ‖Y u‖ := norm_nonneg _
        linarith
      have hbase_le : Bmin + ‖Y u‖ ≤ predictionRadius row N lval (W u) + ‖Y u‖ := by
        linarith
      have hpow : (predictionRadius row N lval (W u) + ‖Y u‖) ^ (-α) ≤
          (Bmin + ‖Y u‖) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le (by linarith : -α ≤ 0)
      exact h1.trans (mul_le_mul_of_nonneg_left hpow hCq0)
    have hmajor_cont : ContinuousOn (fun u : ℝ => (Bmin + ‖Y u‖) ^ (-α))
        (Set.Icc (0 : ℝ) (signH row N)) := by
      refine ContinuousOn.rpow_const ?_ ?_
      · exact continuousOn_const.add hYcont.norm
      · intro u hu
        left
        have : 0 ≤ ‖Y u‖ := norm_nonneg _
        linarith
    have hmajor_int : IntegrableOn (fun u : ℝ => (Bmin + ‖Y u‖) ^ (-α))
        (Set.Icc (0 : ℝ) (signH row N)) (volume : Measure ℝ) := by
      refine MeasureTheory.IntegrableOn.of_bound hIcc_fin
        (hmajor_cont.aestronglyMeasurable measurableSet_Icc) (Bmin ^ (-α)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      have hbase : Bmin ≤ Bmin + ‖Y u‖ := by
        have : 0 ≤ ‖Y u‖ := norm_nonneg _
        linarith
      have hpow : (Bmin + ‖Y u‖) ^ (-α) ≤ Bmin ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hBminpos hbase (by linarith : -α ≤ 0)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by
        have : 0 ≤ ‖Y u‖ := norm_nonneg _
        linarith) _)]
      exact hpow
    have hmono : (∫ u in Set.Icc (0 : ℝ) (signH row N),
          ‖predictionQ α χ row N lval (Y u) (W u)‖ ∂(volume : Measure ℝ))
        ≤ ∫ u in Set.Icc (0 : ℝ) (signH row N), Cq * (Bmin + ‖Y u‖) ^ (-α)
            ∂(volume : Measure ℝ) :=
      setIntegral_mono_on hQint (hmajor_int.const_mul Cq) measurableSet_Icc hpoint
    have hlayer := s2_integral_power_add_le (E := Pos) (X := Y) (V := W) (A := Afun)
      (h := signH row N) (L := L) (U := U) (B := Bmin) (e := -α)
      hhpos hh1 hL0 hLh hLh2 hUpos hBminpos (by linarith : -α < -1) hX hV hA hspeed
    have harith := s2_case1_Q_arith hα hrow hd2 hN hlval (Uvec := W u0) (U := U) rfl hUθ
    have hlpow_nonneg : 0 ≤ lval ^ (-1 + (row.d : ℝ)) := Real.rpow_nonneg hlpos.le _
    have hInt1 : (∫ u in Set.Icc (0 : ℝ) (signH row N),
          ‖predictionQ α χ row N lval (Y u) (W u)‖ ∂(volume : Measure ℝ))
        ≤ Cq * (9 * ((B0 / 16) ^ (1 - α) / (α - 1) / min 1 (U / 2))) := by
      calc (∫ u in Set.Icc (0 : ℝ) (signH row N),
            ‖predictionQ α χ row N lval (Y u) (W u)‖ ∂(volume : Measure ℝ))
          ≤ ∫ u in Set.Icc (0 : ℝ) (signH row N), Cq * (Bmin + ‖Y u‖) ^ (-α)
              ∂(volume : Measure ℝ) := hmono
        _ = Cq * ∫ u in Set.Icc (0 : ℝ) (signH row N), (Bmin + ‖Y u‖) ^ (-α)
              ∂(volume : Measure ℝ) := integral_const_mul _ _
        _ ≤ Cq * (9 * Bmin ^ (-α + 1) / (-(-α) - 1) / min 1 (U / 2)) :=
            mul_le_mul_of_nonneg_left hlayer hCq0
        _ = Cq * (9 * ((B0 / 16) ^ (1 - α) / (α - 1) / min 1 (U / 2))) := by
            congr 2
            dsimp [Bmin]
            ring_nf
    have hInt2 : Cq * (9 * ((B0 / 16) ^ (1 - α) / (α - 1) / min 1 (U / 2)))
        ≤ C * lval ^ (-1 + (row.d : ℝ)) := by
      have h9 : 0 ≤ Cq * 9 := by positivity
      have h1 : Cq * 9 * ((B0 / 16) ^ (1 - α) / (α - 1) / min 1 (U / 2))
          ≤ Cq * 9 * (Carith1 * lval ^ (-1 + (row.d : ℝ))) :=
        mul_le_mul_of_nonneg_left harith h9
      have h2 : Cq * 9 * (Carith1 * lval ^ (-1 + (row.d : ℝ))) ≤
          C * lval ^ (-1 + (row.d : ℝ)) := by
        have hcoef : Cq * 9 * Carith1 ≤ C := le_max_left _ _
        calc Cq * 9 * (Carith1 * lval ^ (-1 + (row.d : ℝ)))
            = (Cq * 9 * Carith1) * lval ^ (-1 + (row.d : ℝ)) := by ring
          _ ≤ C * lval ^ (-1 + (row.d : ℝ)) :=
              mul_le_mul_of_nonneg_right hcoef hlpow_nonneg
      calc Cq * (9 * ((B0 / 16) ^ (1 - α) / (α - 1) / min 1 (U / 2)))
          = Cq * 9 * ((B0 / 16) ^ (1 - α) / (α - 1) / min 1 (U / 2)) := by ring
        _ ≤ Cq * 9 * (Carith1 * lval ^ (-1 + (row.d : ℝ))) := h1
        _ ≤ C * lval ^ (-1 + (row.d : ℝ)) := h2
    exact hInt1.trans hInt2
  · have hnot : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        ¬ (‖Y u‖ ≤ ‖W u‖ ∧ predictionTheta row N lval ≤ ‖W u‖) := by
      intro u hu hcon
      exact hcase ⟨u, hu, hcon⟩
    set Bstar : ℝ := signH row N * predictionTheta row N lval / 4 with hBstardef
    have hBstar_pos : 0 < Bstar := by positivity
    have hpoint : ∀ u ∈ Set.Icc (0 : ℝ) (signH row N),
        ‖predictionQ α χ row N lval (Y u) (W u)‖ ≤ Cq * Bstar ^ (-α) := by
      intro u hu
      by_cases hYstar : ‖Y u‖ ≤ Bstar
      · have hYθ : ‖Y u‖ ≤ predictionTheta row N lval := by
          have hBleθ : Bstar ≤ predictionTheta row N lval := by
            dsimp [Bstar]
            nlinarith [hh1, hθ0, hθ1]
          linarith
        have hWlt : ‖W u‖ < predictionTheta row N lval := by
          by_contra hWge
          push Not at hWge
          exact hnot u hu ⟨hYθ.trans hWge, hWge⟩
        have hBge : Bstar ≤ predictionRadius row N lval (W u) :=
          s2_radius_ge_h_theta_div4 hrow hN1 hlpos hlh (W u) hWlt
        have hYleB : ‖Y u‖ ≤ predictionRadius row N lval (W u) := hYstar.trans hBge
        rw [predictionQ_eq_zero_of_norm_le hχ row hN1 hlpos (Y u) (W u) hYleB, norm_zero]
        exact mul_nonneg hCq0 (Real.rpow_nonneg hBstar_pos.le _)
      · have hYgt : Bstar < ‖Y u‖ := lt_of_not_ge hYstar
        have hYpos : 0 < ‖Y u‖ := lt_trans hBstar_pos hYgt
        have h1 := hQbracket u hu
        have hbase : 0 < predictionRadius row N lval (W u) + ‖Y u‖ := by
          have : 0 ≤ predictionRadius row N lval (W u) :=
            (s2_predictionRadius_pos row hN1 hlpos (W u)).le
          linarith
        have hpow1 : (predictionRadius row N lval (W u) + ‖Y u‖) ^ (-α) ≤ ‖Y u‖ ^ (-α) := by
          have hle : ‖Y u‖ ≤ predictionRadius row N lval (W u) + ‖Y u‖ := by
            have : 0 ≤ predictionRadius row N lval (W u) :=
              (s2_predictionRadius_pos row hN1 hlpos (W u)).le
            linarith
          exact Real.rpow_le_rpow_of_nonpos hYpos hle (by linarith : -α ≤ 0)
        have hpow2 : ‖Y u‖ ^ (-α) ≤ Bstar ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos hBstar_pos hYgt.le (by linarith : -α ≤ 0)
        calc ‖predictionQ α χ row N lval (Y u) (W u)‖
            ≤ Cq * (predictionRadius row N lval (W u) + ‖Y u‖) ^ (-α) := h1
          _ ≤ Cq * ‖Y u‖ ^ (-α) := mul_le_mul_of_nonneg_left hpow1 hCq0
          _ ≤ Cq * Bstar ^ (-α) := mul_le_mul_of_nonneg_left hpow2 hCq0
    have hconst_int : IntegrableOn (fun _ : ℝ => Cq * Bstar ^ (-α))
        (Set.Icc (0 : ℝ) (signH row N)) (volume : Measure ℝ) := integrableOn_const
    have hmono : (∫ u in Set.Icc (0 : ℝ) (signH row N),
          ‖predictionQ α χ row N lval (Y u) (W u)‖ ∂(volume : Measure ℝ))
        ≤ ∫ _u in Set.Icc (0 : ℝ) (signH row N), Cq * Bstar ^ (-α)
            ∂(volume : Measure ℝ) :=
      setIntegral_mono_on hQint hconst_int measurableSet_Icc hpoint
    have hvolIcc : (volume : Measure ℝ).real (Set.Icc (0 : ℝ) (signH row N)) =
        signH row N := by
      rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      ring
    have harith := s2_case2_Q_arith4 hα hrow hd2 hN hlval
    have hlpow_nonneg : 0 ≤ lval ^ (-1 + (row.d : ℝ)) := Real.rpow_nonneg hlpos.le _
    have hInt : (∫ u in Set.Icc (0 : ℝ) (signH row N),
          ‖predictionQ α χ row N lval (Y u) (W u)‖ ∂(volume : Measure ℝ))
        ≤ C * lval ^ (-1 + (row.d : ℝ)) := by
      calc (∫ u in Set.Icc (0 : ℝ) (signH row N),
            ‖predictionQ α χ row N lval (Y u) (W u)‖ ∂(volume : Measure ℝ))
          ≤ ∫ _u in Set.Icc (0 : ℝ) (signH row N), Cq * Bstar ^ (-α)
              ∂(volume : Measure ℝ) := hmono
        _ = Cq * Bstar ^ (-α) * signH row N := by
            rw [setIntegral_const, smul_eq_mul, hvolIcc]
            ring
        _ = Cq * (signH row N * Bstar ^ (-α)) := by ring
        _ ≤ Cq * (Carith2 * lval ^ (-1 + (row.d : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ hCq0
            simpa [Carith2, Bstar] using harith
        _ ≤ C * lval ^ (-1 + (row.d : ℝ)) := by
            have hcoef : Cq * Carith2 ≤ C := le_max_right _ _
            calc Cq * (Carith2 * lval ^ (-1 + (row.d : ℝ)))
                = (Cq * Carith2) * lval ^ (-1 + (row.d : ℝ)) := by ring
              _ ≤ C * lval ^ (-1 + (row.d : ℝ)) :=
                  mul_le_mul_of_nonneg_right hcoef hlpow_nonneg
    exact hInt

end RieszChaos.ProofsB
