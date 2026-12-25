module

public import RieszChaos.ProofsB.S2.S2Layer
public import RieszChaos.ProofsB.S2.S2ODE
public import RieszChaos.ProofsB.S2.S2Scale
public import RieszChaos.ProofsB.S2.S2Defs
public import RieszChaos.ProofsB.S2.S2CapsTools
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos

/-- `h = N^{-x}` is eventually small enough for the ODE constants. -/
lemma s2_eventually_small_h {row : ScalesRow} (hrow : IsSignScaleRow row) {L : ℝ}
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


/-- Arithmetic closure of the first case of `eq:caps` for the `M` bound. -/
lemma s2_case1_M_arith
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 2 ≤ N)
    {lval : ℝ} (hlval : IsS2Radius row N lval)
    {Uvec : Pos} {U : ℝ} (hUnorm : ‖Uvec‖ = U)
    (hUθ : predictionTheta row N lval ≤ U) :
    signH row N +
      9 * (predictionRadius row N lval Uvec / 16) ^ (-2 + (row.d : ℝ)) /
        (2 - (row.d : ℝ)) / min 1 (U / 2)
      ≤ 100000 * lval ^ (-2 + (row.d : ℝ)) := by
  have hN1 : 1 ≤ N := by omega
  have hdrow := s2_row_d_nonneg_and_lt_half hrow
  have hd0 : 0 ≤ (row.d : ℝ) := hdrow.1
  have hd5 : (row.d : ℝ) < 1 / 2 := hdrow.2
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact s2_signB_pos row hN
    · exact s2_signBPrime_pos row hN
  have hlh : lval < signH row N := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact (s2_radius_lt_h hrow hN).1
    · exact (s2_radius_lt_h hrow hN).2
  have hhpos : 0 < signH row N := s2_signH_pos row hN1
  have hhle1 : signH row N ≤ 1 := s2_signH_le_one hrow hN1
  have hθ0 : 0 < predictionTheta row N lval := s2_predictionTheta_pos row hN1 hlpos
  have hθ1 : predictionTheta row N lval ≤ 1 :=
    (s2_predictionTheta_lt_one hrow hN1 hlpos hlh).le
  have hU0 : 0 < U := lt_of_lt_of_le hθ0 hUθ
  have hp0 : 0 < predictionP row := s2_predictionP_pos hrow
  have hp2 : predictionP row ≤ 2 := s2_predictionP_le_two hrow
  set d : ℝ := (row.d : ℝ) with hddef
  set e : ℝ := -2 + d with hedef
  have heneg : e < 0 := by rw [hedef]; linarith
  have hege : -2 ≤ e := by rw [hedef]; linarith
  have hdenpos : 0 < 2 - d := by linarith
  have hl_le_h : lval ≤ signH row N := le_of_lt hlh
  have hl_le_one : lval ≤ 1 := le_trans hl_le_h hhle1
  have hle_target : signH row N ≤ lval ^ e := by
    have h1 : (1 : ℝ) ≤ signH row N ^ e := by
      have hpowle : signH row N ^ (2 - d) ≤ 1 :=
        Real.rpow_le_one hhpos.le hhle1 (by linarith)
      have hpowpos : 0 < signH row N ^ (2 - d) := Real.rpow_pos_of_pos hhpos _
      have hrew : signH row N ^ e = (signH row N ^ (2 - d))⁻¹ := by
        rw [show e = -(2 - d) by rw [hedef]; ring, Real.rpow_neg hhpos.le]
      rw [hrew]
      exact (one_le_inv₀ hpowpos).mpr hpowle
    have h2 : signH row N ^ e ≤ lval ^ e :=
      Real.rpow_le_rpow_of_nonpos hlpos hl_le_h heneg.le
    calc signH row N ≤ 1 := hhle1
      _ ≤ signH row N ^ e := h1
      _ ≤ lval ^ e := h2
  have hB0pos : 0 < predictionRadius row N lval Uvec := s2_predictionRadius_pos row hN1 hlpos Uvec
  have hρUpos : 0 < predictionRho row N lval Uvec :=
    predictionRho_pos row N lval Uvec hθ0
  have hB0eq : predictionRadius row N lval Uvec =
      lval * predictionRho row N lval Uvec ^ (-predictionP row) := rfl
  -- the bound on `(B0/16)^e / v0`
  have hB16_bound : (predictionRadius row N lval Uvec / 16) ^ e /
      min 1 (U / 2) ≤ 16384 * lval ^ e := by
    have hpow16 : (predictionRadius row N lval Uvec / 16) ^ e ≤
        256 * predictionRadius row N lval Uvec ^ e := by
      have hsplit : predictionRadius row N lval Uvec / 16 =
          (1 / 16 : ℝ) * predictionRadius row N lval Uvec := by ring
      rw [hsplit, Real.mul_rpow (by norm_num) hB0pos.le]
      have h16 : (1 / 16 : ℝ) ^ e ≤ 256 := by
        have hbase : (0 : ℝ) < 1 / 16 := by norm_num
        have hbase1 : (1 / 16 : ℝ) ≤ 1 := by norm_num
        have h := Real.rpow_le_rpow_of_exponent_ge hbase hbase1 hege
        have hval : (1 / 16 : ℝ) ^ (-2 : ℝ) = 256 := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 16)]
          norm_num [Real.rpow_natCast]
        rwa [hval] at h
      have hmul := mul_le_mul_of_nonneg_right h16 (Real.rpow_nonneg hB0pos.le e)
      linarith
    by_cases hU2 : U ≤ 2
    · -- U ≤ 2
      have hρle : predictionRho row N lval Uvec ≤ Real.sqrt 2 * U := by
        have hsq_le : predictionRho row N lval Uvec ^ 2 ≤ (Real.sqrt 2 * U) ^ 2 := by
          rw [s2_predictionRho_sq, hUnorm]
          have hθ2U : predictionTheta row N lval ^ 2 ≤ U ^ 2 := by
            simpa using pow_le_pow_left₀ hθ0.le hUθ 2
          have hnum : predictionTheta row N lval ^ 2 + U ^ 2 ≤ 2 * U ^ 2 := by
            nlinarith
          have hden : 1 ≤ 1 + U ^ 2 := by nlinarith [sq_nonneg U]
          calc (predictionTheta row N lval ^ 2 + U ^ 2) / (1 + U ^ 2)
              ≤ predictionTheta row N lval ^ 2 + U ^ 2 := by
                rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + U ^ 2)]
                nlinarith [sq_nonneg U, hU0.le,
                  sq_nonneg (predictionTheta row N lval)]
            _ ≤ 2 * U ^ 2 := hnum
            _ = (Real.sqrt 2 * U) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        exact (sq_le_sq₀ (le_of_lt hρUpos) (by positivity)).mp hsq_le
      have hB0ge : lval * (Real.sqrt 2 * U) ^ (-predictionP row) ≤
          predictionRadius row N lval Uvec := by
        rw [hB0eq]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hρUpos hρle
            (by linarith [hp0] : -predictionP row ≤ 0)) hlpos.le
      have hBpow_le : predictionRadius row N lval Uvec ^ e ≤
          (lval * (Real.sqrt 2 * U) ^ (-predictionP row)) ^ e := by
        have hlowpos : 0 < lval * (Real.sqrt 2 * U) ^ (-predictionP row) :=
          mul_pos hlpos (Real.rpow_pos_of_pos (by positivity) _)
        exact Real.rpow_le_rpow_of_nonpos hlowpos hB0ge heneg.le
      have hsimp : (lval * (Real.sqrt 2 * U) ^ (-predictionP row)) ^ e =
          lval ^ e * (Real.sqrt 2 * U) ^ (-predictionP row * e) := by
        rw [Real.mul_rpow hlpos.le (Real.rpow_nonneg (by positivity) _)]
        rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ Real.sqrt 2 * U)]
      have hv0 : min 1 (U / 2) = U / 2 := by rw [min_eq_right]; linarith
      have hδpos : 0 < 1 / (1 - d) := one_div_pos.mpr (by linarith)
      have hδle : 1 / (1 - d) ≤ 2 := by
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - d)]
        linarith
      have hexp_eq : -predictionP row * e = 1 + 1 / (1 - d) := by
        have h1 : (1 : ℝ) - (row.d : ℝ) ≠ 0 := by linarith
        have he' : e = -2 + (row.d : ℝ) := by rw [hedef, hddef]
        have hcalc : -(1 / (1 - (row.d : ℝ))) * (-2 + (row.d : ℝ)) =
            1 + 1 / (1 - (row.d : ℝ)) := by
          field_simp [h1]
          ring
        unfold predictionP
        rw [he']
        exact hcalc
      have hApos : 0 < Real.sqrt 2 * U := by positivity
      have hA_le4 : Real.sqrt 2 * U ≤ 4 := by
        have hs2 : Real.sqrt 2 ≤ 2 := by
          have := Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 4)
          simpa using this
        nlinarith [Real.sqrt_nonneg 2, hU2]
      have hAδ : (Real.sqrt 2 * U) ^ (1 / (1 - d)) ≤ 16 := by
        by_cases hA1 : Real.sqrt 2 * U ≤ 1
        · have hle1 : (Real.sqrt 2 * U) ^ (1 / (1 - d)) ≤ 1 :=
            Real.rpow_le_one hApos.le hA1 hδpos.le
          linarith
        · have hAge1 : 1 ≤ Real.sqrt 2 * U := le_of_not_ge hA1
          have h := Real.rpow_le_rpow_of_exponent_le hAge1 hδle
          have h2 : (Real.sqrt 2 * U) ^ (2 : ℝ) ≤ 16 := by
            have hsq : (Real.sqrt 2 * U) ^ 2 ≤ (4 : ℝ) ^ 2 :=
              pow_le_pow_left₀ hApos.le hA_le4 2
            norm_num at hsq ⊢
            exact hsq
          linarith
      have hArith : (Real.sqrt 2 * U) ^ (-predictionP row * e) / (U / 2) ≤ 64 := by
        rw [hexp_eq, Real.rpow_add hApos, Real.rpow_one]
        have hquot : (Real.sqrt 2 * U) / (U / 2) = 2 * Real.sqrt 2 := by
          field_simp [hU0.ne']
        calc (Real.sqrt 2 * U * (Real.sqrt 2 * U) ^ (1 / (1 - d))) / (U / 2)
            = ((Real.sqrt 2 * U) / (U / 2)) *
                (Real.sqrt 2 * U) ^ (1 / (1 - d)) := by ring
          _ = (2 * Real.sqrt 2) * (Real.sqrt 2 * U) ^ (1 / (1 - d)) := by rw [hquot]
          _ ≤ (2 * Real.sqrt 2) * 16 := by
              gcongr
          _ ≤ 64 := by
              have hs2 : Real.sqrt 2 ≤ 2 := by
                have := Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 4)
                simpa using this
              linarith
      have hBpow_le' : predictionRadius row N lval Uvec ^ e ≤
          lval ^ e * (Real.sqrt 2 * U) ^ (-predictionP row * e) := by
        rw [hsimp] at hBpow_le
        exact hBpow_le
      have hlval_e_nonneg : 0 ≤ lval ^ e := Real.rpow_nonneg hlpos.le e
      calc (predictionRadius row N lval Uvec / 16) ^ e / min 1 (U / 2)
          ≤ (256 * predictionRadius row N lval Uvec ^ e) / (U / 2) := by
              rw [hv0]; gcongr
        _ = 256 * (predictionRadius row N lval Uvec ^ e / (U / 2)) := by ring
        _ ≤ 256 * ((lval ^ e * (Real.sqrt 2 * U) ^ (-predictionP row * e)) / (U / 2)) := by
              gcongr
        _ = 256 * lval ^ e *
              ((Real.sqrt 2 * U) ^ (-predictionP row * e) / (U / 2)) := by ring
        _ ≤ 256 * lval ^ e * 64 := by
              gcongr
        _ = 16384 * lval ^ e := by ring
    · -- U > 2
      have hUge2 : 2 ≤ U := le_of_not_ge hU2
      have hB0ge_l : lval ≤ predictionRadius row N lval Uvec :=
        s2_predictionRadius_ge_lval hrow hlpos Uvec hθ0 hθ1
      have hB0pow : predictionRadius row N lval Uvec ^ e ≤ lval ^ e :=
        Real.rpow_le_rpow_of_nonpos hlpos hB0ge_l heneg.le
      have hv0 : min 1 (U / 2) = 1 := by
        rw [min_eq_left]
        linarith
      have hl_e_nonneg : 0 ≤ lval ^ e := Real.rpow_nonneg hlpos.le e
      calc (predictionRadius row N lval Uvec / 16) ^ e / min 1 (U / 2)
          ≤ (256 * predictionRadius row N lval Uvec ^ e) / 1 := by
              rw [hv0]; gcongr
        _ = 256 * predictionRadius row N lval Uvec ^ e := by ring
        _ ≤ 256 * lval ^ e := by gcongr
        _ ≤ 16384 * lval ^ e := by linarith
  have hl_e_nonneg : 0 ≤ lval ^ e := Real.rpow_nonneg hlpos.le e
  have hX_nonneg : 0 ≤ (predictionRadius row N lval Uvec / 16) ^ e /
      min 1 (U / 2) := by
    refine div_nonneg (Real.rpow_nonneg (div_pos hB0pos (by norm_num)).le e) ?_
    exact le_min zero_le_one (by linarith)
  have hcoef : (9 : ℝ) / (2 - d) ≤ 6 := by
    rw [div_le_iff₀ hdenpos]
    linarith
  have hcoef_nonneg : 0 ≤ (9 : ℝ) / (2 - d) := by positivity
  have hstep1 : (9 : ℝ) / (2 - d) *
        ((predictionRadius row N lval Uvec / 16) ^ e / min 1 (U / 2))
      ≤ 6 * ((predictionRadius row N lval Uvec / 16) ^ e / min 1 (U / 2)) :=
    mul_le_mul_of_nonneg_right hcoef hX_nonneg
  have hstep2 : 6 * ((predictionRadius row N lval Uvec / 16) ^ e / min 1 (U / 2))
      ≤ 6 * (16384 * lval ^ e) :=
    mul_le_mul_of_nonneg_left hB16_bound (by norm_num)
  calc signH row N +
        9 * (predictionRadius row N lval Uvec / 16) ^ (-2 + (row.d : ℝ)) /
          (2 - (row.d : ℝ)) / min 1 (U / 2)
      = signH row N + (9 / (2 - d)) *
          ((predictionRadius row N lval Uvec / 16) ^ e / min 1 (U / 2)) := by
          rw [hedef]; ring
    _ ≤ lval ^ e + 6 * ((predictionRadius row N lval Uvec / 16) ^ e / min 1 (U / 2)) := by
          linarith [hle_target, hstep1]
    _ ≤ lval ^ e + 6 * (16384 * lval ^ e) := by linarith [hstep2]
    _ ≤ 100000 * lval ^ e := by nlinarith [hl_e_nonneg]
    _ = 100000 * lval ^ (-2 + (row.d : ℝ)) := by rw [hedef]


/-- Arithmetic closure of the "otherwise" case of `eq:caps` for the `M` bound. -/
lemma s2_case_other_M_arith
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 2 ≤ N)
    {lval : ℝ} (hlval : IsS2Radius row N lval) :
    signH row N *
        (1 + (signH row N * predictionTheta row N lval / 4) ^ (-3 + (row.d : ℝ)))
      ≤ 100 * lval ^ (-2 + (row.d : ℝ)) := by
  have hN1 : 1 ≤ N := by omega
  have hdrow := s2_row_d_nonneg_and_lt_half hrow
  have hd0 : 0 ≤ (row.d : ℝ) := hdrow.1
  have hd5 : (row.d : ℝ) < 1 / 2 := hdrow.2
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact s2_signB_pos row hN
    · exact s2_signBPrime_pos row hN
  have hlh : lval < signH row N := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact (s2_radius_lt_h hrow hN).1
    · exact (s2_radius_lt_h hrow hN).2
  have hhpos : 0 < signH row N := s2_signH_pos row hN1
  have hhle1 : signH row N ≤ 1 := s2_signH_le_one hrow hN1
  have hθ0 : 0 < predictionTheta row N lval := s2_predictionTheta_pos row hN1 hlpos
  have hθ1 : predictionTheta row N lval ≤ 1 :=
    (s2_predictionTheta_lt_one hrow hN1 hlpos hlh).le
  have hp0 : 0 < predictionP row := s2_predictionP_pos hrow
  have hp2 : predictionP row ≤ 2 := s2_predictionP_le_two hrow
  have hl_le_h : lval ≤ signH row N := le_of_lt hlh
  have hl_le_one : lval ≤ 1 := le_trans hl_le_h hhle1
  set d : ℝ := (row.d : ℝ) with hddef
  set e : ℝ := -2 + d with hedef
  have heneg : e < 0 := by rw [hedef]; linarith
  have hege : -2 ≤ e := by rw [hedef]; linarith
  have hle_target : signH row N ≤ lval ^ e := by
    have h1 : (1 : ℝ) ≤ signH row N ^ e := by
      have hpowle : signH row N ^ (2 - d) ≤ 1 :=
        Real.rpow_le_one hhpos.le hhle1 (by linarith)
      have hpowpos : 0 < signH row N ^ (2 - d) := Real.rpow_pos_of_pos hhpos _
      have hrew : signH row N ^ e = (signH row N ^ (2 - d))⁻¹ := by
        rw [show e = -(2 - d) by rw [hedef]; ring, Real.rpow_neg hhpos.le]
      rw [hrew]
      exact (one_le_inv₀ hpowpos).mpr hpowle
    have h2 : signH row N ^ e ≤ lval ^ e :=
      Real.rpow_le_rpow_of_nonpos hlpos hl_le_h heneg.le
    calc signH row N ≤ 1 := hhle1
      _ ≤ signH row N ^ e := h1
      _ ≤ lval ^ e := h2
  have hl_eq : lval = signH row N *
      predictionTheta row N lval ^ (1 + predictionP row) :=
    s2_lval_eq_h_theta_one_add_p hrow hN1 hlpos hlh
  have he_neg1 : -3 + (row.d : ℝ) = e - 1 := by rw [hedef]; ring
  have hθe : predictionTheta row N lval ^ (-3 + (row.d : ℝ)) =
      predictionTheta row N lval ^ e / predictionTheta row N lval := by
    rw [he_neg1, Real.rpow_sub hθ0, Real.rpow_one]
  -- main term
  have hterm : signH row N *
        (signH row N * predictionTheta row N lval / 4) ^ (-3 + (row.d : ℝ))
      ≤ 64 * lval ^ e := by
    rw [he_neg1] at *
    have hsplit : (signH row N * predictionTheta row N lval / 4) ^ (e - 1)
        = (signH row N * predictionTheta row N lval) ^ (e - 1) * (1 / 4 : ℝ) ^ (e - 1) := by
      have hEq : signH row N * predictionTheta row N lval / 4 =
          (signH row N * predictionTheta row N lval) * (1 / 4 : ℝ) := by ring
      rw [hEq, Real.mul_rpow (mul_pos hhpos hθ0).le (by norm_num)]
    have h4pow : (1 / 4 : ℝ) ^ (e - 1) ≤ 64 := by
      have hbase : (0 : ℝ) < 1 / 4 := by norm_num
      have hbase1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
      have hexp : -3 ≤ e - 1 := by linarith
      have h := Real.rpow_le_rpow_of_exponent_ge hbase hbase1 hexp
      have hval : (1 / 4 : ℝ) ^ (-3 : ℝ) = 64 := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        norm_num [Real.rpow_natCast]
      rwa [hval] at h
    have hprod : (signH row N * predictionTheta row N lval) ^ (e - 1) =
        (signH row N * predictionTheta row N lval) ^ e /
          (signH row N * predictionTheta row N lval) := by
      rw [show e - 1 = e + (-1 : ℝ) by ring, Real.rpow_add (mul_pos hhpos hθ0),
        Real.rpow_neg_one, div_eq_mul_inv]
    have hmul : signH row N * (signH row N * predictionTheta row N lval) ^ (e - 1)
        = signH row N ^ e * predictionTheta row N lval ^ (e - 1) := by
      have h1 : signH row N ^ e = signH row N * signH row N ^ (e - 1) := by
        calc signH row N ^ e = signH row N ^ (1 + (e - 1)) := by congr 1; ring
          _ = signH row N ^ (1 : ℝ) * signH row N ^ (e - 1) :=
              Real.rpow_add hhpos 1 (e - 1)
          _ = signH row N * signH row N ^ (e - 1) := by rw [Real.rpow_one]
      calc signH row N * (signH row N * predictionTheta row N lval) ^ (e - 1)
          = signH row N *
              (signH row N ^ (e - 1) * predictionTheta row N lval ^ (e - 1)) := by
              rw [Real.mul_rpow hhpos.le hθ0.le]
        _ = (signH row N * signH row N ^ (e - 1)) *
              predictionTheta row N lval ^ (e - 1) := by ring
        _ = signH row N ^ e * predictionTheta row N lval ^ (e - 1) := by rw [← h1]
    have hlpow_eq : lval ^ e = signH row N ^ e *
        predictionTheta row N lval ^ (e * (1 + predictionP row)) := by
      conv_lhs => rw [hl_eq]
      rw [Real.mul_rpow hhpos.le (Real.rpow_nonneg hθ0.le _),
        ← Real.rpow_mul hθ0.le]
      congr 2
      ring
    have hpowθ_le : predictionTheta row N lval ^ (e - 1) ≤
        predictionTheta row N lval ^ (e * (1 + predictionP row)) := by
      refine Real.rpow_le_rpow_of_exponent_ge hθ0 hθ1 ?_
      have h1p := s2_one_add_predictionP hrow
      rw [h1p, ← mul_div_assoc]
      rw [div_le_iff₀ (by linarith [hd5] : (0 : ℝ) < 1 - (row.d : ℝ))]
      have he' : e = -2 + d := hedef
      have hd' : (row.d : ℝ) = d := hddef.symm
      rw [he', hd']
      nlinarith [hd5]
    have hterm_base : signH row N *
        (signH row N * predictionTheta row N lval) ^ (e - 1)
        ≤ lval ^ e := by
      rw [hmul, hlpow_eq]
      exact mul_le_mul_of_nonneg_left hpowθ_le (Real.rpow_nonneg hhpos.le e)
    rw [hsplit]
    calc signH row N * ((signH row N * predictionTheta row N lval) ^ (e - 1) *
            (1 / 4 : ℝ) ^ (e - 1))
        = (signH row N * (signH row N * predictionTheta row N lval) ^ (e - 1)) *
              (1 / 4 : ℝ) ^ (e - 1) := by ring
        _ ≤ lval ^ e * (1 / 4 : ℝ) ^ (e - 1) := by
            exact mul_le_mul_of_nonneg_right hterm_base
              (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) _)
        _ ≤ lval ^ e * 64 := by
            exact mul_le_mul_of_nonneg_left h4pow (Real.rpow_nonneg hlpos.le e)
        _ = 64 * lval ^ e := by ring
  calc signH row N *
        (1 + (signH row N * predictionTheta row N lval / 4) ^ (-3 + (row.d : ℝ)))
      = signH row N + signH row N *
          (signH row N * predictionTheta row N lval / 4) ^ (-3 + (row.d : ℝ)) := by ring
    _ ≤ lval ^ e + 64 * lval ^ e := by linarith [hle_target, hterm]
    _ ≤ 100 * lval ^ e := by
        have hlpow_nonneg : 0 ≤ lval ^ e := Real.rpow_nonneg hlpos.le e
        nlinarith
    _ = 100 * lval ^ (-2 + (row.d : ℝ)) := by rw [hedef]



end RieszChaos
