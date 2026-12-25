module

public import RieszChaos.ProofsB.S2.S2Scale
public import RieszChaos.ProofsB.S2.S2Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Arithmetic for the deterministic force cap (`eq:caps`)
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace RieszChaos

/-- Case-1 arithmetic for the deterministic force cap. -/
lemma s2_case1_Q_arith {α : ℝ} (hα : IsRieszExponent α)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hd2 : (row.d : ℝ) ≤ 2 - α)
    {N : ℕ} (hN : 2 ≤ N) {lval : ℝ} (hlval : IsS2Radius row N lval)
    {Uvec : Pos} {U : ℝ} (hUnorm : ‖Uvec‖ = U)
    (hUθ : predictionTheta row N lval ≤ U) :
    (predictionRadius row N lval Uvec / 16) ^ (1 - α) / (α - 1) / min 1 (U / 2)
      ≤ ((16 : ℝ) ^ α * 16 / (α - 1)) * lval ^ (-1 + (row.d : ℝ)) := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨hd0, hd5⟩ := s2_row_d_nonneg_and_lt_half hrow
  set d : ℝ := (row.d : ℝ) with hddef
  have hα1 : 1 < α := hα.one_lt
  have hαm1 : 0 < α - 1 := by linarith
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact s2_signB_pos row hN
    · exact s2_signBPrime_pos row hN
  have hlh : lval < signH row N := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact (s2_radius_lt_h hrow hN).1
    · exact (s2_radius_lt_h hrow hN).2
  have hhpos : 0 < signH row N := s2_signH_pos row hN1
  have hh1 : signH row N ≤ 1 := s2_signH_le_one hrow hN1
  have hl1 : lval ≤ 1 := le_trans hlh.le hh1
  have hθ0 : 0 < predictionTheta row N lval := s2_predictionTheta_pos row hN1 hlpos
  have hθ1 : predictionTheta row N lval ≤ 1 :=
    (s2_predictionTheta_lt_one hrow hN1 hlpos hlh).le
  have hθρ : predictionTheta row N lval ≤ predictionRho row N lval Uvec :=
    (s2_predictionRho_bounds row N lval Uvec hθ0 hθ1).1
  have hρ1 : predictionRho row N lval Uvec ≤ 1 :=
    (s2_predictionRho_bounds row N lval Uvec hθ0 hθ1).2
  have hρpos : 0 < predictionRho row N lval Uvec :=
    predictionRho_pos row N lval Uvec hθ0
  have hBpos : 0 < predictionRadius row N lval Uvec :=
    s2_predictionRadius_pos row hN1 hlpos Uvec
  have hUpos : 0 < U := lt_of_lt_of_le hθ0 hUθ
  have hρ_sqrtU : predictionRho row N lval Uvec ≤ Real.sqrt 2 * U := by
    have hsq : predictionRho row N lval Uvec ^ 2 ≤ (Real.sqrt 2 * U) ^ 2 := by
      rw [s2_predictionRho_sq, hUnorm]
      have hθ2U : predictionTheta row N lval ^ 2 ≤ U ^ 2 := by
        simpa using pow_le_pow_left₀ hθ0.le hUθ 2
      have hden : 0 < 1 + U ^ 2 := by positivity
      have hfrac : (predictionTheta row N lval ^ 2 + U ^ 2) / (1 + U ^ 2) ≤ 2 * U ^ 2 := by
        rw [div_le_iff₀ hden]
        nlinarith [hθ2U, sq_nonneg U]
      calc (predictionTheta row N lval ^ 2 + U ^ 2) / (1 + U ^ 2)
          ≤ 2 * U ^ 2 := hfrac
        _ = (Real.sqrt 2 * U) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact (sq_le_sq₀ hρpos.le (by positivity)).mp hsq
  -- main power manipulation
  let p : ℝ := predictionP row
  have hp0 : 0 < p := s2_predictionP_pos hrow
  have hc : 1 + p = (2 - d) / (1 - d) := by
    dsimp [p, d]
    simpa using s2_one_add_predictionP hrow
  let A : ℝ := p * (α - 1)
  let Bexp : ℝ := (1 + p) * (1 - α) + (2 - d)
  have hA0 : 0 ≤ A := mul_nonneg hp0.le (by linarith)
  have hA1 : A ≤ 1 := by
    have hdα : α - 1 ≤ 1 - d := by linarith
    calc A = p * (α - 1) := rfl
      _ ≤ p * (1 - d) := mul_le_mul_of_nonneg_left hdα hp0.le
      _ = 1 := by
          dsimp [p, predictionP, d]
          have h1 : (1 : ℝ) - (row.d : ℝ) ≠ 0 := by linarith [hd5]
          field_simp [h1]
  have hBexp0 : 0 ≤ Bexp := by
    have hrew : Bexp = (2 - d) * (2 - d - α) / (1 - d) := by
      dsimp [Bexp]
      rw [hc]
      have h1 : (1 : ℝ) - d ≠ 0 := by linarith [hd5]
      field_simp [h1]
      ring
    have hnum : 0 ≤ 2 - d - α := by linarith
    have hden : 0 < 1 - d := by linarith [hd5]
    have h2d : 0 < 2 - d := by linarith [hd5]
    rw [hrew]
    positivity
  have hsum : A + Bexp = 3 - d - α := by
    dsimp [A, Bexp]
    ring
  have hB0_pow : predictionRadius row N lval Uvec ^ (1 - α) =
      lval ^ (1 - α) * predictionRho row N lval Uvec ^ A := by
    unfold predictionRadius
    rw [Real.mul_rpow hlpos.le (Real.rpow_nonneg hρpos.le _)]
    congr 1
    calc (predictionRho row N lval Uvec ^ (-predictionP row)) ^ (1 - α)
        = predictionRho row N lval Uvec ^ ((-p) * (1 - α)) := by
          rw [Real.rpow_mul hρpos.le]
      _ = predictionRho row N lval Uvec ^ A := by
          congr 1
          dsimp [A, p]
          ring
  have hl_eq : lval = signH row N * predictionTheta row N lval ^ (1 + p) := by
    dsimp [p]
    exact s2_lval_eq_h_theta_one_add_p hrow hN1 hlpos hlh
  have hlpow_relation : lval ^ (1 - α) =
      lval ^ (-1 + d) * signH row N ^ (2 - d - α) *
        predictionTheta row N lval ^ Bexp := by
    have hθpowpos : 0 < predictionTheta row N lval ^ (1 + p) :=
      Real.rpow_pos_of_pos hθ0 _
    set θ := predictionTheta row N lval
    set h := signH row N
    have hpow1 : lval ^ (1 - α) =
        h ^ (1 - α) * θ ^ ((1 + p) * (1 - α)) := by
      rw [hl_eq]
      rw [Real.mul_rpow hhpos.le hθpowpos.le]
      congr 1
      rw [← Real.rpow_mul hθ0.le]
    have hpow2 : lval ^ (-1 + d) =
        h ^ (-1 + d) * θ ^ ((1 + p) * (-1 + d)) := by
      rw [hl_eq]
      rw [Real.mul_rpow hhpos.le hθpowpos.le]
      congr 1
      rw [← Real.rpow_mul hθ0.le]
    have hhsplit : h ^ (1 - α) = h ^ (-1 + d) * h ^ (2 - d - α) := by
      rw [← Real.rpow_add hhpos]
      congr 1
      ring
    have hθsplit : θ ^ ((1 + p) * (1 - α)) =
        θ ^ ((1 + p) * (-1 + d)) * θ ^ Bexp := by
      rw [← Real.rpow_add hθ0]
      congr 1
      dsimp [Bexp]
      have hc1d : (1 + p) * (1 - d) = 2 - d := by
        rw [hc]
        field_simp [show (1 : ℝ) - d ≠ 0 by linarith [hd5]]
      nlinarith [hc1d]
    rw [hpow1, hpow2, hhsplit, hθsplit]
    ring
  have hhe : signH row N ^ (2 - d - α) ≤ 1 := by
    have he : 0 ≤ 2 - d - α := by linarith
    exact Real.rpow_le_one hhpos.le hh1 he
  have hρpow_combine : predictionTheta row N lval ^ Bexp *
      predictionRho row N lval Uvec ^ A ≤ predictionRho row N lval Uvec ^ (A + Bexp) := by
    have h1 : predictionTheta row N lval ^ Bexp ≤ predictionRho row N lval Uvec ^ Bexp :=
      Real.rpow_le_rpow hθ0.le hθρ hBexp0
    calc predictionTheta row N lval ^ Bexp * predictionRho row N lval Uvec ^ A
        ≤ predictionRho row N lval Uvec ^ Bexp * predictionRho row N lval Uvec ^ A :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hρpos.le _)
      _ = predictionRho row N lval Uvec ^ (Bexp + A) :=
          (Real.rpow_add hρpos Bexp A).symm
      _ = predictionRho row N lval Uvec ^ (A + Bexp) := by rw [add_comm]
  have hB0pow_le : predictionRadius row N lval Uvec ^ (1 - α) ≤
      lval ^ (-1 + d) * predictionRho row N lval Uvec ^ (3 - d - α) := by
    calc predictionRadius row N lval Uvec ^ (1 - α)
        = lval ^ (1 - α) * predictionRho row N lval Uvec ^ A := hB0_pow
      _ = (lval ^ (-1 + d) * signH row N ^ (2 - d - α) *
            predictionTheta row N lval ^ Bexp) *
            predictionRho row N lval Uvec ^ A := by rw [hlpow_relation]
      _ = lval ^ (-1 + d) * signH row N ^ (2 - d - α) *
            (predictionTheta row N lval ^ Bexp * predictionRho row N lval Uvec ^ A) := by ring
      _ ≤ lval ^ (-1 + d) * 1 * predictionRho row N lval Uvec ^ (A + Bexp) := by
          have hnonneg : 0 ≤ lval ^ (-1 + d) := Real.rpow_nonneg hlpos.le _
          have hX : 0 ≤ predictionTheta row N lval ^ Bexp *
              predictionRho row N lval Uvec ^ A :=
            mul_nonneg (Real.rpow_nonneg hθ0.le _) (Real.rpow_nonneg hρpos.le _)
          have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhe hnonneg) hX
          have h2 := mul_le_mul_of_nonneg_left hρpow_combine
            (mul_nonneg hnonneg zero_le_one)
          exact h1.trans h2
      _ = lval ^ (-1 + d) * predictionRho row N lval Uvec ^ (3 - d - α) := by
          rw [hsum]
          ring
  have h16eq : (1 / 16 : ℝ) ^ (1 - α) = (16 : ℝ) ^ (α - 1) := by
    rw [show (1 / 16 : ℝ) = (16 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 16)]
    rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 16)]
    congr 1
    ring
  have h16le : (16 : ℝ) ^ (α - 1) ≤ (16 : ℝ) ^ α :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) (by linarith)
  have hB16_le : (predictionRadius row N lval Uvec / 16) ^ (1 - α) ≤
      (16 : ℝ) ^ α * lval ^ (-1 + d) * predictionRho row N lval Uvec ^ (3 - d - α) := by
    have hsplit : (predictionRadius row N lval Uvec / 16) ^ (1 - α) =
        (1 / 16 : ℝ) ^ (1 - α) * predictionRadius row N lval Uvec ^ (1 - α) := by
      rw [show predictionRadius row N lval Uvec / 16 = (1 / 16) * predictionRadius row N lval Uvec by ring]
      exact Real.mul_rpow (by norm_num) hBpos.le
    rw [hsplit, h16eq]
    calc (16 : ℝ) ^ (α - 1) * predictionRadius row N lval Uvec ^ (1 - α)
        ≤ (16 : ℝ) ^ α * (lval ^ (-1 + d) * predictionRho row N lval Uvec ^ (3 - d - α)) := by
          exact mul_le_mul h16le hB0pow_le
            (Real.rpow_nonneg hBpos.le _) (by positivity)
      _ = (16 : ℝ) ^ α * lval ^ (-1 + d) * predictionRho row N lval Uvec ^ (3 - d - α) := by
          ring
  have hκ1 : 1 ≤ 3 - d - α := by linarith
  have hκ2 : 3 - d - α ≤ 2 := by linarith [hα1, hd0]
  have hκ0 : 0 ≤ 3 - d - α := by linarith
  have hratio : predictionRho row N lval Uvec ^ (3 - d - α) / min 1 (U / 2) ≤ 16 := by
    by_cases hU2 : U ≤ 2
    · have hv : min 1 (U / 2) = U / 2 := by
        rw [min_eq_right]
        linarith
      have hpow1 : predictionRho row N lval Uvec ^ (3 - d - α) ≤
          (Real.sqrt 2 * U) ^ (3 - d - α) :=
        Real.rpow_le_rpow hρpos.le hρ_sqrtU hκ0
      have hmul : (Real.sqrt 2 * U) ^ (3 - d - α) =
          (Real.sqrt 2) ^ (3 - d - α) * U ^ (3 - d - α) :=
        Real.mul_rpow (by positivity) hUpos.le
      have hUκ : U ^ (3 - d - α) = U ^ (3 - d - α - 1) * U := by
        calc U ^ (3 - d - α) = U ^ ((3 - d - α - 1) + 1) := by congr 1; ring
          _ = U ^ (3 - d - α - 1) * U ^ (1 : ℝ) := Real.rpow_add hUpos _ 1
          _ = U ^ (3 - d - α - 1) * U := by rw [Real.rpow_one]
      have heq : (Real.sqrt 2 * U) ^ (3 - d - α) / (U / 2)
          = 2 * (Real.sqrt 2) ^ (3 - d - α) * U ^ (3 - d - α - 1) := by
        rw [hmul, hUκ]
        field_simp [hUpos.ne']
      have hsqrt_le_one : (1 : ℝ) ≤ Real.sqrt 2 := by
        have := Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)
        simpa using this
      have hc_le : (Real.sqrt 2) ^ (3 - d - α) ≤ 2 := by
        calc (Real.sqrt 2) ^ (3 - d - α)
            ≤ (Real.sqrt 2) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hsqrt_le_one hκ2
          _ = 2 := by
              rw [Real.rpow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hUpow_le : U ^ (3 - d - α - 1) ≤ 2 := by
        have h1 : U ^ (3 - d - α - 1) ≤ (2 : ℝ) ^ (3 - d - α - 1) :=
          Real.rpow_le_rpow hUpos.le hU2 (by linarith [hκ1])
        have h2 : (2 : ℝ) ^ (3 - d - α - 1) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith [hκ2])
        simpa using h1.trans h2
      calc predictionRho row N lval Uvec ^ (3 - d - α) / min 1 (U / 2)
          ≤ (Real.sqrt 2 * U) ^ (3 - d - α) / (U / 2) := by
              rw [hv]
              exact div_le_div_of_nonneg_right hpow1 (by positivity)
        _ = 2 * (Real.sqrt 2) ^ (3 - d - α) * U ^ (3 - d - α - 1) := heq
        _ ≤ 2 * 2 * 2 := by
              have hnn : 0 ≤ (Real.sqrt 2) ^ (3 - d - α) :=
                Real.rpow_nonneg (Real.sqrt_nonneg 2) _
              have hnn2 : 0 ≤ U ^ (3 - d - α - 1) := Real.rpow_nonneg hUpos.le _
              have hmul := mul_le_mul hc_le hUpow_le hnn2 (by norm_num : (0 : ℝ) ≤ 2)
              nlinarith [hmul, hnn]
        _ ≤ 16 := by norm_num
    · have hv : min 1 (U / 2) = 1 := by
        rw [min_eq_left]
        linarith
      rw [hv, div_one]
      exact le_trans (Real.rpow_le_one hρpos.le hρ1 hκ0) (by norm_num)
  have hvpos : 0 < min 1 (U / 2) := lt_min zero_lt_one (by linarith)
  have hlpow_nonneg : 0 ≤ lval ^ (-1 + d) := Real.rpow_nonneg hlpos.le _
  have htop_nonneg : 0 ≤ (16 : ℝ) ^ α * lval ^ (-1 + d) := by positivity
  calc (predictionRadius row N lval Uvec / 16) ^ (1 - α) / (α - 1) / min 1 (U / 2)
      = ((predictionRadius row N lval Uvec / 16) ^ (1 - α) / min 1 (U / 2)) / (α - 1) := by
          ring
    _ ≤ ((16 : ℝ) ^ α * lval ^ (-1 + d) *
          predictionRho row N lval Uvec ^ (3 - d - α) /
            min 1 (U / 2)) / (α - 1) := by
          exact div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_right hB16_le hvpos.le) hαm1.le
    _ = (16 : ℝ) ^ α * lval ^ (-1 + d) *
          (predictionRho row N lval Uvec ^ (3 - d - α) / min 1 (U / 2)) /
            (α - 1) := by ring
    _ ≤ (16 : ℝ) ^ α * lval ^ (-1 + d) * 16 / (α - 1) := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hratio htop_nonneg) hαm1.le
    _ = ((16 : ℝ) ^ α * 16 / (α - 1)) * lval ^ (-1 + d) := by ring

/-- Case-2 arithmetic for the deterministic force cap. -/
lemma s2_case2_Q_arith {α : ℝ} (hα : IsRieszExponent α)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hd2 : (row.d : ℝ) ≤ 2 - α)
    {N : ℕ} (hN : 2 ≤ N) {lval : ℝ} (hlval : IsS2Radius row N lval) :
    signH row N * (signH row N * predictionTheta row N lval / 2) ^ (-α)
      ≤ (2 : ℝ) ^ α * lval ^ (-1 + (row.d : ℝ)) := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨hd0, hd5⟩ := s2_row_d_nonneg_and_lt_half hrow
  set d : ℝ := (row.d : ℝ) with hddef
  have hlpos : 0 < lval := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact s2_signB_pos row hN
    · exact s2_signBPrime_pos row hN
  have hlh : lval < signH row N := by
    rcases hlval with hl | hl <;> rw [hl]
    · exact (s2_radius_lt_h hrow hN).1
    · exact (s2_radius_lt_h hrow hN).2
  have hhpos : 0 < signH row N := s2_signH_pos row hN1
  have hh1 : signH row N ≤ 1 := s2_signH_le_one hrow hN1
  have hθ0 : 0 < predictionTheta row N lval := s2_predictionTheta_pos row hN1 hlpos
  have hθ1 : predictionTheta row N lval ≤ 1 :=
    (s2_predictionTheta_lt_one hrow hN1 hlpos hlh).le
  have hApos : 0 < signH row N * predictionTheta row N lval := mul_pos hhpos hθ0
  have hA1 : signH row N * predictionTheta row N lval ≤ 1 := by
    calc signH row N * predictionTheta row N lval
        ≤ 1 * predictionTheta row N lval := mul_le_mul_of_nonneg_right hh1 hθ0.le
      _ ≤ 1 := by simpa using hθ1
  have hhalf : (signH row N * predictionTheta row N lval / 2) ^ (-α)
      = (2 : ℝ) ^ α * (signH row N * predictionTheta row N lval) ^ (-α) := by
    have h2inv : (0 : ℝ) ≤ (2 : ℝ)⁻¹ := by positivity
    rw [div_eq_mul_inv, mul_comm (signH row N * predictionTheta row N lval) (2 : ℝ)⁻¹]
    rw [Real.mul_rpow h2inv hApos.le]
    have hinv : ((2 : ℝ)⁻¹) ^ (-α) = (2 : ℝ) ^ α := by
      rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
      rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    rw [hinv]
  have hθpowpos : 0 < predictionTheta row N lval ^ (1 + predictionP row) :=
    Real.rpow_pos_of_pos hθ0 _
  have hl_eq : lval = signH row N * predictionTheta row N lval ^ (1 + predictionP row) :=
    s2_lval_eq_h_theta_one_add_p hrow hN1 hlpos hlh
  have hpow_l : lval ^ (-1 + d) =
      signH row N ^ (-1 + d) * predictionTheta row N lval ^ (-2 + d) := by
    conv_lhs => rw [hl_eq]
    rw [Real.mul_rpow hhpos.le hθpowpos.le]
    congr 1
    rw [← Real.rpow_mul hθ0.le]
    congr 1
    have hc1d : (1 + predictionP row) * (1 - d) = 2 - d := by
      dsimp [d]
      rw [s2_one_add_predictionP hrow]
      field_simp [show (1 : ℝ) - (row.d : ℝ) ≠ 0 by linarith [hd5]]
    nlinarith [hc1d]
  have he : 0 ≤ 2 - d - α := by linarith
  have hhe : signH row N ^ (2 - d - α) ≤ 1 := Real.rpow_le_one hhpos.le hh1 he
  have hθe : predictionTheta row N lval ^ (2 - d - α) ≤ 1 :=
    Real.rpow_le_one hθ0.le hθ1 he
  have hsplit1 : signH row N ^ (1 - α) =
      signH row N ^ (-1 + d) * signH row N ^ (2 - d - α) := by
    rw [← Real.rpow_add hhpos]
    congr 1
    ring
  have hsplit2 : predictionTheta row N lval ^ (-α) =
      predictionTheta row N lval ^ (-2 + d) *
        predictionTheta row N lval ^ (2 - d - α) := by
    rw [← Real.rpow_add hθ0]
    congr 1
    ring
  have hleft : signH row N * (signH row N * predictionTheta row N lval / 2) ^ (-α)
      = (2 : ℝ) ^ α * (signH row N ^ (1 - α) *
          predictionTheta row N lval ^ (-α)) := by
    rw [hhalf]
    calc signH row N * ((2 : ℝ) ^ α *
          (signH row N * predictionTheta row N lval) ^ (-α))
        = (2 : ℝ) ^ α * (signH row N *
            (signH row N * predictionTheta row N lval) ^ (-α)) := by ring
      _ = (2 : ℝ) ^ α * (signH row N *
            (signH row N ^ (-α) * predictionTheta row N lval ^ (-α))) := by
            rw [Real.mul_rpow hhpos.le hθ0.le]
      _ = (2 : ℝ) ^ α * ((signH row N * signH row N ^ (-α)) *
            predictionTheta row N lval ^ (-α)) := by ring
      _ = (2 : ℝ) ^ α * (signH row N ^ (1 - α) *
            predictionTheta row N lval ^ (-α)) := by
            rw [show signH row N * signH row N ^ (-α) = signH row N ^ (1 - α) by
              calc signH row N * signH row N ^ (-α)
                  = signH row N ^ (1 : ℝ) * signH row N ^ (-α) := by rw [Real.rpow_one]
                _ = signH row N ^ ((1 : ℝ) + -α) := (Real.rpow_add hhpos 1 (-α)).symm
                _ = signH row N ^ (1 - α) := by congr]
  rw [hleft, hpow_l, hsplit1, hsplit2]
  have hmul : (2 : ℝ) ^ α * (signH row N ^ (-1 + d) * signH row N ^ (2 - d - α) *
      (predictionTheta row N lval ^ (-2 + d) * predictionTheta row N lval ^ (2 - d - α)))
      = ((2 : ℝ) ^ α * (signH row N ^ (-1 + d) * predictionTheta row N lval ^ (-2 + d))) *
        (signH row N ^ (2 - d - α) * predictionTheta row N lval ^ (2 - d - α)) := by ring
  rw [hmul]
  have hmul_le : signH row N ^ (2 - d - α) * predictionTheta row N lval ^ (2 - d - α) ≤ 1 := by
    calc signH row N ^ (2 - d - α) * predictionTheta row N lval ^ (2 - d - α)
        ≤ 1 * 1 := mul_le_mul hhe hθe (Real.rpow_nonneg hθ0.le _) zero_le_one
      _ = 1 := by norm_num
  calc ((2 : ℝ) ^ α * (signH row N ^ (-1 + d) * predictionTheta row N lval ^ (-2 + d))) *
        (signH row N ^ (2 - d - α) * predictionTheta row N lval ^ (2 - d - α))
      ≤ ((2 : ℝ) ^ α * (signH row N ^ (-1 + d) * predictionTheta row N lval ^ (-2 + d))) * 1 := by
        exact mul_le_mul_of_nonneg_left hmul_le (by positivity)
    _ = (2 : ℝ) ^ α * (signH row N ^ (-1 + d) * predictionTheta row N lval ^ (-2 + d)) := by ring

/-- Case-2 arithmetic with the radius `h θ / 4` used in the proof. -/
lemma s2_case2_Q_arith4 {α : ℝ} (hα : IsRieszExponent α)
    {row : ScalesRow} (hrow : IsSignScaleRow row) (hd2 : (row.d : ℝ) ≤ 2 - α)
    {N : ℕ} (hN : 2 ≤ N) {lval : ℝ} (hlval : IsS2Radius row N lval) :
    signH row N * (signH row N * predictionTheta row N lval / 4) ^ (-α)
      ≤ (4 : ℝ) ^ α * lval ^ (-1 + (row.d : ℝ)) := by
  have hN1 : 1 ≤ N := by omega
  have hθ0 : 0 < predictionTheta row N lval := by
    have hlpos : 0 < lval := by
      rcases hlval with hl | hl <;> rw [hl]
      · exact s2_signB_pos row hN
      · exact s2_signBPrime_pos row hN
    exact s2_predictionTheta_pos row hN1 hlpos
  have hhpos : 0 < signH row N := s2_signH_pos row hN1
  have hApos : 0 < signH row N * predictionTheta row N lval := mul_pos hhpos hθ0
  have hold := s2_case2_Q_arith hα hrow hd2 hN hlval
  have hhalf : (signH row N * predictionTheta row N lval / 4) ^ (-α)
      = (2 : ℝ) ^ α * (signH row N * predictionTheta row N lval / 2) ^ (-α) := by
    have hsplit : signH row N * predictionTheta row N lval / 4 =
        (2 : ℝ)⁻¹ * (signH row N * predictionTheta row N lval / 2) := by ring
    rw [hsplit]
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
      (by positivity : (0 : ℝ) ≤ signH row N * predictionTheta row N lval / 2)]
    have hinv : ((2 : ℝ)⁻¹) ^ (-α) = (2 : ℝ) ^ α := by
      rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
      rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    rw [hinv]
  calc signH row N * (signH row N * predictionTheta row N lval / 4) ^ (-α)
      = (2 : ℝ) ^ α * (signH row N *
          (signH row N * predictionTheta row N lval / 2) ^ (-α)) := by
        rw [hhalf]; ring
    _ ≤ (2 : ℝ) ^ α * ((2 : ℝ) ^ α * lval ^ (-1 + (row.d : ℝ))) := by
        exact mul_le_mul_of_nonneg_left hold (by positivity)
    _ = (4 : ℝ) ^ α * lval ^ (-1 + (row.d : ℝ)) := by
        have h4 : ((2 : ℝ) ^ α * (2 : ℝ) ^ α) = (4 : ℝ) ^ α := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
        rw [show (2 : ℝ) ^ α * ((2 : ℝ) ^ α * lval ^ (-1 + (row.d : ℝ)))
            = ((2 : ℝ) ^ α * (2 : ℝ) ^ α) * lval ^ (-1 + (row.d : ℝ)) by ring, h4]

end RieszChaos
