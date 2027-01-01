module

public import VPFPChaos.Tracking.F3.Modulus
public import VPFPChaos.Tracking.F3.SurvBound
public import VPFPChaos.Tracking.F3.StopBound
public import Mathlib.Analysis.Complex.Exponential

/-!
# Block F3: scalar absorption of the mesh modulus

The `eq:stop` cover uses the smallness condition
`Cmod (N a^{-3} N^{-5} + N^{-5/4}) ≤ B/2`.  This file proves that, for fixed
`Cmod ≥ 0` and `b > 0`, choosing `L0` large enough forces this inequality
uniformly over all `ν` and `N ≥ 2` in the range `InRange L0 ν N`.  The lower
end of `InRange` forces `L^{2/3} ≥ (3/2) L0`, which beats the linear factor in
`Cmod`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F3

open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal BigOperators

/-- Under `InRange L0 ν N`, `L0 L^{1/3} ≤ (2/3) log N ≤ (2/3) L`, hence
`(3/2) L0 ≤ L^{2/3}`. -/
lemma trkF3_inRange_L_rpow_two_thirds {L0 ν : ℝ} {N : ℕ}
    (hL0 : 0 < L0) (hN : 2 ≤ N) (hIn : InRange L0 ν N) :
    (3 / 2 : ℝ) * L0 ≤ (trkF1_L N) ^ (2 / 3 : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL1 : 1 ≤ trkF1_L N := trkF3_L_ge_one N
  have hLpos : 0 < trkF1_L N := lt_of_lt_of_le zero_lt_one hL1
  have hprod_le1 : (N : ℝ) ^ (-(2 / 3 : ℝ)) *
      Real.exp (L0 * (trkF1_L N) ^ (1 / 3 : ℝ)) ≤ 1 := by
    exact hIn.1.trans hIn.2
  have hpos : 0 < (N : ℝ) ^ (-(2 / 3 : ℝ)) *
      Real.exp (L0 * (trkF1_L N) ^ (1 / 3 : ℝ)) := by positivity
  have hlog := Real.log_le_log hpos hprod_le1
  have hlog_eq : Real.log ((N : ℝ) ^ (-(2 / 3 : ℝ)) *
      Real.exp (L0 * (trkF1_L N) ^ (1 / 3 : ℝ))) =
      -(2 / 3 : ℝ) * Real.log (N : ℝ) + L0 * (trkF1_L N) ^ (1 / 3 : ℝ) := by
    rw [Real.log_mul (Real.rpow_pos_of_pos hNpos _).ne' (Real.exp_pos _).ne',
      Real.log_rpow hNpos, Real.log_exp]
  rw [hlog_eq, Real.log_one] at hlog
  have hlogN_le : Real.log (N : ℝ) ≤ trkF1_L N := by
    unfold trkF1_L
    refine Real.log_le_log hNpos ?_
    have : 0 < Real.exp 1 := Real.exp_pos 1
    linarith
  have hmul : L0 * (trkF1_L N) ^ (1 / 3 : ℝ) ≤ (2 / 3 : ℝ) * trkF1_L N := by
    nlinarith
  have hdecomp : trkF1_L N =
      (trkF1_L N) ^ (1 / 3 : ℝ) * (trkF1_L N) ^ (2 / 3 : ℝ) := by
    calc trkF1_L N = (trkF1_L N) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ = (trkF1_L N) ^ ((1 / 3 : ℝ) + (2 / 3 : ℝ)) := by norm_num
      _ = (trkF1_L N) ^ (1 / 3 : ℝ) * (trkF1_L N) ^ (2 / 3 : ℝ) := by
        rw [Real.rpow_add hLpos]
  have hL13pos : 0 < (trkF1_L N) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hLpos _
  have hscaled : (2 / 3 : ℝ) * trkF1_L N =
      ((2 / 3 : ℝ) * (trkF1_L N) ^ (2 / 3 : ℝ)) *
        (trkF1_L N) ^ (1 / 3 : ℝ) := by
    have h := congrArg (fun x : ℝ => (2 / 3 : ℝ) * x) hdecomp
    rw [h]
    ring
  have hmul' : L0 * (trkF1_L N) ^ (1 / 3 : ℝ) ≤
      ((2 / 3 : ℝ) * (trkF1_L N) ^ (2 / 3 : ℝ)) *
        (trkF1_L N) ^ (1 / 3 : ℝ) := by
    calc L0 * (trkF1_L N) ^ (1 / 3 : ℝ)
        ≤ (2 / 3 : ℝ) * trkF1_L N := hmul
      _ = _ := hscaled
  have hcancel := le_of_mul_le_mul_right hmul' hL13pos
  linarith

/-- If `N ≥ 2`, `InRange L0 ν N` and `L0 ≥ 4`, then `L(N) ≥ 2`. -/
lemma trkF3_inRange_L_ge_two {L0 ν : ℝ} {N : ℕ}
    (hL0 : 4 ≤ L0) (hN : 2 ≤ N) (hIn : InRange L0 ν N) :
    2 ≤ trkF1_L N := by
  have hL0pos : 0 < L0 := by linarith
  have hlower := trkF3_inRange_L_rpow_two_thirds hL0pos hN hIn
  have hL1 : 1 ≤ trkF1_L N := trkF3_L_ge_one N
  have hpow_le : (trkF1_L N) ^ (2 / 3 : ℝ) ≤ trkF1_L N := by
    calc (trkF1_L N) ^ (2 / 3 : ℝ) ≤ (trkF1_L N) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = trkF1_L N := Real.rpow_one _
  linarith

/-- The key inverse-cube bound `a^{-3} ≤ N`. -/
lemma trkF3_a_neg3_le_N (N : ℕ) (hN : 2 ≤ N) :
    (trkF1_a N) ^ (-(3 : ℝ)) ≤ (N : ℝ) := by
  have hN0 : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hL1 : 1 ≤ trkF1_L N := trkF3_L_ge_one N
  have hLpos : 0 < trkF1_L N := lt_of_lt_of_le zero_lt_one hL1
  have hapos : 0 < trkF1_a N := trkF3_a_pos N hN
  have hcube : (trkF1_a N) ^ 3 = (trkF1_L N) ^ 2 / (N : ℝ) :=
    trkF3_a_cube_eq N hN0
  have hinv : (trkF1_a N) ^ (-(3 : ℝ)) = (N : ℝ) / (trkF1_L N) ^ 2 := by
    rw [show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hapos.le,
      Real.rpow_natCast, hcube]
    field_simp [hNpos.ne', hLpos.ne']
  rw [hinv, div_le_iff₀ (by positivity : (0 : ℝ) < (trkF1_L N) ^ 2)]
  have hL2 : 1 ≤ (trkF1_L N) ^ 2 := one_le_pow₀ hL1
  nlinarith

/-- Lower bound `N ≥ exp(L(N))/2` when `L(N) ≥ 2`. -/
lemma trkF3_N_ge_half_exp_L {N : ℕ} (hN : 2 ≤ N) (hL : 2 ≤ trkF1_L N) :
    Real.exp (trkF1_L N) / 2 ≤ (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hargpos : 0 < Real.exp 1 + (N : ℝ) := by positivity
  have hexpL : Real.exp (trkF1_L N) = Real.exp 1 + (N : ℝ) := by
    unfold trkF1_L
    exact Real.exp_log hargpos
  have hLsub : 1 ≤ trkF1_L N - 1 := by linarith
  have hexp_split : Real.exp (trkF1_L N) =
      Real.exp 1 * Real.exp (trkF1_L N - 1) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp_ge : Real.exp 1 ≤ Real.exp (trkF1_L N - 1) :=
    Real.exp_le_exp.mpr hLsub
  have he1pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hmul : Real.exp 1 * Real.exp 1 ≤ Real.exp (trkF1_L N) := by
    rw [hexp_split]
    exact mul_le_mul_of_nonneg_left hexp_ge he1pos.le
  have h2e : 2 * Real.exp 1 < Real.exp (trkF1_L N) := by
    have h := Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero
    have h2 : (2 : ℝ) < Real.exp 1 := by
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using h
    nlinarith
  have hN_eq : (N : ℝ) = Real.exp (trkF1_L N) - Real.exp 1 := by
    linarith [hexpL]
  linarith

/-- **Scalar absorption for `eq:stop`**: for any `Cmod ≥ 0` and `b > 0`, a
sufficiently large `L0` forces
`Cmod (N a^{-3} N^{-5} + N^{-5/4}) ≤ B/2`
for every `N ≥ 2` and `InRange L0 ν N`. -/
theorem trkF3_stop_modulus_absorption
    (Cmod b : ℝ) (hCmod : 0 ≤ Cmod) (hb : 0 < b) :
    ∃ L0 : ℝ, 0 < L0 ∧
      ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
        Cmod * ((N : ℝ) * (trkF1_a N) ^ (-(3 : ℝ)) *
              trkF3_meshStep N + (trkF3_meshStep N) ^ (1 / 4 : ℝ)) ≤
          trkF1_B b N / 2 := by
  let L0 : ℝ := max 4 (22 * (Cmod + 1))
  have hL0pos : 0 < L0 := by
    dsimp [L0]
    have hC : 0 ≤ Cmod + 1 := by linarith
    have h11 : 0 ≤ 22 * (Cmod + 1) := mul_nonneg (by norm_num) hC
    nlinarith [le_max_left 4 (22 * (Cmod + 1)), le_max_right 4 (22 * (Cmod + 1))]
  refine ⟨L0, hL0pos, ?_⟩
  intro N ν hN hIn
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hL0_ge4 : 4 ≤ L0 := le_max_left _ _
  have hL0_ge22 : 22 * (Cmod + 1) ≤ L0 := le_max_right _ _
  have hL : 2 ≤ trkF1_L N := trkF3_inRange_L_ge_two hL0_ge4 hN hIn
  have hL1 : 1 ≤ trkF1_L N := by linarith
  have hLpos : 0 < trkF1_L N := lt_of_lt_of_le zero_lt_one hL1
  have hapos : 0 < trkF1_a N := trkF3_a_pos N hN
  have hBpos : 0 < trkF1_B b N := by
    unfold trkF1_B
    positivity
  -- `32 Cmod ≤ L^{2/3}`
  have hLower := trkF3_inRange_L_rpow_two_thirds hL0pos hN hIn
  have hL23 : 32 * Cmod ≤ (trkF1_L N) ^ (2 / 3 : ℝ) := by
    have h1 : (3 / 2 : ℝ) * (22 * (Cmod + 1)) ≤ (3 / 2 : ℝ) * L0 :=
      mul_le_mul_of_nonneg_left hL0_ge22 (by norm_num)
    have h2 : 32 * Cmod ≤ (3 / 2 : ℝ) * (22 * (Cmod + 1)) := by nlinarith
    exact h2.trans (h1.trans hLower)
  -- The mesh bracket is at most `2 N^{-5/4}`
  have hmesh : trkF3_meshStep N = ((N : ℝ) ^ 5)⁻¹ := trkF3_meshStep_eq_inv_pow N
  have ha_neg3 : (trkF1_a N) ^ (-(3 : ℝ)) ≤ (N : ℝ) := trkF3_a_neg3_le_N N hN
  have hterm1 : (N : ℝ) * (trkF1_a N) ^ (-(3 : ℝ)) * trkF3_meshStep N ≤
      (N : ℝ) ^ (-(3 : ℝ)) := by
    rw [hmesh]
    have hNa : (N : ℝ) * (trkF1_a N) ^ (-(3 : ℝ)) ≤ (N : ℝ) * (N : ℝ) :=
      mul_le_mul_of_nonneg_left ha_neg3 hNpos.le
    have hstep := mul_le_mul_of_nonneg_right hNa (by positivity : 0 ≤ ((N : ℝ) ^ 5)⁻¹)
    calc (N : ℝ) * (trkF1_a N) ^ (-(3 : ℝ)) * ((N : ℝ) ^ 5)⁻¹
        ≤ ((N : ℝ) * (N : ℝ)) * ((N : ℝ) ^ 5)⁻¹ := hstep
      _ = (N : ℝ) ^ (-(3 : ℝ)) := by
          rw [show (-(3 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hNpos.le,
            Real.rpow_natCast]
          field_simp [hNpos.ne']
  have hpowmono : (N : ℝ) ^ (-(3 : ℝ)) ≤ (N : ℝ) ^ (-(5 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hterm2 : (trkF3_meshStep N) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (-(5 / 4 : ℝ)) := by
    rw [hmesh]
    have hbase : ((N : ℝ) ^ 5)⁻¹ = (N : ℝ) ^ (-(5 : ℝ)) := by
      rw [show (-(5 : ℝ)) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hNpos.le,
        Real.rpow_natCast]
    rw [hbase, ← Real.rpow_mul hNpos.le]
    norm_num
  have hbracket : (N : ℝ) * (trkF1_a N) ^ (-(3 : ℝ)) * trkF3_meshStep N +
      (trkF3_meshStep N) ^ (1 / 4 : ℝ) ≤ 2 * (N : ℝ) ^ (-(5 / 4 : ℝ)) := by
    linarith
  -- `N^{-5/4} ≤ 2^{5/4} exp(-5L/4)`
  have hNge := trkF3_N_ge_half_exp_L hN hL
  have hNinv : (N : ℝ) ^ (-(5 / 4 : ℝ)) ≤
      2 ^ (5 / 4 : ℝ) * Real.exp (-(5 / 4 : ℝ) * trkF1_L N) := by
    rw [Real.rpow_neg hNpos.le]
    have hpow : (Real.exp (trkF1_L N) / 2) ^ (5 / 4 : ℝ) ≤
        (N : ℝ) ^ (5 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hNge (by norm_num)
    have hinv := inv_anti₀ (by positivity :
      0 < (Real.exp (trkF1_L N) / 2) ^ (5 / 4 : ℝ)) hpow
    refine hinv.trans (le_of_eq ?_)
    rw [Real.div_rpow (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp_inv : ((Real.exp (trkF1_L N)) ^ (5 / 4 : ℝ))⁻¹ =
        Real.exp (-((5 / 4 : ℝ) * trkF1_L N)) := by
      rw [← Real.exp_mul, ← Real.exp_neg]
      congr 2
      ring
    calc ((Real.exp (trkF1_L N)) ^ (5 / 4 : ℝ) / (2 : ℝ) ^ (5 / 4 : ℝ))⁻¹
        = ((2 : ℝ) ^ (5 / 4 : ℝ)) *
            ((Real.exp (trkF1_L N)) ^ (5 / 4 : ℝ))⁻¹ := by
          rw [div_eq_mul_inv, mul_inv, inv_inv]
          ring
      _ = (2 : ℝ) ^ (5 / 4 : ℝ) *
            Real.exp (-((5 / 4 : ℝ) * trkF1_L N)) := by rw [hexp_inv]
      _ = (2 : ℝ) ^ (5 / 4 : ℝ) *
            Real.exp (-(5 / 4 : ℝ) * trkF1_L N) := by
          congr 2
          ring
  have hleft_bound : Cmod * ((N : ℝ) * (trkF1_a N) ^ (-(3 : ℝ)) *
      trkF3_meshStep N + (trkF3_meshStep N) ^ (1 / 4 : ℝ)) ≤
      Cmod * (2 * (2 ^ (5 / 4 : ℝ) * Real.exp (-(5 / 4 : ℝ) * trkF1_L N))) := by
    have h1 := mul_le_mul_of_nonneg_left hbracket hCmod
    have h2 := mul_le_mul_of_nonneg_left hNinv (by positivity : 0 ≤ 2 * Cmod)
    nlinarith
  -- `B/2 ≥ (1/2) L^{2/3} exp(-L/3 + b L^{1/3})`
  have hN_lt_exp : (N : ℝ) < Real.exp (trkF1_L N) := by
    have hargpos : 0 < Real.exp 1 + (N : ℝ) := by positivity
    have hexpL : Real.exp (trkF1_L N) = Real.exp 1 + (N : ℝ) := by
      unfold trkF1_L
      exact Real.exp_log hargpos
    have hEpos : 0 < Real.exp 1 := Real.exp_pos 1
    linarith
  have ha_ge : (Real.exp (trkF1_L N)) ^ (-(1 / 3 : ℝ)) * (trkF1_L N) ^ (2 / 3 : ℝ) ≤
      trkF1_a N := by
    unfold trkF1_a
    have hdiv : (trkF1_L N) ^ 2 / Real.exp (trkF1_L N) ≤
        (trkF1_L N) ^ 2 / (N : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hNpos hN_lt_exp.le
    have hmono := Real.rpow_le_rpow
      (show 0 ≤ (trkF1_L N) ^ 2 / Real.exp (trkF1_L N) by positivity) hdiv
      (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hEq : (Real.exp (trkF1_L N)) ^ (-(1 / 3 : ℝ)) * (trkF1_L N) ^ (2 / 3 : ℝ) =
        ((trkF1_L N) ^ 2 / Real.exp (trkF1_L N)) ^ (1 / 3 : ℝ) := by
      have hnum : ((trkF1_L N) ^ 2) ^ (1 / 3 : ℝ) = (trkF1_L N) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_natCast (trkF1_L N) 2, ← Real.rpow_mul hLpos.le]
        norm_num
      calc (Real.exp (trkF1_L N)) ^ (-(1 / 3 : ℝ)) * (trkF1_L N) ^ (2 / 3 : ℝ)
          = ((Real.exp (trkF1_L N)) ^ (1 / 3 : ℝ))⁻¹ *
              (trkF1_L N) ^ (2 / 3 : ℝ) := by
              rw [Real.rpow_neg (Real.exp_pos _).le]
        _ = (trkF1_L N) ^ (2 / 3 : ℝ) /
              (Real.exp (trkF1_L N)) ^ (1 / 3 : ℝ) := by
              rw [div_eq_mul_inv]
              ring
        _ = ((trkF1_L N) ^ 2) ^ (1 / 3 : ℝ) /
              (Real.exp (trkF1_L N)) ^ (1 / 3 : ℝ) := by rw [hnum]
        _ = ((trkF1_L N) ^ 2 / Real.exp (trkF1_L N)) ^ (1 / 3 : ℝ) := by
              rw [Real.div_rpow (by positivity) (Real.exp_pos _).le]
    rw [hEq]
    exact hmono
  have hB_lower : (1 / 2 : ℝ) * (Real.exp (trkF1_L N)) ^ (-(1 / 3 : ℝ)) *
      (trkF1_L N) ^ (2 / 3 : ℝ) * Real.exp (b * (trkF1_L N) ^ (1 / 3 : ℝ)) ≤
      trkF1_B b N / 2 := by
    unfold trkF1_B
    have h := mul_le_mul_of_nonneg_right ha_ge
      (by positivity : 0 ≤ Real.exp (b * (trkF1_L N) ^ (1 / 3 : ℝ)))
    nlinarith
  -- Compare the two exponential bounds
  let E : ℝ := Real.exp ((5 / 4 : ℝ) * trkF1_L N)
  have hEpos : 0 < E := Real.exp_pos _
  have hmain_mul : Cmod * (2 * (2 ^ (5 / 4 : ℝ) * Real.exp (-(5 / 4 : ℝ) * trkF1_L N))) * E ≤
      ((1 / 2 : ℝ) * (Real.exp (trkF1_L N)) ^ (-(1 / 3 : ℝ)) *
        (trkF1_L N) ^ (2 / 3 : ℝ) * Real.exp (b * (trkF1_L N) ^ (1 / 3 : ℝ))) * E := by
    have hp2 : (2 : ℝ) * 2 ^ (5 / 4 : ℝ) = 2 ^ (9 / 4 : ℝ) := by
      rw [show (9 / 4 : ℝ) = 1 + 5 / 4 by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    have hleft : Cmod * (2 * (2 ^ (5 / 4 : ℝ) * Real.exp (-(5 / 4 : ℝ) * trkF1_L N))) * E =
        2 ^ (9 / 4 : ℝ) * Cmod := by
      dsimp [E]
      calc Cmod * (2 * (2 ^ (5 / 4 : ℝ) * Real.exp (-(5 / 4 : ℝ) * trkF1_L N))) *
            Real.exp ((5 / 4 : ℝ) * trkF1_L N)
          = Cmod * (2 * 2 ^ (5 / 4 : ℝ)) *
              (Real.exp (-(5 / 4 : ℝ) * trkF1_L N) * Real.exp ((5 / 4 : ℝ) * trkF1_L N)) := by ring
        _ = Cmod * (2 * 2 ^ (5 / 4 : ℝ)) * Real.exp (0 : ℝ) := by
            rw [← Real.exp_add]
            congr 2
            ring_nf
        _ = 2 ^ (9 / 4 : ℝ) * Cmod := by rw [Real.exp_zero, hp2]; ring
    have hright : ((1 / 2 : ℝ) * (Real.exp (trkF1_L N)) ^ (-(1 / 3 : ℝ)) *
          (trkF1_L N) ^ (2 / 3 : ℝ) * Real.exp (b * (trkF1_L N) ^ (1 / 3 : ℝ))) * E =
        (1 / 2 : ℝ) * (trkF1_L N) ^ (2 / 3 : ℝ) *
          Real.exp ((11 / 12 : ℝ) * trkF1_L N + b * (trkF1_L N) ^ (1 / 3 : ℝ)) := by
      have hexpE : (Real.exp (trkF1_L N)) ^ (-(1 / 3 : ℝ)) * E =
          Real.exp ((11 / 12 : ℝ) * trkF1_L N) := by
        dsimp [E]
        rw [← Real.exp_mul, ← Real.exp_add]
        congr 1
        ring
      calc ((1 / 2 : ℝ) * (Real.exp (trkF1_L N)) ^ (-(1 / 3 : ℝ)) *
            (trkF1_L N) ^ (2 / 3 : ℝ) * Real.exp (b * (trkF1_L N) ^ (1 / 3 : ℝ))) * E
          = (1 / 2 : ℝ) * (trkF1_L N) ^ (2 / 3 : ℝ) *
              (((Real.exp (trkF1_L N)) ^ (-(1 / 3 : ℝ)) * E) *
                Real.exp (b * (trkF1_L N) ^ (1 / 3 : ℝ))) := by ring
        _ = (1 / 2 : ℝ) * (trkF1_L N) ^ (2 / 3 : ℝ) *
              (Real.exp ((11 / 12 : ℝ) * trkF1_L N) *
                Real.exp (b * (trkF1_L N) ^ (1 / 3 : ℝ))) := by rw [hexpE]
        _ = (1 / 2 : ℝ) * (trkF1_L N) ^ (2 / 3 : ℝ) *
              Real.exp ((11 / 12 : ℝ) * trkF1_L N + b * (trkF1_L N) ^ (1 / 3 : ℝ)) := by
            rw [← Real.exp_add]
    rw [hleft, hright]
    have h2C : (2 : ℝ) ^ (9 / 4 : ℝ) ≤ 16 := by
      have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
      rw [h16]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
    have h16C : (2 : ℝ) ^ (9 / 4 : ℝ) * Cmod ≤ 16 * Cmod :=
      mul_le_mul_of_nonneg_right h2C hCmod
    have hexp_ge_one : 1 ≤ Real.exp ((11 / 12 : ℝ) * trkF1_L N + b * (trkF1_L N) ^ (1 / 3 : ℝ)) := by
      apply Real.one_le_exp
      have hpow_nonneg : 0 ≤ (trkF1_L N) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hLpos.le _
      have hbpart : 0 ≤ b * (trkF1_L N) ^ (1 / 3 : ℝ) := mul_nonneg hb.le hpow_nonneg
      have hLpart : 0 ≤ (11 / 12 : ℝ) * trkF1_L N := mul_nonneg (by norm_num) hLpos.le
      linarith
    have hL23_nonneg : 0 ≤ (trkF1_L N) ^ (2 / 3 : ℝ) := Real.rpow_nonneg hLpos.le _
    have hhalf : 16 * Cmod ≤ (1 / 2 : ℝ) * (trkF1_L N) ^ (2 / 3 : ℝ) := by
      nlinarith [hL23]
    have hprod :
        (1 / 2 : ℝ) * (trkF1_L N) ^ (2 / 3 : ℝ) ≤
          (1 / 2 : ℝ) * (trkF1_L N) ^ (2 / 3 : ℝ) *
            Real.exp ((11 / 12 : ℝ) * trkF1_L N + b * (trkF1_L N) ^ (1 / 3 : ℝ)) := by
      have h := mul_le_mul_of_nonneg_left hexp_ge_one
        (by positivity : 0 ≤ (1 / 2 : ℝ) * (trkF1_L N) ^ (2 / 3 : ℝ))
      simpa using h
    exact h16C.trans (hhalf.trans hprod)
  have hmain : Cmod * (2 * (2 ^ (5 / 4 : ℝ) * Real.exp (-(5 / 4 : ℝ) * trkF1_L N))) ≤
      (1 / 2 : ℝ) * (Real.exp (trkF1_L N)) ^ (-(1 / 3 : ℝ)) *
        (trkF1_L N) ^ (2 / 3 : ℝ) * Real.exp (b * (trkF1_L N) ^ (1 / 3 : ℝ)) :=
    le_of_mul_le_mul_right hmain_mul hEpos
  exact hleft_bound.trans (hmain.trans hB_lower)

end VPFPChaos.Tracking.F3
