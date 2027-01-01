module

public import VPFPChaos.Tracking.Interface.H3
public import VPFPChaos.Tracking.H3.ANorm
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# P3/P4 support: the `A`-norm conjunct of the repaired H3 interface

The analytic estimate `trkH3_ANorm_clause_q4` is proved in `P3ANorm.lean` (copied from
block H3 against the P3-repaired H3 definitions).  Under the P4 quantifier order
`∃ L0 > 2b+1` the hypothesis `4 ≤ q` is automatic: choosing `L0` large forces `N ≥ 27`
whenever `InRange L0 ν N`, hence `q = ⌈log(e+N)⌉ ≥ 4`.  This file proves the fourth
conjunct of the P3/P4-repaired `trkH3All` as a standalone theorem.

Main declaration: `trkP3_ANorm_clause_repaired`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

lemma trkP3_log_e_add_two_pos : 0 < Real.log (Real.exp 1 + 2) := by
  apply Real.log_pos
  have hexp : (1 : ℝ) < Real.exp 1 := by
    have h := Real.exp_lt_exp.mpr (show (0 : ℝ) < 1 by norm_num)
    simpa using h
  linarith

lemma trkP3_log_e_add_two_ne : Real.log (Real.exp 1 + 2) ≠ 0 :=
  trkP3_log_e_add_two_pos.ne'

lemma trkP3_q_ge_four_of_ge {N : ℕ} (hN : 27 ≤ N) :
    4 ≤ Interface.trkH3_q N := by
  have hexp1_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  have hexp1_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hcpow : Real.exp 3 = (Real.exp 1) ^ 3 := (Real.exp_one_pow 3).symm
  have hpow_lt : (Real.exp 1) ^ 3 < (3 : ℝ) ^ 3 := by
    exact pow_lt_pow_left₀ hexp1_lt3 hexp1_pos.le (by norm_num : 3 ≠ 0)
  have hNge : (27 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h3 : Real.exp 3 < Real.exp 1 + (N : ℝ) := by
    rw [hcpow]
    have h27 : (27 : ℝ) = (3 : ℝ) ^ 3 := by norm_num
    linarith
  have hlog : (3 : ℝ) < Real.log (Real.exp 1 + (N : ℝ)) := by
    rw [← Real.log_exp 3]
    exact Real.log_lt_log (Real.exp_pos 3) h3
  unfold Interface.trkH3_q Interface.trkH3_L
  have hle : Real.log (Real.exp 1 + (N : ℝ)) ≤ (Nat.ceil (Real.log (Real.exp 1 + (N : ℝ))) : ℝ) :=
    Nat.le_ceil _
  have h3real : (3 : ℝ) < (Nat.ceil (Real.log (Real.exp 1 + (N : ℝ))) : ℝ) :=
    lt_of_lt_of_le hlog hle
  have h3nat : 3 < Nat.ceil (Real.log (Real.exp 1 + (N : ℝ))) := by exact_mod_cast h3real
  omega

/-- The fourth conjunct of the P3/P4-repaired H3 interface (`A`-norm bound), under the
repaired quantifier order `∃ C, ∀ b > 0, ∃ L0 > 2b+1, ∀ N ν`. -/
theorem trkP3_ANorm_clause_repaired (φ : Pos → ℝ) (hφ : Interface.trkH3_Mollifier φ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (b : ℝ), 0 < b → ∃ (L0 : ℝ), 2 * b + 1 < L0 ∧
        ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
          ∀ (q : ℕ), q = Interface.trkH3_q N →
            Interface.trkH3_A_norm φ N q ≤
                ENNReal.ofReal (C * (Interface.trkH3_a N) ^ (1 - 3 / (q : ℝ))) ∧
              (Interface.trkH3_a N) ^ (1 - 3 / (q : ℝ)) ≤
                C * Interface.trkH3_a N := by
  obtain ⟨C, hC, h⟩ := trkH3_ANorm_clause_q4 φ hφ
  refine ⟨C, hC, fun b hb => ?_⟩
  let B : ℝ := (2 / 3 * Real.log 26) /
    (Real.log (Real.exp 1 + 2)) ^ (1 / 3 : ℝ)
  refine ⟨max (2 * b + 1) B + 1, ?_, fun N ν hN hrange q hq => ?_⟩
  · have hle : 2 * b + 1 ≤ max (2 * b + 1) B := le_max_left _ _
    linarith
  · have hN27 : 27 ≤ N := by
      by_contra hlt
      have hNleNat : N ≤ 26 := by omega
      have hNle : (N : ℝ) ≤ 26 := by exact_mod_cast hNleNat
      have hNpos : (0 : ℝ) < (N : ℝ) := by
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      have h2pos : (0 : ℝ) < Real.exp 1 + 2 := by linarith [Real.exp_pos 1]
      have hN2pos : (0 : ℝ) < Real.exp 1 + (N : ℝ) := by linarith [Real.exp_pos 1]
      -- lower bounds on the two factors
      have hbase : (26 : ℝ) ^ (-(2 / 3 : ℝ)) ≤ (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
        exact Real.rpow_le_rpow_of_nonpos hNpos hNle (by norm_num)
      have hlog_le : Real.log (Real.exp 1 + 2) ≤ Real.log (Real.exp 1 + (N : ℝ)) := by
        apply Real.log_le_log h2pos
        have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      have hroot : (Real.log (Real.exp 1 + 2)) ^ (1 / 3 : ℝ) ≤
          (Real.log (Real.exp 1 + (N : ℝ))) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (trkP3_log_e_add_two_pos.le) hlog_le (by norm_num)
      have hroot_pos : 0 < (Real.log (Real.exp 1 + 2)) ^ (1 / 3 : ℝ) :=
        Real.rpow_pos_of_pos trkP3_log_e_add_two_pos _
      have hBpos : 0 < B := by
        dsimp only [B]
        apply div_pos
        · have hlog26 : 0 < Real.log 26 := Real.log_pos (by norm_num)
          nlinarith
        · positivity
      have hL0gt : B < max (2 * b + 1) B + 1 := by
        have : B ≤ max (2 * b + 1) B := le_max_right _ _
        linarith
      have hL0pos : 0 < max (2 * b + 1) B + 1 := by linarith
      have hmul_lt : (2 / 3 * Real.log 26) <
          (max (2 * b + 1) B + 1) * (Real.log (Real.exp 1 + (N : ℝ))) ^ (1 / 3 : ℝ) := by
        have h1 : B * (Real.log (Real.exp 1 + 2)) ^ (1 / 3 : ℝ) =
            2 / 3 * Real.log 26 := by
          dsimp only [B]
          field_simp [hroot_pos.ne']
        have h2 : B * (Real.log (Real.exp 1 + 2)) ^ (1 / 3 : ℝ) ≤
            B * (Real.log (Real.exp 1 + (N : ℝ))) ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hroot hBpos.le
        have h3 : B * (Real.log (Real.exp 1 + (N : ℝ))) ^ (1 / 3 : ℝ) <
            (max (2 * b + 1) B + 1) * (Real.log (Real.exp 1 + (N : ℝ))) ^ (1 / 3 : ℝ) :=
          mul_lt_mul_of_pos_right hL0gt
            (lt_of_lt_of_le hroot_pos hroot)
        rw [← h1]
        exact lt_of_le_of_lt h2 h3
      have hexp_gt : (26 : ℝ) ^ (2 / 3 : ℝ) <
          Real.exp ((max (2 * b + 1) B + 1) *
            (Real.log (Real.exp 1 + (N : ℝ))) ^ (1 / 3 : ℝ)) := by
        have hdef : (26 : ℝ) ^ (2 / 3 : ℝ) =
            Real.exp (Real.log 26 * (2 / 3 : ℝ)) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 26)]
        rw [hdef]
        apply Real.exp_lt_exp.mpr
        linarith
      have hprod_gt : (1 : ℝ) < (N : ℝ) ^ (-(2 / 3 : ℝ)) *
          Real.exp ((max (2 * b + 1) B + 1) *
            (Real.log (Real.exp 1 + (N : ℝ))) ^ (1 / 3 : ℝ)) := by
        have h1 : (1 : ℝ) = (26 : ℝ) ^ (-(2 / 3 : ℝ)) * (26 : ℝ) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 26)]
          norm_num
        have h2 : (26 : ℝ) ^ (-(2 / 3 : ℝ)) * (26 : ℝ) ^ (2 / 3 : ℝ) <
            (26 : ℝ) ^ (-(2 / 3 : ℝ)) *
              Real.exp ((max (2 * b + 1) B + 1) *
                (Real.log (Real.exp 1 + (N : ℝ))) ^ (1 / 3 : ℝ)) :=
          mul_lt_mul_of_pos_left hexp_gt (Real.rpow_pos_of_pos (by norm_num) _)
        have h3 : (26 : ℝ) ^ (-(2 / 3 : ℝ)) *
              Real.exp ((max (2 * b + 1) B + 1) *
                (Real.log (Real.exp 1 + (N : ℝ))) ^ (1 / 3 : ℝ)) ≤
            (N : ℝ) ^ (-(2 / 3 : ℝ)) *
              Real.exp ((max (2 * b + 1) B + 1) *
                (Real.log (Real.exp 1 + (N : ℝ))) ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right hbase (Real.exp_pos _).le
        calc (1 : ℝ) = (26 : ℝ) ^ (-(2 / 3 : ℝ)) * (26 : ℝ) ^ (2 / 3 : ℝ) := h1
          _ < _ := h2
          _ ≤ _ := h3
      have hlower := hrange.1
      have hν1 := hrange.2
      -- InRange has the lower bound `(N:ℝ)^(-2/3) * exp (L0 * L^(1/3))`; `L = trkH3_L N`
      have hL0eq : max (2 * b + 1) B + 1 = max (2 * b + 1) B + 1 := rfl
      have hlower' : (N : ℝ) ^ (-(2 / 3 : ℝ)) *
          Real.exp ((max (2 * b + 1) B + 1) *
            (Real.log (Real.exp 1 + (N : ℝ))) ^ (1 / 3 : ℝ)) ≤ ν := by
        simpa [InRange, Interface.trkH3_L] using hlower
      linarith
    have hq4 : 4 ≤ Interface.trkH3_q N := trkP3_q_ge_four_of_ge hN27
    have hres := h N (Interface.trkH3_q N) hN hq4 rfl
    simpa [hq] using hres

end VPFPChaos.Tracking.H3
