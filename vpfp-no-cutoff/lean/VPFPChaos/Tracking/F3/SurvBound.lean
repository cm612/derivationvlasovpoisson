module

public import VPFPChaos.Tracking.Interface.F3
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Block F3: algebraic survival and Markov bounds

This file proves two purely algebraic/probabilistic conjuncts of `trkF3All`:
* the large-`b` real estimate converting the Volterra bound
  `C_r(t) ≤ C a L cosh (CT √r)` into `N (2 C_r(t) / B)^r ≤ N^{-10}`;
* the Markov inequality bounding the survival-bad event by
  `N (2 C_r(t) / B)^r` directly from the definition of `C_r`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F3

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- `L(N) = log(e+N)` is at least `1`. -/
lemma trkF3_L_ge_one (N : ℕ) : 1 ≤ trkF1_L N := by
  unfold trkF1_L
  have harg : Real.exp 1 ≤ Real.exp 1 + (N : ℝ) := by
    exact le_add_of_nonneg_right (Nat.cast_nonneg N)
  have hlog := Real.log_le_log (Real.exp_pos 1) harg
  simpa using hlog

/-- `a = (L²/N)^(1/3)` is positive for `N ≥ 2`. -/
lemma trkF3_a_pos (N : ℕ) (hN : 2 ≤ N) : 0 < trkF1_a N := by
  unfold trkF1_a
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < trkF1_L N := lt_of_lt_of_le zero_lt_one (trkF3_L_ge_one N)
  exact Real.rpow_pos_of_pos (div_pos (pow_pos hLpos 2) hNpos) _

/-- `√(L^{2/3}) = L^{1/3}`. -/
lemma trkF3_sqrt_r (N : ℕ) : Real.sqrt (trkF3_r N) = (trkF1_L N) ^ (1 / 3 : ℝ) := by
  unfold trkF3_r
  have hL0 : 0 ≤ trkF1_L N := (trkF3_L_ge_one N).trans' (by norm_num)
  rw [Real.sqrt_eq_rpow]
  calc ((trkF1_L N) ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ)
      = (trkF1_L N) ^ ((2 / 3 : ℝ) * (1 / 2 : ℝ)) := by
        rw [Real.rpow_mul hL0]
    _ = (trkF1_L N) ^ (1 / 3 : ℝ) := by norm_num

/-- `log L ≤ 3 L^{1/3}` for `L ≥ 1`. -/
lemma trkF3_log_L_le (L : ℝ) (hL : 1 ≤ L) :
    Real.log L ≤ 3 * L ^ (1 / 3 : ℝ) := by
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let t : ℝ := L ^ (1 / 3 : ℝ)
  have ht1 : 1 ≤ t := by
    calc (1 : ℝ) = (1 : ℝ) ^ (1 / 3 : ℝ) := by norm_num
      _ ≤ L ^ (1 / 3 : ℝ) := Real.rpow_le_rpow zero_le_one hL (by norm_num)
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hLt : t ^ (3 : ℕ) = L := by
    dsimp [t]
    rw [← Real.rpow_natCast (L ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hLpos.le]
    norm_num
  have hlog : Real.log L = Real.log (t ^ (3 : ℕ)) := by rw [hLt]
  rw [hlog, Real.log_pow]
  have hle : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos htpos
  have : (3 : ℝ) * Real.log t ≤ 3 * t := by nlinarith [ht1]
  calc (3 : ℕ) * Real.log t = (3 : ℝ) * Real.log t := by norm_num
    _ ≤ 3 * t := this

/-- `log cosh x ≤ x` for `x ≥ 0`. -/
lemma trkF3_log_cosh_le {x : ℝ} (hx : 0 ≤ x) : Real.log (Real.cosh x) ≤ x := by
  have hcosh_le : Real.cosh x ≤ Real.exp x := by
    rw [Real.cosh_eq]
    have he : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.exp_pos (-x)]
  calc Real.log (Real.cosh x) ≤ Real.log (Real.exp x) :=
        Real.log_le_log (Real.cosh_pos x) hcosh_le
    _ = x := Real.log_exp x

/-- The real algebraic survival estimate: the iterated Volterra bound implies
`N * (2 C_r / B)^r ≤ N^{-10}` for a suitable large `b`. -/
theorem trkF3_surv_bound_real {C CT : ℝ} (hC : 0 < C) (hCT : 0 < CT) :
    ∃ b : ℝ, 0 < b ∧
      ∀ N : ℕ, 2 ≤ N →
        (N : ℝ) *
            (2 * (C * trkF1_a N * trkF1_L N *
                Real.cosh (CT * Real.sqrt (trkF3_r N))) / trkF1_B b N) ^
              (trkF3_r N) ≤
          (N : ℝ) ^ (-(10 : ℝ)) := by
  let K : ℝ := max (Real.log (2 * C)) 0 + 3 + CT
  have hK : 0 < K := by
    dsimp [K]
    have : 0 ≤ max (Real.log (2 * C)) 0 := le_max_right _ _
    linarith
  refine ⟨K + 12, by linarith, ?_⟩
  intro N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  let L : ℝ := trkF1_L N
  let a : ℝ := trkF1_a N
  let r : ℝ := trkF3_r N
  have hL1 : 1 ≤ L := trkF3_L_ge_one N
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hapos : 0 < a := trkF3_a_pos N hN
  have hLr : L ^ (2 / 3 : ℝ) = r := rfl
  have hLrpos : 0 < r := by
    rw [← hLr]
    exact Real.rpow_pos_of_pos hLpos _
  have hsqrt : Real.sqrt r = L ^ (1 / 3 : ℝ) := trkF3_sqrt_r N
  have hBpos : 0 < trkF1_B (K + 12) N := by
    unfold trkF1_B
    positivity
  -- positivity of the numerator and denominator of the ratio
  have hcoshpos : 0 < Real.cosh (CT * L ^ (1 / 3 : ℝ)) := Real.cosh_pos _
  have hnumpos : 0 < 2 * (C * a * L * Real.cosh (CT * L ^ (1 / 3 : ℝ))) := by
    have : 0 < C * a * L * Real.cosh (CT * L ^ (1 / 3 : ℝ)) := by positivity
    linarith
  have hratio_pos : 0 <
      2 * (C * a * L * Real.cosh (CT * L ^ (1 / 3 : ℝ))) / trkF1_B (K + 12) N :=
    div_pos hnumpos hBpos
  -- the logarithm of the ratio
  have hlog_ratio :
      Real.log (2 * (C * a * L * Real.cosh (CT * L ^ (1 / 3 : ℝ))) /
          trkF1_B (K + 12) N) =
        Real.log (2 * C * L * Real.cosh (CT * L ^ (1 / 3 : ℝ))) -
          (K + 12) * L ^ (1 / 3 : ℝ) := by
    rw [Real.log_div hnumpos.ne' hBpos.ne']
    unfold trkF1_B
    rw [Real.log_mul hapos.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hnum_eq : 2 * (C * a * L * Real.cosh (CT * L ^ (1 / 3 : ℝ))) =
        (2 * C * L * Real.cosh (CT * L ^ (1 / 3 : ℝ))) * a := by ring
    rw [hnum_eq, Real.log_mul (by positivity : (2 * C * L *
      Real.cosh (CT * L ^ (1 / 3 : ℝ))) ≠ 0) hapos.ne']
    ring
  -- bound the log of the non-exponential numerator
  have hlog_num :
      Real.log (2 * C * L * Real.cosh (CT * L ^ (1 / 3 : ℝ))) ≤
        K * L ^ (1 / 3 : ℝ) := by
    have hlog_prod :
        Real.log (2 * C * L * Real.cosh (CT * L ^ (1 / 3 : ℝ))) =
          Real.log (2 * C) + Real.log L +
            Real.log (Real.cosh (CT * L ^ (1 / 3 : ℝ))) := by
      rw [Real.log_mul (by positivity : (2 * C * L) ≠ 0) hcoshpos.ne',
        Real.log_mul (by positivity : (2 * C) ≠ 0) hLpos.ne']
    rw [hlog_prod]
    have hcosh := trkF3_log_cosh_le (x := CT * L ^ (1 / 3 : ℝ))
      (mul_nonneg hCT.le (Real.rpow_nonneg hLpos.le _))
    have hlogL := trkF3_log_L_le L hL1
    have hcube1 : 1 ≤ L ^ (1 / 3 : ℝ) := by
      calc (1 : ℝ) = (1 : ℝ) ^ (1 / 3 : ℝ) := by norm_num
        _ ≤ L ^ (1 / 3 : ℝ) := Real.rpow_le_rpow zero_le_one hL1 (by norm_num)
    have hlog2C : Real.log (2 * C) ≤ max (Real.log (2 * C)) 0 := le_max_left _ _
    have hmax0 : 0 ≤ max (Real.log (2 * C)) 0 := le_max_right _ _
    have hmax_le : max (Real.log (2 * C)) 0 ≤ max (Real.log (2 * C)) 0 * L ^ (1 / 3 : ℝ) := by
      calc max (Real.log (2 * C)) 0 = max (Real.log (2 * C)) 0 * 1 := (mul_one _).symm
        _ ≤ max (Real.log (2 * C)) 0 * L ^ (1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hcube1 hmax0
    dsimp [K]
    nlinarith
  -- combine: the log of the left side is at most `-10 log N`
  have hlog_left :
      Real.log ((N : ℝ) *
          (2 * (C * a * L * Real.cosh (CT * L ^ (1 / 3 : ℝ))) /
              trkF1_B (K + 12) N) ^ r) ≤
        Real.log ((N : ℝ) ^ (-(10 : ℝ))) := by
    rw [Real.log_mul hNpos.ne' (Real.rpow_pos_of_pos hratio_pos r).ne',
      Real.log_rpow hratio_pos, Real.log_rpow hNpos]
    have hlog_ratio' :
        Real.log (2 * (C * a * L * Real.cosh (CT * L ^ (1 / 3 : ℝ))) /
            trkF1_B (K + 12) N) =
          Real.log (2 * C * L * Real.cosh (CT * L ^ (1 / 3 : ℝ))) -
            (K + 12) * L ^ (1 / 3 : ℝ) := hlog_ratio
    rw [hlog_ratio']
    -- `r * (K + 12) * L^{1/3} = (K + 12) * L`
    have hrL : r * L ^ (1 / 3 : ℝ) = L := by
      rw [← hLr]
      rw [← Real.rpow_add hLpos]
      norm_num
    have hlogN_le : Real.log (N : ℝ) ≤ L := by
      have hlogN : Real.log (N : ℝ) ≤ Real.log (Real.exp 1 + (N : ℝ)) := by
        apply Real.log_le_log hNpos
        have : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
        linarith
      exact hlogN
    have hmul_bound :
        r * Real.log (2 * C * L * Real.cosh (CT * L ^ (1 / 3 : ℝ))) ≤
          K * (r * L ^ (1 / 3 : ℝ)) := by
      calc r * Real.log (2 * C * L * Real.cosh (CT * L ^ (1 / 3 : ℝ)))
          ≤ r * (K * L ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_num hLrpos.le
        _ = K * (r * L ^ (1 / 3 : ℝ)) := by ring
    rw [hrL] at hmul_bound
    -- finish the scalar inequality
    have hexpand : r * (Real.log (2 * C * L * Real.cosh (CT * L ^ (1 / 3 : ℝ))) -
        (K + 12) * L ^ (1 / 3 : ℝ)) =
        r * Real.log (2 * C * L * Real.cosh (CT * L ^ (1 / 3 : ℝ))) -
          (K + 12) * L := by
      rw [mul_sub]
      congr 1
      calc r * ((K + 12) * L ^ (1 / 3 : ℝ)) = (K + 12) * (r * L ^ (1 / 3 : ℝ)) := by ring
        _ = (K + 12) * L := by rw [hrL]
    rw [hexpand]
    have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    nlinarith [hmul_bound, hlogN_le, hlogN_nonneg]
  have hend := (Real.log_le_log_iff
    (mul_pos hNpos (Real.rpow_pos_of_pos hratio_pos r))
    (Real.rpow_pos_of_pos hNpos _)).mp hlog_left
  simpa [a, L, r, hsqrt] using hend

/-- ENNReal form of the iterated survival bound: the pointwise `C_r` bound implies
`N * (2 C_r(t) / B)^r ≤ N^{-10}`. -/
theorem trkF3_surv_bound_of_Cr {C CT : ℝ} (hC : 0 < C) (hCT : 0 < CT) :
    ∃ b : ℝ, 0 < b ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ (Cr : ℝ≥0∞),
        Cr ≤ ENNReal.ofReal (C * trkF1_a N * trkF1_L N *
          Real.cosh (CT * Real.sqrt (trkF3_r N))) →
        (N : ℝ≥0∞) *
            (2 * Cr / ENNReal.ofReal (trkF1_B b N)) ^ (trkF3_r N) ≤
          ENNReal.ofReal ((N : ℝ) ^ (-(10 : ℝ))) := by
  obtain ⟨b, hbpos, hreal⟩ := trkF3_surv_bound_real hC hCT
  refine ⟨b, hbpos, ?_⟩
  intro N hN Cr hCr
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hLpos : 0 < trkF1_L N := lt_of_lt_of_le zero_lt_one (trkF3_L_ge_one N)
  have hapos : 0 < trkF1_a N := trkF3_a_pos N hN
  let X : ℝ := C * trkF1_a N * trkF1_L N *
    Real.cosh (CT * Real.sqrt (trkF3_r N))
  have hXpos : 0 < X := by
    dsimp [X]
    have hcosh : 0 < Real.cosh (CT * Real.sqrt (trkF3_r N)) := Real.cosh_pos _
    positivity
  have hBpos : 0 < trkF1_B b N := by
    unfold trkF1_B
    positivity
  have h2X : 2 * Cr ≤ ENNReal.ofReal (2 * X) := by
    calc 2 * Cr ≤ 2 * ENNReal.ofReal X := by
          gcongr
      _ = ENNReal.ofReal (2 * X) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
  have hdiv : 2 * Cr / ENNReal.ofReal (trkF1_B b N) ≤
      ENNReal.ofReal (2 * X / trkF1_B b N) := by
    calc 2 * Cr / ENNReal.ofReal (trkF1_B b N)
        ≤ ENNReal.ofReal (2 * X) / ENNReal.ofReal (trkF1_B b N) := by
          exact ENNReal.div_le_div_right h2X _
      _ = ENNReal.ofReal (2 * X / trkF1_B b N) := by
          rw [ENNReal.ofReal_div_of_pos hBpos]
  have hdivpos : 0 < 2 * X / trkF1_B b N := div_pos (by positivity) hBpos
  have hr : 0 < trkF3_r N := by
    unfold trkF3_r
    exact Real.rpow_pos_of_pos hLpos _
  have hrpow := ENNReal.rpow_le_rpow hdiv hr.le
  have hofrpow : (ENNReal.ofReal (2 * X / trkF1_B b N)) ^ (trkF3_r N) =
      ENNReal.ofReal ((2 * X / trkF1_B b N) ^ (trkF3_r N)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hdivpos.le hr.le]
  have hNmul : (N : ℝ≥0∞) * (2 * Cr / ENNReal.ofReal (trkF1_B b N)) ^ (trkF3_r N) ≤
      ENNReal.ofReal ((N : ℝ) * (2 * X / trkF1_B b N) ^ (trkF3_r N)) := by
    calc (N : ℝ≥0∞) * (2 * Cr / ENNReal.ofReal (trkF1_B b N)) ^ (trkF3_r N)
        ≤ (N : ℝ≥0∞) * ENNReal.ofReal ((2 * X / trkF1_B b N) ^ (trkF3_r N)) := by
          rw [← hofrpow]
          gcongr
      _ = ENNReal.ofReal ((N : ℝ) * (2 * X / trkF1_B b N) ^ (trkF3_r N)) := by
          rw [← ENNReal.ofReal_natCast N,
            ENNReal.ofReal_mul (Nat.cast_nonneg N)]
  have hreal' : (N : ℝ) * (2 * X / trkF1_B b N) ^ (trkF3_r N) ≤
      (N : ℝ) ^ (-(10 : ℝ)) := by
    simpa [X] using hreal N hN
  exact hNmul.trans (ENNReal.ofReal_le_ofReal hreal')

end VPFPChaos.Tracking.F3
