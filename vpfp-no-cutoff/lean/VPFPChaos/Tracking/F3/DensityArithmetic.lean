module

public import VPFPChaos.Tracking.Interface.H4
public import VPFPChaos.Tracking.F3.Modulus
public import VPFPChaos.Tracking.F3.DensityBound
public import VPFPChaos.Tracking.F3.DensityProbability
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Block F3: explicit `j` and exponential density-failure bound

This file supplies the arithmetic/combinatorial closure of the F3 density-failure
estimate (`VPFP-tracking.tex` L404--412): with
`j = ceil (c_0 L^2)` where `c_0 = exp 100 * (C + 1)^20`, `q = trkH4_q N`, and
`a = trkF1_a N`, the union bound `choose n j` times the prescribed-label probability
`C^{j+1} a^{3 j / q'}` is at most `exp (-c_0 L^2)`.  Combined with
`trkF3_densityBad_measure_le`, this reduces the density-failure clause of `trkF3All`
(with the explicit threshold `M * (c_0 + 1)`) to the prescribed-label probability bound.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F3

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal BigOperators

/-- The explicit parameter `c_0` used for the density-failure threshold. -/
noncomputable def trkF3_dens_c0 (Cpres : ℝ) : ℝ :=
  Real.exp 100 * (Cpres + 1) ^ 20

/-- Elementary binomial bound `choose n j ≤ (e n / j)^j`. -/
lemma trkF3_choose_le_exp {n j : ℕ} (hj : 0 < j) :
    (Nat.choose n j : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (j : ℝ)) ^ j := by
  have hjreal : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hchoose : (Nat.choose n j : ℝ) ≤ ((n : ℝ) ^ j) / (j.factorial : ℝ) :=
    Nat.choose_le_pow_div (α := ℝ) j n
  have hfact : ((j : ℝ) / Real.exp 1) ^ j ≤ (j.factorial : ℝ) := by
    have h := Stirling.le_factorial_stirling j
    have hsqrt : 1 ≤ Real.sqrt (2 * Real.pi * (j : ℝ)) := by
      rw [← Real.sqrt_one]
      apply Real.sqrt_le_sqrt
      have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by omega))
      nlinarith
    have hnn : 0 ≤ (j : ℝ) / Real.exp 1 := by positivity
    calc ((j : ℝ) / Real.exp 1) ^ j
        = 1 * (((j : ℝ) / Real.exp 1) ^ j) := (one_mul _).symm
      _ ≤ Real.sqrt (2 * Real.pi * (j : ℝ)) * (((j : ℝ) / Real.exp 1) ^ j) :=
          mul_le_mul_of_nonneg_right hsqrt (pow_nonneg hnn j)
      _ ≤ (j.factorial : ℝ) := h
  have hfact_pos : 0 < ((j : ℝ) / Real.exp 1) ^ j := by positivity
  have hnn : (0 : ℝ) ≤ (n : ℝ) ^ j := by positivity
  calc (Nat.choose n j : ℝ) ≤ ((n : ℝ) ^ j) / (j.factorial : ℝ) := hchoose
    _ ≤ ((n : ℝ) ^ j) / (((j : ℝ) / Real.exp 1) ^ j) :=
        div_le_div_of_nonneg_left hnn hfact_pos hfact
    _ = ((n : ℝ) / ((j : ℝ) / Real.exp 1)) ^ j := (div_pow _ _ _).symm
    _ = (Real.exp 1 * (n : ℝ) / (j : ℝ)) ^ j := by
        congr 1
        field_simp [Real.exp_ne_zero, hjreal.ne']

set_option maxHeartbeats 800000 in
/-- The real arithmetic closure of the F3 density-failure estimate. -/
theorem trkF3_density_arith
    {N n j : ℕ} {Cpres : ℝ} (hN : 2 ≤ N) (hn : n ≤ N) (hCpres : 1 ≤ Cpres)
    (hj0 : 0 < j)
    (hj_ge_raw : trkF3_dens_c0 Cpres * (trkF1_L N) ^ 2 ≤ (j : ℝ)) :
    (Nat.choose n j : ℝ) *
      (Cpres ^ (j + 1) *
        (trkF1_a N) ^ (3 * (j : ℝ) / ((trkH4_q N : ℝ) / ((trkH4_q N : ℝ) - 1))))
      ≤ Real.exp (-(trkF3_dens_c0 Cpres) * (trkF1_L N) ^ 2) := by
  let L : ℝ := trkF1_L N
  let q : ℝ := (trkH4_q N : ℝ)
  let c0 : ℝ := trkF3_dens_c0 Cpres
  have hj_ge : c0 * L ^ 2 ≤ (j : ℝ) := by simpa [c0, L] using hj_ge_raw
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hLgt : 1 < L := by
    dsimp [L, trkF1_L]
    have hpos : 0 < Real.exp 1 + (N : ℝ) := by positivity
    have hlt : Real.exp 1 < Real.exp 1 + (N : ℝ) := by
      have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      linarith
    have h := Real.log_lt_log (Real.exp_pos 1) hlt
    rwa [Real.log_exp] at h
  have hL1 : 1 ≤ L := hLgt.le
  have hLpos : 0 < L := by linarith
  have hlogN : Real.log (N : ℝ) ≤ L := by
    have h1 : (N : ℝ) ≤ Real.exp 1 + (N : ℝ) := by linarith [Real.exp_pos 1]
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < N)) h1
    simpa [L, trkF1_L] using hlog
  have hq_ge : L ≤ q := by
    dsimp [q]
    exact Nat.le_ceil L
  have hq_lt : q < L + 1 := by
    dsimp [q]
    exact Nat.ceil_lt_add_one hLpos.le
  have hq2 : 2 ≤ q := by
    have hqnat : 1 < trkH4_q N := by
      have : (1 : ℝ) < (trkH4_q N : ℝ) := by
        dsimp [q] at hq_ge ⊢
        linarith
      exact_mod_cast this
    have : 2 ≤ trkH4_q N := by omega
    change (2 : ℝ) ≤ (trkH4_q N : ℝ)
    exact_mod_cast this
  have hq1pos : 0 < q - 1 := by linarith
  have hqpos : 0 < q := by linarith
  let q' : ℝ := q / (q - 1)
  have hq'pos : 0 < q' := div_pos hqpos hq1pos
  have hinv_q' : 1 / q' = (q - 1) / q := by
    dsimp [q']
    field_simp [hq1pos.ne', hqpos.ne']
  have hc0pos : 0 < c0 := by
    dsimp [c0, trkF3_dens_c0]
    positivity
  have hc0_ge : 1 ≤ c0 := by
    dsimp [c0, trkF3_dens_c0]
    have h1 : 1 ≤ Real.exp 100 := by
      rw [Real.one_le_exp_iff]; norm_num
    have h2 : 1 ≤ (Cpres + 1) ^ 20 := by
      have : (1 : ℝ) ≤ Cpres + 1 := by linarith
      simpa using pow_le_pow_left₀ zero_le_one this 20
    nlinarith [Real.exp_pos 100]
  have hlogc0_ge : 4 + Real.log Cpres ≤ Real.log c0 := by
    have hCpos : 0 < Cpres := by linarith
    have harg : 0 < Cpres + 1 := by linarith
    have hlog : Real.log c0 = 100 + 20 * Real.log (Cpres + 1) := by
      dsimp [c0, trkF3_dens_c0]
      rw [Real.log_mul (Real.exp_ne_zero 100) (pow_ne_zero 20 harg.ne'),
        Real.log_pow, Real.log_exp]
      ring
    rw [hlog]
    have hlog_le : Real.log Cpres ≤ Real.log (Cpres + 1) :=
      Real.log_le_log hCpos (by linarith)
    have hlogC_nonneg : 0 ≤ Real.log Cpres := Real.log_nonneg hCpres
    nlinarith
  have ha_pos : 0 < trkF1_a N := by
    dsimp [trkF1_a]
    exact Real.rpow_pos_of_pos (div_pos (pow_pos hLpos 2) hNpos) _
  have ha3 : (trkF1_a N) ^ 3 = L ^ 2 / (N : ℝ) := by
    dsimp [L]
    exact trkF3_a_cube_eq N (by omega)
  by_cases hjn : j ≤ n
  · have hchoose_pos : (0 : ℝ) < (Nat.choose n j : ℝ) := by
      exact_mod_cast Nat.choose_pos hjn
    have hCpos : 0 < Cpres := by linarith
    have hCpow_pos : 0 < Cpres ^ (j + 1) := pow_pos hCpos _
    have hap_pos : 0 < (trkF1_a N) ^ (3 * (j : ℝ) / q') :=
      Real.rpow_pos_of_pos ha_pos _
    have hLhs_pos : 0 < (Nat.choose n j : ℝ) *
        (Cpres ^ (j + 1) * (trkF1_a N) ^ (3 * (j : ℝ) / q')) :=
      mul_pos hchoose_pos (mul_pos hCpow_pos hap_pos)
    have hlog_a : Real.log (trkF1_a N) = (2 * Real.log L - Real.log (N : ℝ)) / 3 := by
      have h := congrArg Real.log ha3
      rw [Real.log_pow, Real.log_div (by positivity : L ^ 2 ≠ 0) hNpos.ne',
        Real.log_pow] at h
      norm_num at h ⊢
      linarith
    have hlog_choose : Real.log (Nat.choose n j : ℝ) ≤
        (j : ℝ) * (1 + Real.log (N : ℝ) - Real.log (j : ℝ)) := by
      have hch := trkF3_choose_le_exp (n := n) (j := j) hj0
      have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj0
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hXpos : 0 < Real.exp 1 * (n : ℝ) / (j : ℝ) := by positivity
      have hlog := Real.log_le_log hchoose_pos hch
      rw [Real.log_pow, Real.log_div (by positivity) hjpos.ne',
        Real.log_mul (Real.exp_ne_zero 1) hnpos.ne', Real.log_exp] at hlog
      have hlogn : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log hnpos (by exact_mod_cast hn)
      have hjnonneg : (0 : ℝ) ≤ (j : ℝ) := hjpos.le
      nlinarith
    have hlog_lhs : Real.log ((Nat.choose n j : ℝ) *
        (Cpres ^ (j + 1) * (trkF1_a N) ^ (3 * (j : ℝ) / q'))) =
        Real.log (Nat.choose n j : ℝ) + ((j : ℝ) + 1) * Real.log Cpres +
          ((j : ℝ) / q') * (2 * Real.log L - Real.log (N : ℝ)) := by
      rw [Real.log_mul hchoose_pos.ne' (mul_pos hCpow_pos hap_pos).ne',
        Real.log_mul hCpow_pos.ne' hap_pos.ne', Real.log_pow, Real.log_rpow ha_pos,
        hlog_a]
      have hdiv : 3 * (j : ℝ) / q' * ((2 * Real.log L - Real.log (N : ℝ)) / 3) =
          ((j : ℝ) / q') * (2 * Real.log L - Real.log (N : ℝ)) := by
        field_simp [hq'pos.ne']
      rw [hdiv]
      push_cast
      ring
    have hlog_bound : Real.log (Nat.choose n j : ℝ) + ((j : ℝ) + 1) * Real.log Cpres +
          ((j : ℝ) / q') * (2 * Real.log L - Real.log (N : ℝ)) ≤
        -(c0 * L ^ 2) := by
      have h1 : Real.log (Nat.choose n j : ℝ) ≤
          (j : ℝ) * (1 + Real.log (N : ℝ) - Real.log (j : ℝ)) := hlog_choose
      have hqinv_le1 : 1 / q' ≤ 1 := by
        rw [hinv_q']
        rw [div_le_one hqpos]
        linarith
      have hqinv_nonneg : 0 ≤ 1 / q' := by positivity
      have hlogL_nonneg : 0 ≤ Real.log L := Real.log_nonneg hL1
      have hterm : ((j : ℝ) / q') * (2 * Real.log L - Real.log (N : ℝ)) ≤
          (j : ℝ) * (2 * Real.log L) - ((j : ℝ) / q') * Real.log (N : ℝ) := by
        have : ((j : ℝ) / q') * (2 * Real.log L) ≤ (j : ℝ) * (2 * Real.log L) := by
          have hjnn : (0 : ℝ) ≤ (j : ℝ) := by positivity
          have hcoef : (j : ℝ) / q' ≤ (j : ℝ) := by
            calc (j : ℝ) / q' = (j : ℝ) * (1 / q') := by ring
              _ ≤ (j : ℝ) * 1 := mul_le_mul_of_nonneg_left hqinv_le1 hjnn
              _ = (j : ℝ) := mul_one _
          exact mul_le_mul_of_nonneg_right hcoef (by positivity)
        nlinarith [this, Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast (by omega : 1 ≤ N))]
      have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := by
        exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
      have hcancel : (j : ℝ) * Real.log (N : ℝ) - ((j : ℝ) / q') * Real.log (N : ℝ) ≤
          (j : ℝ) := by
        have hone : (j : ℝ) - (j : ℝ) / q' = (j : ℝ) / q := by
          have h1q : 1 - 1 / q' = 1 / q := by
            rw [hinv_q']
            field_simp [hqpos.ne']
            ring
          calc (j : ℝ) - (j : ℝ) / q' = (j : ℝ) * (1 - 1 / q') := by ring
            _ = (j : ℝ) * (1 / q) := by rw [h1q]
            _ = (j : ℝ) / q := by ring
        have hnonneg : 0 ≤ (j : ℝ) - (j : ℝ) / q' := by
          rw [hone]; positivity [show 0 ≤ (j : ℝ) by positivity]
        have hmul := mul_le_mul_of_nonneg_left hlogN hnonneg
        calc (j : ℝ) * Real.log (N : ℝ) - ((j : ℝ) / q') * Real.log (N : ℝ)
            = ((j : ℝ) - (j : ℝ) / q') * Real.log (N : ℝ) := by ring
          _ ≤ ((j : ℝ) - (j : ℝ) / q') * L :=
              mul_le_mul_of_nonneg_left hlogN hnonneg
          _ = ((j : ℝ) / q) * L := by rw [hone]
          _ ≤ (j : ℝ) := by
              have hLq : L / q ≤ 1 := by
                rw [div_le_one hqpos]; linarith
              calc ((j : ℝ) / q) * L = (j : ℝ) * (L / q) := by ring
                _ ≤ (j : ℝ) * 1 := mul_le_mul_of_nonneg_left hLq (by positivity)
                _ = (j : ℝ) := mul_one _
      have hlogj : Real.log c0 + 2 * Real.log L ≤ Real.log (j : ℝ) := by
        have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj0
        have hc0L : 0 < c0 * L ^ 2 := mul_pos hc0pos (pow_pos hLpos 2)
        have hle : c0 * L ^ 2 ≤ (j : ℝ) := hj_ge
        have := Real.log_le_log hc0L hle
        rw [Real.log_mul hc0pos.ne' (pow_ne_zero 2 hLpos.ne'), Real.log_pow] at this
        norm_num at this ⊢
        linarith
      have hjlog : c0 * L ^ 2 * (Real.log c0 + 2 * Real.log L) ≤
          (j : ℝ) * Real.log (j : ℝ) := by
        have h1 : c0 * L ^ 2 ≤ (j : ℝ) := hj_ge
        have h2 : 0 ≤ Real.log c0 + 2 * Real.log L := by
          have := hlogc0_ge
          have : 0 ≤ Real.log Cpres := Real.log_nonneg (by linarith)
          linarith
        calc c0 * L ^ 2 * (Real.log c0 + 2 * Real.log L)
            ≤ (j : ℝ) * (Real.log c0 + 2 * Real.log L) :=
              mul_le_mul_of_nonneg_right h1 h2
          _ ≤ (j : ℝ) * Real.log (j : ℝ) :=
              mul_le_mul_of_nonneg_left hlogj (by positivity)
      have hlogC_nonneg : 0 ≤ Real.log Cpres := Real.log_nonneg (by linarith)
      have hj_c0 : c0 ≤ (j : ℝ) := by
        have h1 : 1 ≤ L ^ 2 := by nlinarith [hL1, hLpos]
        calc c0 = c0 * 1 := (mul_one _).symm
          _ ≤ c0 * L ^ 2 := mul_le_mul_of_nonneg_left h1 hc0pos.le
          _ ≤ (j : ℝ) := hj_ge
      have hj_logC : Real.log Cpres ≤ (j : ℝ) := by
        have hlog_le : Real.log Cpres ≤ Cpres := by
          have := Real.log_le_sub_one_of_pos (by linarith : 0 < Cpres)
          linarith
        have hCp1 : Cpres ≤ c0 := by
          dsimp [c0, trkF3_dens_c0]
          have h1 : 1 ≤ Real.exp 100 := by
            rw [Real.one_le_exp_iff]; norm_num
          have h2 : Cpres ≤ (Cpres + 1) ^ 20 := by
            have hbase : 1 ≤ Cpres + 1 := by linarith
            have hle : Cpres + 1 ≤ (Cpres + 1) ^ 20 := by
              simpa using pow_le_pow_right₀ hbase (by norm_num : 1 ≤ 20)
            linarith
          nlinarith [Real.exp_pos 100]
        linarith
      -- combine all estimates
      have hcomb : Real.log (Nat.choose n j : ℝ) + ((j : ℝ) + 1) * Real.log Cpres +
            ((j : ℝ) / q') * (2 * Real.log L - Real.log (N : ℝ)) ≤
          (j : ℝ) * (1 + Real.log (N : ℝ) - Real.log (j : ℝ)) +
            ((j : ℝ) + 1) * Real.log Cpres +
            ((j : ℝ) * (2 * Real.log L) - ((j : ℝ) / q') * Real.log (N : ℝ)) := by
        linarith
      have hstep1 : (j : ℝ) * (1 + Real.log (N : ℝ) - Real.log (j : ℝ)) +
            ((j : ℝ) + 1) * Real.log Cpres +
            ((j : ℝ) * (2 * Real.log L) - ((j : ℝ) / q') * Real.log (N : ℝ)) =
          (j : ℝ) + (2 * (j : ℝ) * Real.log L) + ((j : ℝ) + 1) * Real.log Cpres -
            ((j : ℝ) * Real.log (j : ℝ)) +
            ((j : ℝ) * Real.log (N : ℝ) - ((j : ℝ) / q') * Real.log (N : ℝ)) := by ring
      have hlogj'' : (j : ℝ) * Real.log c0 + 2 * (j : ℝ) * Real.log L ≤
          (j : ℝ) * Real.log (j : ℝ) := by
        have hjnn : (0 : ℝ) ≤ (j : ℝ) := by positivity
        have h := mul_le_mul_of_nonneg_left hlogj hjnn
        nlinarith [h]
      calc Real.log (Nat.choose n j : ℝ) + ((j : ℝ) + 1) * Real.log Cpres +
            ((j : ℝ) / q') * (2 * Real.log L - Real.log (N : ℝ))
          ≤ (j : ℝ) * (1 + Real.log (N : ℝ) - Real.log (j : ℝ)) +
              ((j : ℝ) + 1) * Real.log Cpres +
              ((j : ℝ) * (2 * Real.log L) - ((j : ℝ) / q') * Real.log (N : ℝ)) := hcomb
        _ = (j : ℝ) + (2 * (j : ℝ) * Real.log L) + ((j : ℝ) + 1) * Real.log Cpres -
              ((j : ℝ) * Real.log (j : ℝ)) +
              ((j : ℝ) * Real.log (N : ℝ) - ((j : ℝ) / q') * Real.log (N : ℝ)) := hstep1
        _ ≤ (j : ℝ) + (2 * (j : ℝ) * Real.log L) + ((j : ℝ) + 1) * Real.log Cpres -
              ((j : ℝ) * Real.log (j : ℝ)) + (j : ℝ) := by linarith [hcancel]
        _ = (j : ℝ) * (2 + Real.log Cpres - Real.log c0) + Real.log Cpres +
              ((j : ℝ) * Real.log c0 + 2 * (j : ℝ) * Real.log L -
                (j : ℝ) * Real.log (j : ℝ)) := by ring
        _ ≤ (j : ℝ) * (2 + Real.log Cpres - Real.log c0) + Real.log Cpres := by
            linarith [hlogj'']
        _ ≤ -2 * (j : ℝ) + Real.log Cpres := by
            have hcoef : 2 + Real.log Cpres - Real.log c0 ≤ -2 := by linarith
            have hmul := mul_le_mul_of_nonneg_left hcoef (by positivity : (0 : ℝ) ≤ (j : ℝ))
            linarith
        _ ≤ -(j : ℝ) := by linarith [hj_logC]
        _ ≤ -(c0 * L ^ 2) := by linarith [hj_ge]
    have hgoal : (Nat.choose n j : ℝ) *
        (Cpres ^ (j + 1) * (trkF1_a N) ^ (3 * (j : ℝ) / q')) ≤
        Real.exp (-(c0 * L ^ 2)) := by
      rw [← Real.log_le_log_iff hLhs_pos (Real.exp_pos _), hlog_lhs, Real.log_exp]
      exact hlog_bound
    simpa [c0, L, q', q] using hgoal
  · have hzero : Nat.choose n j = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hjn)
    simp only [hzero, Nat.cast_zero, zero_mul]
    exact le_of_lt (Real.exp_pos _)

set_option maxHeartbeats 800000 in
/-- **Exponential density-failure bound from prescribed-label cluster bounds**, with
explicit `j = ceil (c_0 L^2)` and threshold `M (c_0 + 1)`. -/
theorem trkF3_densityBad_exp_bound
    {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ) {M : ℝ} (hM : 0 < M)
    (hMb : ∀ y : Pos, |φ y| ≤ M)
    {T C0 m κ ν b M0 : ℝ} {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {E : ℝ → Pos → Pos} {G : trkF2_FlowMap} {N n : ℕ}
    {Z : Config n × Noise n → ℝ → Config n} (hN : 2 ≤ N) (hn : n ≤ N)
    {s t : ℝ} {Cpres : ℝ} (hCpres : 1 ≤ Cpres)
    (hS : ∀ S' : Finset (Fin n),
      S'.card = Nat.ceil (trkF3_dens_c0 Cpres * (trkF1_L N) ^ 2) →
      ((sampleLaw n fIn W).prod (Measure.pi fun _ : Fin n => W))
        {q' : (Config n × Noise n) × (Fin n → C(ℝ≥0, Pos)) |
          s < trkF1_tau φ m N b M0 T E (Z q'.1) ∧
          ∀ i ∈ S', ∀ k ∈ S',
            ‖trkF3_prodFresh G Z q' s t i - trkF3_prodFresh G Z q' s t k‖ ≤ trkF1_a N} ≤
        ENNReal.ofReal (Cpres ^ (S'.card + 1) *
          (trkF1_a N) ^ (3 * (S'.card : ℝ) /
            ((trkH4_q N : ℝ) / ((trkH4_q N : ℝ) - 1))))) :
    ((sampleLaw n fIn W).prod (Measure.pi fun _ : Fin n => W))
      {q' : (Config n × Noise n) × (Fin n → C(ℝ≥0, Pos)) |
        s < trkF1_tau φ m N b M0 T E (Z q'.1) ∧
        trkF3_densityBad φ (trkF1_a N) N (M * (trkF3_dens_c0 Cpres + 1)) G
          (Z q'.1) s t q'.2}
      ≤ ENNReal.ofReal (Real.exp (-(trkF3_dens_c0 Cpres) * (trkF1_L N) ^ 2)) := by
  classical
  let c0 : ℝ := trkF3_dens_c0 Cpres
  let j : ℕ := Nat.ceil (c0 * (trkF1_L N) ^ 2)
  have hc0pos : 0 < c0 := by
    dsimp [c0, trkF3_dens_c0]; positivity
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hLgt : 1 < trkF1_L N := by
    rw [trkF1_L]
    have hpos : 0 < Real.exp 1 + (N : ℝ) := by positivity
    have hlt : Real.exp 1 < Real.exp 1 + (N : ℝ) := by
      have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      linarith
    have h := Real.log_lt_log (Real.exp_pos 1) hlt
    rwa [Real.log_exp] at h
  have hLpos : 0 < trkF1_L N := lt_trans zero_lt_one hLgt
  have hj0 : 0 < j := by
    dsimp [j]
    exact Nat.ceil_pos.mpr (mul_pos hc0pos (pow_pos hLpos 2))
  have hj_ge : c0 * (trkF1_L N) ^ 2 ≤ (j : ℝ) := by
    dsimp [j]; exact Nat.le_ceil _
  have ha3 : (trkF1_a N) ^ 3 = (trkF1_L N) ^ 2 / (N : ℝ) :=
    trkF3_a_cube_eq N (by omega)
  -- The threshold compatibility `j ≤ (M (c0 + 1)) N a^3 / M`.
  have hL1 : (1 : ℝ) ≤ trkF1_L N := hLgt.le
  have hLsq1 : (1 : ℝ) ≤ (trkF1_L N) ^ 2 := by nlinarith
  have hj_le : (j : ℝ) ≤ c0 * (trkF1_L N) ^ 2 + 1 := by
    dsimp [j]
    exact le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hj_thr : (j : ℝ) ≤
      (M * (c0 + 1)) * (N : ℝ) * (trkF1_a N) ^ 3 / M := by
    rw [ha3]
    field_simp [hNpos.ne', hM.ne']
    nlinarith
  have hCthr : 0 < M * (c0 + 1) := by positivity
  have ha_pos' : 0 < trkF1_a N := by
    dsimp [trkF1_a]
    exact Real.rpow_pos_of_pos (div_pos (pow_pos hLpos 2) hNpos) _
  have hS' : ∀ S' : Finset (Fin n), S'.card = j →
      ((sampleLaw n fIn W).prod (Measure.pi fun _ : Fin n => W))
        {q' : (Config n × Noise n) × (Fin n → C(ℝ≥0, Pos)) |
          s < trkF1_tau φ m N b M0 T E (Z q'.1) ∧
          ∀ i ∈ S', ∀ k ∈ S',
            ‖trkF3_prodFresh G Z q' s t i - trkF3_prodFresh G Z q' s t k‖ ≤ trkF1_a N} ≤
        ENNReal.ofReal (Cpres ^ (j + 1) *
          (trkF1_a N) ^ (3 * (j : ℝ) /
            ((trkH4_q N : ℝ) / ((trkH4_q N : ℝ) - 1)))) := by
    intro S' hcard
    have hres := hS S' (by simpa [j, c0] using hcard)
    simpa [hcard] using hres
  have hmeas := trkF3_densityBad_measure_le
    (φ := φ) (M := M) (a := trkF1_a N)
    (T := T) (C0 := C0) (m := m) (κ := κ) (ν := ν) (b := b) (M0 := M0)
    (fIn := fIn) (W := W) (E := E) (G := G) (Z := Z)
    hφ hM hMb ha_pos' (by omega : 1 ≤ N) hn
    (C := M * (c0 + 1)) hCthr (s := s) (t := t) (j := j)
    (q := ENNReal.ofReal (Cpres ^ (j + 1) *
      (trkF1_a N) ^ (3 * (j : ℝ) /
        ((trkH4_q N : ℝ) / ((trkH4_q N : ℝ) - 1)))))
    hj_thr hS'
  refine hmeas.trans ?_
  have harith := trkF3_density_arith (N := N) (n := n) (j := j) (Cpres := Cpres)
    hN hn hCpres hj0 hj_ge
  have hchoose_nonneg : (0 : ℝ) ≤ (Nat.choose n j : ℝ) := Nat.cast_nonneg _
  have hpow_nonneg : 0 ≤ Cpres ^ (j + 1) *
      (trkF1_a N) ^ (3 * (j : ℝ) /
        ((trkH4_q N : ℝ) / ((trkH4_q N : ℝ) - 1))) := by
    have hCpos : 0 < Cpres := by linarith
    have ha : 0 < trkF1_a N := by
      dsimp [trkF1_a]
      exact Real.rpow_pos_of_pos (div_pos (pow_pos hLpos 2) hNpos) _
    positivity
  have hENN : (Nat.choose n j : ℝ≥0∞) *
      ENNReal.ofReal (Cpres ^ (j + 1) *
        (trkF1_a N) ^ (3 * (j : ℝ) /
          ((trkH4_q N : ℝ) / ((trkH4_q N : ℝ) - 1)))) =
      ENNReal.ofReal ((Nat.choose n j : ℝ) *
        (Cpres ^ (j + 1) *
          (trkF1_a N) ^ (3 * (j : ℝ) /
            ((trkH4_q N : ℝ) / ((trkH4_q N : ℝ) - 1))))) := by
    rw [ENNReal.ofReal_mul hchoose_nonneg, ENNReal.ofReal_natCast]
  rw [hENN]
  exact ENNReal.ofReal_le_ofReal harith

end VPFPChaos.Tracking.F3
