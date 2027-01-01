module

public import VPFPChaos.Tracking.Interface.H4
public import VPFPChaos.Tracking.Support.SupportBasic
public import VPFPChaos.Tracking.Kit.KitGeo
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# H4 coefficient smallness and the `l ≤ l_*` bound

This file proves two analytic inputs of the H4 descending comparison:

* `trkH4_smallness_uniform`: for any coefficient `b₀` and any nonnegative prefactor `E₀`
  there is `L₀ > 2 b₀ + 1` such that `InRange L₀ ν N` implies
  `q a² E₀ exp (2 b₀ L^{1/3}) / ν ≤ 1` uniformly in `N ≥ 2, ν`.  Taking `E₀ = 1`
  gives `q B² / ν ≤ 1`, and taking `b₀ = 0`, `E₀ = exp (2 l_*)` gives the
  projection smallness `q a² exp (2 l_*) / ν ≤ 1`.
* `trkH4_l_le_lstar`: if `l` solves `l' = C₁ + C₂ |α| (B+a) U` with `l(0) = log C`
  and `C₂ |α| (B+a) ∫₀ᵀ U ≤ 1`, then `l ≤ l_* = log C + C₁ T + 1` on `[0,T]`.

The smallness constant `L₀` depends on `E₀` (hence on `C₁, T` through
`l_*`), which follows the paper's order of constants; it is recorded explicitly.

Main declarations: `trkH4_smallness_uniform`, `trkH4_smallB_of_inRange`,
`trkH4_smallA_of_inRange`, `trkH4_l_le_lstar`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4

open CoulombCutoff MeasureTheory Set Filter Topology
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- `L = log (e+N)` is at least `1` for every `N : ℕ`. -/
lemma trkH4_L_ge_one (N : ℕ) : 1 ≤ trkH4_L N := by
  unfold trkH4_L
  have hle : Real.exp 1 ≤ Real.exp 1 + (N : ℝ) := by
    have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  have hlog := Real.log_le_log (Real.exp_pos 1) hle
  rwa [Real.log_exp] at hlog

/-- The cube-root scale `L^{1/3}` is at least `1`. -/
lemma trkH4_L_cuberoot_ge_one (N : ℕ) :
    1 ≤ (trkH4_L N) ^ (1 / 3 : ℝ) := by
  have hL := trkH4_L_ge_one N
  calc (1 : ℝ) = (1 : ℝ) ^ (1 / 3 : ℝ) := by norm_num
    _ ≤ (trkH4_L N) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow zero_le_one hL (by norm_num)

/-- **H4 uniform smallness from `InRange`.**  For every `b₀` and `E₀ ≥ 0` there is
`L₀ > 2 b₀ + 1` such that `InRange L₀ ν N` and `N ≥ 2` imply
`q a² E₀ exp (2 b₀ L^{1/3}) / ν ≤ 1`. -/
theorem trkH4_smallness_uniform (b₀ E₀ : ℝ) (hE₀ : 0 ≤ E₀) :
    ∃ L₀ : ℝ, 2 * b₀ + 1 < L₀ ∧
      ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L₀ ν N →
        (trkH4_q N : ℝ) * (trkH4_a N) ^ 2 * E₀ *
            Real.exp (2 * b₀ * (trkH4_L N) ^ (1 / 3 : ℝ)) / ν ≤ 1 := by
  classical
  let F7 : ℝ := (Nat.factorial 7 : ℝ)
  have hF7pos : 0 < F7 := by
    dsimp [F7]
    exact_mod_cast Nat.factorial_pos 7
  let M : ℝ := Real.log (2 * E₀ * F7 + 1)
  have hM_nn : 0 ≤ M := by
    dsimp [M]
    apply Real.log_nonneg
    have : 0 ≤ 2 * E₀ * F7 := by positivity
    linarith
  let L0 : ℝ := max (2 * b₀ + 1) 0 + M + 3
  have hL0_gt : 2 * b₀ + 1 < L0 := by
    dsimp [L0]
    have hle : 2 * b₀ + 1 ≤ max (2 * b₀ + 1) 0 := le_max_left _ _
    linarith
  refine ⟨L0, hL0_gt, ?_⟩
  intro N ν hN hRange
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL_ge : 1 ≤ trkH4_L N := trkH4_L_ge_one N
  have hL_pos : 0 < trkH4_L N := lt_of_lt_of_le zero_lt_one hL_ge
  let L : ℝ := trkH4_L N
  let u : ℝ := L ^ (1 / 3 : ℝ)
  have hu_ge : 1 ≤ u := trkH4_L_cuberoot_ge_one N
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge
  have hL0_pos : 0 < L0 := by
    have hmax_nn : 0 ≤ max (2 * b₀ + 1) 0 := le_max_right _ _
    dsimp [L0]
    linarith
  -- `q = ceil L ≤ 2L`.
  have hq_le : (trkH4_q N : ℝ) ≤ 2 * L := by
    have hceil := Nat.ceil_lt_add_one (le_of_lt hL_pos)
    have hqlt : (trkH4_q N : ℝ) < L + 1 := by simpa [trkH4_q, L] using hceil
    linarith
  have hq_nn : 0 ≤ (trkH4_q N : ℝ) := Nat.cast_nonneg _
  -- `a² = L^{4/3} / N^{2/3}`.
  have ha_sq : (trkH4_a N) ^ 2 = L ^ (4 / 3 : ℝ) / (N : ℝ) ^ (2 / 3 : ℝ) := by
    dsimp [trkH4_a]
    change (((L ^ 2) / (N : ℝ)) ^ (1 / 3 : ℝ)) ^ 2 =
      L ^ (4 / 3 : ℝ) / (N : ℝ) ^ (2 / 3 : ℝ)
    have hL2_nn : 0 ≤ L ^ 2 := sq_nonneg L
    have hN_nn : 0 ≤ (N : ℝ) := hNpos.le
    have hbase : (((L ^ 2) / (N : ℝ)) ^ (1 / 3 : ℝ)) ^ 2 =
        ((L ^ 2) / (N : ℝ)) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast (_ ^ (1 / 3 : ℝ)) 2]
      rw [← Real.rpow_mul]
      · congr 1
        norm_num
      · exact div_nonneg hL2_nn hN_nn
    rw [hbase, Real.div_rpow hL2_nn hN_nn (2 / 3 : ℝ)]
    have hLpart : (L ^ 2) ^ (2 / 3 : ℝ) = L ^ (4 / 3 : ℝ) := by
      have hbase2 : L ^ 2 = L ^ (2 : ℝ) := (Real.rpow_natCast L 2).symm
      rw [hbase2, ← Real.rpow_mul hL_pos.le (2 : ℝ) (2 / 3 : ℝ)]
      norm_num
      rfl
    rw [hLpart]
  -- From `InRange`: `ν ≥ N^{-2/3} exp (L0 u)`, and `N^{-2/3} = 1 / N^{2/3}`.
  have hνpos : 0 < ν := by
    have hNpow_pos : 0 < (N : ℝ) ^ (-(2 / 3) : ℝ) := Real.rpow_pos_of_pos hNpos _
    have hexp_pos : 0 < Real.exp (L0 * L ^ (1 / 3 : ℝ)) := Real.exp_pos _
    have hprod : 0 < (N : ℝ) ^ (-(2 / 3) : ℝ) * Real.exp (L0 * L ^ (1 / 3 : ℝ)) :=
      mul_pos hNpow_pos hexp_pos
    exact lt_of_lt_of_le hprod hRange.1
  have hNpow_neg : (N : ℝ) ^ (-(2 / 3) : ℝ) = ((N : ℝ) ^ (2 / 3 : ℝ))⁻¹ := by
    simpa using (Real.rpow_neg hNpos.le (2 / 3 : ℝ))
  have hν_lower : ((N : ℝ) ^ (2 / 3 : ℝ))⁻¹ *
      Real.exp (L0 * u) ≤ ν := by
    have h := hRange.1
    dsimp [L, u] at h ⊢
    rwa [hNpow_neg] at h
  have hinv_ν_le : ν⁻¹ ≤ (N : ℝ) ^ (2 / 3 : ℝ) * Real.exp (-(L0 * u)) := by
    have hApos : 0 < ((N : ℝ) ^ (2 / 3 : ℝ))⁻¹ * Real.exp (L0 * u) := by positivity
    have h1 : ν⁻¹ ≤ (((N : ℝ) ^ (2 / 3 : ℝ))⁻¹ * Real.exp (L0 * u))⁻¹ := by
      exact inv_anti₀ hApos hν_lower
    have hNpow_pos : 0 < (N : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hNpos _
    have hexp_pos : 0 < Real.exp (L0 * u) := Real.exp_pos _
    calc ν⁻¹ ≤ (((N : ℝ) ^ (2 / 3 : ℝ))⁻¹ * Real.exp (L0 * u))⁻¹ := h1
      _ = ((N : ℝ) ^ (2 / 3 : ℝ)) * Real.exp (-(L0 * u)) := by
          rw [mul_inv, inv_inv, ← Real.exp_neg]
  -- Put the pieces together.
  have hEexp_nn : 0 ≤ E₀ * Real.exp (2 * b₀ * u) := by positivity
  have hstep : (trkH4_q N : ℝ) * (trkH4_a N) ^ 2 * E₀ *
      Real.exp (2 * b₀ * u) / ν =
      (trkH4_q N : ℝ) * (trkH4_a N) ^ 2 * (E₀ * Real.exp (2 * b₀ * u)) * ν⁻¹ := by
    field_simp [hνpos.ne']
  have h1 : (trkH4_q N : ℝ) * (trkH4_a N) ^ 2 * (E₀ * Real.exp (2 * b₀ * u)) * ν⁻¹ ≤
      (2 * L) * (L ^ (4 / 3 : ℝ) / (N : ℝ) ^ (2 / 3 : ℝ)) *
        (E₀ * Real.exp (2 * b₀ * u)) *
        ((N : ℝ) ^ (2 / 3 : ℝ) * Real.exp (-(L0 * u))) := by
    have ha_le : (trkH4_a N) ^ 2 ≤ L ^ (4 / 3 : ℝ) / (N : ℝ) ^ (2 / 3 : ℝ) := by
      rw [ha_sq]
    have hB : (trkH4_q N : ℝ) * (trkH4_a N) ^ 2 ≤
        (2 * L) * (L ^ (4 / 3 : ℝ) / (N : ℝ) ^ (2 / 3 : ℝ)) :=
      mul_le_mul hq_le ha_le (sq_nonneg _) (by positivity)
    have hA : (trkH4_q N : ℝ) * (trkH4_a N) ^ 2 *
          (E₀ * Real.exp (2 * b₀ * u)) ≤
        (2 * L) * (L ^ (4 / 3 : ℝ) / (N : ℝ) ^ (2 / 3 : ℝ)) *
          (E₀ * Real.exp (2 * b₀ * u)) :=
      mul_le_mul_of_nonneg_right hB hEexp_nn
    exact mul_le_mul hA hinv_ν_le (inv_nonneg.mpr hνpos.le) (by positivity)
  have h2 : (2 * L) * (L ^ (4 / 3 : ℝ) / (N : ℝ) ^ (2 / 3 : ℝ)) *
        (E₀ * Real.exp (2 * b₀ * u)) *
        ((N : ℝ) ^ (2 / 3 : ℝ) * Real.exp (-(L0 * u))) =
      2 * E₀ * (L * L ^ (4 / 3 : ℝ)) *
        Real.exp (2 * b₀ * u) * Real.exp (-(L0 * u)) := by
    have hNne : (N : ℝ) ^ (2 / 3 : ℝ) ≠ 0 := by positivity
    field_simp [hNne]
  have h3 : L * L ^ (4 / 3 : ℝ) = u ^ 7 := by
    have hmul : L * L ^ (4 / 3 : ℝ) = L ^ (1 + 4 / 3 : ℝ) := by
      simpa [Real.rpow_one] using
        (Real.rpow_add hL_pos (1 : ℝ) (4 / 3 : ℝ)).symm
    have hpow : L ^ (1 + 4 / 3 : ℝ) = L ^ (7 / 3 : ℝ) := by norm_num
    have h7 : u ^ 7 = L ^ (7 / 3 : ℝ) := by
      dsimp [u]
      calc (L ^ (1 / 3 : ℝ)) ^ 7
          = (L ^ (1 / 3 : ℝ)) ^ (7 : ℝ) := (Real.rpow_natCast _ 7).symm
        _ = L ^ ((1 / 3 : ℝ) * 7) := (Real.rpow_mul hL_pos.le (1 / 3 : ℝ) 7).symm
        _ = L ^ (7 / 3 : ℝ) := by norm_num
    rw [hmul, hpow, ← h7]
  have hpow7 : u ^ 7 ≤ F7 * Real.exp u := by
    have h := Real.pow_div_factorial_le_exp u hu_pos.le 7
    have hF7ne : F7 ≠ 0 := hF7pos.ne'
    have hmul := mul_le_mul_of_nonneg_right h hF7pos.le
    rw [div_mul_cancel₀ _ hF7ne] at hmul
    simpa [mul_comm] using hmul
  have hMiss : 2 * b₀ * u + -(L0 * u) = (2 * b₀ - L0) * u := by ring
  have h4 : 2 * E₀ * (L * L ^ (4 / 3 : ℝ)) *
        Real.exp (2 * b₀ * u) * Real.exp (-(L0 * u)) ≤ 2 * E₀ * F7 * Real.exp (-(M + 2)) := by
    rw [h3]
    have hexp_prod : Real.exp (2 * b₀ * u) * Real.exp (-(L0 * u)) =
        Real.exp ((2 * b₀ - L0) * u) := by
      rw [← Real.exp_add]
      have harg : 2 * b₀ * u + -(L0 * u) = (2 * b₀ - L0) * u := by ring
      rw [harg]
    calc 2 * E₀ * u ^ 7 * Real.exp (2 * b₀ * u) * Real.exp (-(L0 * u))
        = 2 * E₀ * u ^ 7 * (Real.exp (2 * b₀ * u) * Real.exp (-(L0 * u))) := by ring
      _ = 2 * E₀ * u ^ 7 * Real.exp ((2 * b₀ - L0) * u) := by rw [hexp_prod]
      _ ≤ 2 * E₀ * (F7 * Real.exp u) * Real.exp ((2 * b₀ - L0) * u) := by
          have hE₀nn : 0 ≤ 2 * E₀ := by positivity
          have hu7nn : 0 ≤ u ^ 7 := by positivity
          have hexpnn : 0 ≤ Real.exp ((2 * b₀ - L0) * u) := Real.exp_pos _ |>.le
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow7 (by positivity)) hexpnn
      _ = 2 * E₀ * F7 * Real.exp ((1 + 2 * b₀ - L0) * u) := by
          calc 2 * E₀ * (F7 * Real.exp u) * Real.exp ((2 * b₀ - L0) * u)
              = (2 * E₀ * F7) * (Real.exp u * Real.exp ((2 * b₀ - L0) * u)) := by ring
            _ = (2 * E₀ * F7) * Real.exp ((1 + 2 * b₀ - L0) * u) := by
                have he : Real.exp u * Real.exp ((2 * b₀ - L0) * u) =
                    Real.exp ((1 + 2 * b₀ - L0) * u) := by
                  rw [← Real.exp_add]
                  have harg : u + (2 * b₀ - L0) * u = (1 + 2 * b₀ - L0) * u := by ring
                  rw [harg]
                rw [he]
      _ ≤ 2 * E₀ * F7 * Real.exp (-(M + 2)) := by
          have hmax_ge : 2 * b₀ + 1 ≤ max (2 * b₀ + 1) 0 := le_max_left _ _
          have hc_nn : 0 ≤ L0 - 2 * b₀ - 1 := by dsimp [L0]; linarith
          have hc_ge_M : M + 2 ≤ L0 - 2 * b₀ - 1 := by dsimp [L0]; linarith
          have hexp_arg_le : (1 + 2 * b₀ - L0) * u ≤ -(M + 2) := by
            have hcu : L0 - 2 * b₀ - 1 ≤ (L0 - 2 * b₀ - 1) * u := by
              nlinarith [hc_nn, hu_ge]
            have heq : (1 + 2 * b₀ - L0) * u = -((L0 - 2 * b₀ - 1) * u) := by ring
            rw [heq]
            have : M + 2 ≤ (L0 - 2 * b₀ - 1) * u := le_trans hc_ge_M hcu
            linarith
          have hexp_le := Real.exp_le_exp.mpr hexp_arg_le
          have hCoeff_nn : 0 ≤ 2 * E₀ * F7 := by positivity
          exact mul_le_mul_of_nonneg_left hexp_le hCoeff_nn
  have h5 : 2 * E₀ * F7 * Real.exp (-(M + 2)) ≤ 1 := by
    have hx_pos : 0 < 2 * E₀ * F7 + 1 := by positivity
    have hM_eq : Real.exp M = 2 * E₀ * F7 + 1 := by
      dsimp [M]
      exact Real.exp_log hx_pos
    have hExpNeg : Real.exp (-(M + 2)) = (Real.exp (M + 2))⁻¹ := by
      rw [Real.exp_neg]
    have hExpM2 : Real.exp (M + 2) = (2 * E₀ * F7 + 1) * Real.exp 2 := by
      rw [Real.exp_add, hM_eq]
    have hExp2 : 2 < Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    have hx_pos2 : 0 < 2 * E₀ * F7 + 1 := by positivity
    have hprod_nonneg : 0 ≤ 2 * E₀ * F7 := by positivity
    rw [hExpNeg, hExpM2, mul_inv]
    have hratio : 2 * E₀ * F7 * ((2 * E₀ * F7 + 1)⁻¹ * (Real.exp 2)⁻¹) =
        (2 * E₀ * F7) / ((2 * E₀ * F7 + 1) * Real.exp 2) := by
      field_simp
    rw [hratio]
    have hden_pos : 0 < (2 * E₀ * F7 + 1) * Real.exp 2 := by positivity
    rw [div_le_one hden_pos]
    have h1' : 2 * E₀ * F7 ≤ (2 * E₀ * F7 + 1) * 1 := by linarith
    nlinarith [Real.exp_pos 2]
  calc (trkH4_q N : ℝ) * (trkH4_a N) ^ 2 * E₀ *
        Real.exp (2 * b₀ * u) / ν
      = (trkH4_q N : ℝ) * (trkH4_a N) ^ 2 * (E₀ * Real.exp (2 * b₀ * u)) * ν⁻¹ := hstep
    _ ≤ (2 * L) * (L ^ (4 / 3 : ℝ) / (N : ℝ) ^ (2 / 3 : ℝ)) *
          (E₀ * Real.exp (2 * b₀ * u)) *
          ((N : ℝ) ^ (2 / 3 : ℝ) * Real.exp (-(L0 * u))) := h1
    _ = 2 * E₀ * (L * L ^ (4 / 3 : ℝ)) *
          Real.exp (2 * b₀ * u) * Real.exp (-(L0 * u)) := h2
    _ ≤ 2 * E₀ * F7 * Real.exp (-(M + 2)) := h4
    _ ≤ 1 := h5

/-- **H4 smallness for the flux coefficient `B`.** -/
theorem trkH4_smallB_of_inRange (b : ℝ) :
    ∃ L0 : ℝ, 2 * b + 1 < L0 ∧
      ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
        (trkH4_q N : ℝ) * (trkH4_B b N) ^ 2 / ν ≤ 1 := by
  obtain ⟨L0, hL0, h⟩ := trkH4_smallness_uniform b 1 zero_le_one
  refine ⟨L0, hL0, fun N ν hN hRange => ?_⟩
  have hB := h N ν hN hRange
  have hEq : (trkH4_q N : ℝ) * (trkH4_B b N) ^ 2 / ν =
      (trkH4_q N : ℝ) * (trkH4_a N) ^ 2 * 1 *
        Real.exp (2 * b * (trkH4_L N) ^ (1 / 3 : ℝ)) / ν := by
    unfold trkH4_B
    rw [mul_pow]
    have hExpSq : (Real.exp (b * (trkH4_L N) ^ (1 / 3 : ℝ))) ^ 2 =
        Real.exp (2 * b * (trkH4_L N) ^ (1 / 3 : ℝ)) := by
      rw [← Real.exp_natCast_mul 2 (b * (trkH4_L N) ^ (1 / 3 : ℝ))]
      congr 1
      push_cast
      ring
    rw [hExpSq]
    ring
  rwa [hEq]

/-- **H4 projection smallness** with the factor `exp (2 (log C + C₁ T + 1))`. -/
theorem trkH4_smallA_of_inRange (b C C1 T : ℝ) :
    ∃ L0 : ℝ, 2 * b + 1 < L0 ∧
      ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
        (trkH4_q N : ℝ) * (trkH4_a N) ^ 2 *
            Real.exp (2 * (Real.log C + C1 * T + 1)) / ν ≤ 1 := by
  obtain ⟨L00, hL00, h⟩ := trkH4_smallness_uniform 0
    (Real.exp (2 * (Real.log C + C1 * T + 1))) (Real.exp_pos _).le
  let L0 : ℝ := max L00 (2 * b + 2)
  have hL0_gt : 2 * b + 1 < L0 := by
    have := le_max_right L00 (2 * b + 2)
    dsimp [L0]
    linarith
  refine ⟨L0, hL0_gt, fun N ν hN hRange => ?_⟩
  have hRange0 : InRange L00 ν N := by
    constructor
    · have hL_le : L00 ≤ L0 := le_max_left _ _
      have hu_nn : 0 ≤ (trkH4_L N) ^ (1 / 3 : ℝ) :=
        le_trans zero_le_one (trkH4_L_cuberoot_ge_one N)
      have hexp_le : Real.exp (L00 * (trkH4_L N) ^ (1 / 3 : ℝ)) ≤
          Real.exp (L0 * (trkH4_L N) ^ (1 / 3 : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hL_le hu_nn)
      have hbase_nn : 0 ≤ (N : ℝ) ^ (-(2 / 3) : ℝ) :=
        Real.rpow_nonneg (Nat.cast_nonneg N) _
      exact le_trans (mul_le_mul_of_nonneg_left hexp_le hbase_nn) hRange.1
    · exact hRange.2
  have hB := h N ν hN hRange0
  simpa [mul_assoc] using hB

/-- **The comparison exponent bound `l ≤ l_*`.**  If `l` solves
`l' = C₁ + A U` with `l(0) = log C`, `U ≥ 0`, and `A ∫₀ᵀ U ≤ 1`, then
`l r ≤ log C + C₁ T + 1` on `[0,T]`. -/
theorem trkH4_l_le_lstar
    {C1 C2 C α a B T : ℝ} {lfun U : ℝ → ℝ}
    (hT : 0 ≤ T) (hC1pos : 0 < C1)
    (hA_nn : 0 ≤ C2 * |α| * (B + a))
    (hl0 : lfun 0 = Real.log C)
    (hODE : ∀ r ∈ Icc (0 : ℝ) T,
      HasDerivAt lfun (C1 + C2 * |α| * (B + a) * U r) r)
    (hU_nn : ∀ r ∈ Icc (0 : ℝ) T, 0 ≤ U r)
    (hU_int : IntervalIntegrable U volume 0 T)
    (hU_bound : C2 * |α| * (B + a) * (∫ v in (0 : ℝ)..T, U v) ≤ 1) :
    ∀ r ∈ Icc (0 : ℝ) T, lfun r ≤ Real.log C + C1 * T + 1 := by
  intro r hr
  let A : ℝ := C2 * |α| * (B + a)
  have hA : 0 ≤ A := by simpa [A] using hA_nn
  -- integrability on `0..r`
  have hUr : IntervalIntegrable U volume 0 r := by
    refine hU_int.mono_set ?_
    rw [uIcc_of_le hr.1, uIcc_of_le hT]
    intro x hx
    exact ⟨hx.1, le_trans hx.2 hr.2⟩
  have hderiv_int : IntervalIntegrable
      (fun v : ℝ => C1 + C2 * |α| * (B + a) * U v) volume 0 r := by
    have hc : IntervalIntegrable (fun _ : ℝ => C1) volume 0 r := intervalIntegrable_const
    have hscaled : IntervalIntegrable (fun v : ℝ => (C2 * |α| * (B + a)) * U v) volume 0 r :=
      hUr.const_mul (C2 * |α| * (B + a))
    refine hc.add ?_
    simpa [A] using hscaled
  have hderiv_all : ∀ x ∈ uIcc (0 : ℝ) r,
      HasDerivAt lfun (C1 + C2 * |α| * (B + a) * U x) x := by
    intro x hx
    rw [uIcc_of_le hr.1] at hx
    exact hODE x ⟨hx.1, le_trans hx.2 hr.2⟩
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_all hderiv_int
  have hInt_eq : ∫ v in (0 : ℝ)..r, (C1 + C2 * |α| * (B + a) * U v) =
      C1 * r + (C2 * |α| * (B + a)) * (∫ v in (0 : ℝ)..r, U v) := by
    have hconst : IntervalIntegrable (fun _ : ℝ => C1) volume 0 r := intervalIntegrable_const
    have hscaled : IntervalIntegrable (fun v : ℝ => (C2 * |α| * (B + a)) * U v) volume 0 r :=
      hUr.const_mul (C2 * |α| * (B + a))
    rw [show (fun v : ℝ => C1 + C2 * |α| * (B + a) * U v) =
        fun v : ℝ => C1 + (C2 * |α| * (B + a)) * U v by rfl]
    rw [intervalIntegral.integral_add hconst hscaled,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    simp
    ring
  have hU_mono : (∫ v in (0 : ℝ)..r, U v) ≤ ∫ v in (0 : ℝ)..T, U v := by
    have hUrT : IntervalIntegrable U volume r T := by
      refine hU_int.mono_set ?_
      rw [uIcc_of_le hT, uIcc_of_le hr.2]
      intro x hx
      exact ⟨le_trans hr.1 hx.1, hx.2⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals hUr hUrT
    have hnonneg : 0 ≤ ∫ v in r..T, U v :=
      intervalIntegral.integral_nonneg hr.2 (fun v hv => hU_nn v ⟨le_trans hr.1 hv.1, hv.2⟩)
    linarith
  have hAr_le : (C2 * |α| * (B + a)) * (∫ v in (0 : ℝ)..r, U v) ≤ 1 := by
    have hmonoA : (C2 * |α| * (B + a)) * (∫ v in (0 : ℝ)..r, U v) ≤
        (C2 * |α| * (B + a)) * (∫ v in (0 : ℝ)..T, U v) := by
      exact mul_le_mul_of_nonneg_left hU_mono (by simpa [A] using hA_nn)
    exact le_trans hmonoA (by simpa [A] using hU_bound)
  have hl_diff : lfun r - lfun 0 = C1 * r + C2 * |α| * (B + a) * (∫ v in (0 : ℝ)..r, U v) := by
    calc lfun r - lfun 0 = ∫ v in (0 : ℝ)..r, (C1 + C2 * |α| * (B + a) * U v) := by
          linarith [hFTC]
      _ = C1 * r + (C2 * |α| * (B + a)) * (∫ v in (0 : ℝ)..r, U v) := hInt_eq
      _ = C1 * r + C2 * |α| * (B + a) * (∫ v in (0 : ℝ)..r, U v) := by ring
  have hstep : lfun r = Real.log C + C1 * r +
      C2 * |α| * (B + a) * (∫ v in (0 : ℝ)..r, U v) := by
    rw [← hl0]
    linarith [hl_diff]
  calc lfun r = Real.log C + C1 * r +
        C2 * |α| * (B + a) * (∫ v in (0 : ℝ)..r, U v) := hstep
    _ ≤ Real.log C + C1 * T + 1 := by
        have hC1T : C1 * r ≤ C1 * T := mul_le_mul_of_nonneg_left hr.2 hC1pos.le
        linarith

end VPFPChaos.Tracking.H4
