module

public import RieszChaos.ProofsB.S7.S7Main
public import RieszChaos.ProofsB.S11.Weighted.KernelDefs
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# S11 dyadic summation lemmas

Elementary dyadic sum bounds used for the two expectation estimates of
`eq:transcost` (TeX 1676--1685):

* `half_pow_rpow` and its powers;
* `tsum_dyadic_rpow_mul_cube_le` for `0 < β < 3` and
  `tsum_dyadic_rpow_mul_cube_three_le` for `β = 3` (the `d = 0` logarithm);
* the spatial dyadic shell sum bounds obtained from the
  `min(r^3, min(c^3, r^3 c^3 / u^3))` bound of `eq:twopred`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S7

/-! ## Elementary geometric and dyadic identities -/

lemma half_pow_rpow (γ : ℝ) (n : ℕ) :
    (((1 / 2 : ℝ) ^ n) ^ γ) = (((1 / 2 : ℝ) ^ γ) ^ n) := by
  have hnn : (0 : ℝ) ≤ 1 / 2 := by norm_num
  calc (((1 / 2 : ℝ) ^ n) ^ γ)
      = (((1 / 2 : ℝ) ^ (n : ℝ)) ^ γ) := by rw [Real.rpow_natCast]
    _ = (1 / 2 : ℝ) ^ ((n : ℝ) * γ) := (Real.rpow_mul hnn (n : ℝ) γ).symm
    _ = (1 / 2 : ℝ) ^ (γ * (n : ℝ)) := by congr 1; ring
    _ = ((1 / 2 : ℝ) ^ γ) ^ (n : ℝ) := Real.rpow_mul hnn γ (n : ℝ)
    _ = ((1 / 2 : ℝ) ^ γ) ^ n := by rw [Real.rpow_natCast]

lemma half_rpow_pos (γ : ℝ) : 0 < (1 / 2 : ℝ) ^ γ :=
  Real.rpow_pos_of_pos (by norm_num) γ

lemma half_rpow_nonneg (γ : ℝ) : 0 ≤ (1 / 2 : ℝ) ^ γ :=
  (half_rpow_pos γ).le

lemma half_rpow_lt_one {γ : ℝ} (hγ : 0 < γ) : (1 / 2 : ℝ) ^ γ < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) hγ

lemma one_sub_half_rpow_pos {γ : ℝ} (hγ : 0 < γ) :
    0 < 1 - (1 / 2 : ℝ) ^ γ :=
  sub_pos.mpr (half_rpow_lt_one hγ)

/-- A geometric sum with ratio `R > 1` is bounded by its last term times
`1 / (R - 1)`. -/
lemma geom_sum_le_of_one_lt {R : ℝ} (hR : 1 < R) (K : ℕ) :
    (∑ k ∈ Finset.range K, R ^ k) ≤ R ^ K / (R - 1) := by
  have hpos : 0 < R - 1 := by linarith
  have hmul : (∑ k ∈ Finset.range K, R ^ k) * (R - 1) = R ^ K - 1 := by
    simpa [mul_comm] using geom_sum_mul R K
  rw [le_div_iff₀ hpos]
  nlinarith [pow_pos (by linarith : 0 < R) K]

/-- `((1/2)^n)^3 = (1/8)^n`. -/
lemma half_pow_cube (n : ℕ) : (((1 / 2 : ℝ) ^ n) ^ 3) = (1 / 8 : ℝ) ^ n := by
  calc (((1 / 2 : ℝ) ^ n) ^ 3) = ((1 / 2 : ℝ) ^ 3) ^ n := by
        rw [← pow_mul, mul_comm, pow_mul]
    _ = (1 / 8 : ℝ) ^ n := by norm_num

/-! ## The basic dyadic sum `∑ (a + L 2^{-n})^{-β} (L 2^{-n})^3` -/

lemma summable_dyadic_rpow_mul_cube {a L β : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hβ : 0 < β) :
    Summable (fun n : ℕ =>
      (a + L * (1 / 2 : ℝ) ^ n) ^ (-β) * (L * (1 / 2 : ℝ) ^ n) ^ 3) := by
  have hgeom : Summable (fun n : ℕ => (1 / 8 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine Summable.of_nonneg_of_le (f := fun n : ℕ => (a ^ (-β) * L ^ 3) * (1 / 8 : ℝ) ^ n)
    (fun n => ?_) (fun n => ?_) (hgeom.mul_left _)
  · have hr : 0 ≤ L * (1 / 2 : ℝ) ^ n := mul_nonneg hL (by positivity)
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (pow_nonneg hr 3)
  · have hr : 0 ≤ L * (1 / 2 : ℝ) ^ n := mul_nonneg hL (by positivity)
    have hbase : a ≤ a + L * (1 / 2 : ℝ) ^ n := by linarith
    have hexp : -β ≤ 0 := by linarith
    have h1 : (a + L * (1 / 2 : ℝ) ^ n) ^ (-β) ≤ a ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos ha hbase hexp
    have h2 : (L * (1 / 2 : ℝ) ^ n) ^ 3 = L ^ 3 * (1 / 8 : ℝ) ^ n := by
      rw [mul_pow, ← half_pow_cube]
    calc (a + L * (1 / 2 : ℝ) ^ n) ^ (-β) * (L * (1 / 2 : ℝ) ^ n) ^ 3
        ≤ a ^ (-β) * (L ^ 3 * (1 / 8 : ℝ) ^ n) := by
          rw [h2]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (a ^ (-β) * L ^ 3) * (1 / 8 : ℝ) ^ n := by ring

/-- Dyadic weighted sum for `0 < β < 3`:
`∑ (a + L 2^{-n})^{-β} (L 2^{-n})^3 ≤ C (a^{3-β} + L^{3-β})`. -/
lemma tsum_dyadic_rpow_mul_cube_le {a L β : ℝ} (ha : 0 < a) (hL : 0 < L)
    (hβ0 : 0 < β) (hβ3 : β < 3) :
    (∑' n : ℕ, (a + L * (1 / 2 : ℝ) ^ n) ^ (-β) * (L * (1 / 2 : ℝ) ^ n) ^ 3) ≤
      (L ^ (3 - β) / (1 - (1 / 2 : ℝ) ^ (3 - β)) +
        (8 / 7 : ℝ) * a ^ (3 - β)) := by
  set q : ℝ := 1 / 2 with hq
  set γ : ℝ := 3 - β with hγdef
  have hγ : 0 < γ := by linarith
  set f : ℕ → ℝ := fun n => (a + L * q ^ n) ^ (-β) * (L * q ^ n) ^ 3 with hf
  have hsumm : Summable f := summable_dyadic_rpow_mul_cube ha hL.le hβ0
  -- first index at which the dyadic scale drops below `a`
  have hex : ∃ n : ℕ, L * q ^ n ≤ a := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos ha hL) (by norm_num : q < 1)
    refine ⟨n, ?_⟩
    have hlt : L * q ^ n < L * (a / L) := mul_lt_mul_of_pos_left hn hL
    have hlt' : L * q ^ n < a := by
      rwa [mul_div_cancel₀ _ hL.ne'] at hlt
    exact le_of_lt hlt'
  set N0 : ℕ := Nat.find hex with hN0def
  have hN0spec : L * q ^ N0 ≤ a := Nat.find_spec hex
  have hN0min : ∀ m < N0, a < L * q ^ m := by
    intro m hm
    exact not_le.mp (Nat.find_min hex hm)
  -- split at `N0`
  have hsplit := hsumm.sum_add_tsum_nat_add N0
  rw [← hsplit]
  -- head bound: `n < N0` implies `a < L q^n`, so the term is `≤ r_n^γ`
  have hhead : (∑ n ∈ Finset.range N0, f n) ≤
      L ^ γ * ∑ n ∈ Finset.range N0, ((1 / 2 : ℝ) ^ γ) ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hnlt : n < N0 := Finset.mem_range.mp hn
    have hlt : a < L * q ^ n := hN0min n hnlt
    have hrpos : 0 < L * q ^ n := lt_trans ha hlt
    have hbase : L * q ^ n ≤ a + L * q ^ n := by linarith
    have hpow : (a + L * q ^ n) ^ (-β) ≤ (L * q ^ n) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos hrpos hbase (by linarith)
    have hmul : (a + L * q ^ n) ^ (-β) * (L * q ^ n) ^ 3 ≤
        (L * q ^ n) ^ (-β) * (L * q ^ n) ^ 3 :=
      mul_le_mul_of_nonneg_right hpow (pow_nonneg hrpos.le 3)
    have hcombine : (L * q ^ n) ^ (-β) * (L * q ^ n) ^ 3 = (L * q ^ n) ^ (3 - β) := by
      have h1 := Real.rpow_add hrpos (-β) (3 : ℝ)
      rw [show (-β + (3 : ℝ)) = 3 - β by ring] at h1
      have h3 : (L * q ^ n) ^ (3 : ℝ) = (L * q ^ n) ^ 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h3] at h1
      exact h1.symm
    have hLq : (L * q ^ n) ^ (3 - β) = L ^ γ * ((1 / 2 : ℝ) ^ γ) ^ n := by
      rw [Real.mul_rpow hL.le (pow_nonneg (by norm_num) n), hγdef, hq, half_pow_rpow]
    calc f n ≤ (L * q ^ n) ^ (-β) * (L * q ^ n) ^ 3 := hmul
      _ = (L * q ^ n) ^ (3 - β) := hcombine
      _ = L ^ γ * ((1 / 2 : ℝ) ^ γ) ^ n := hLq
  have hgeomγ : Summable (fun n : ℕ => (q ^ γ) ^ n) :=
    summable_geometric_of_lt_one (half_rpow_nonneg γ) (half_rpow_lt_one hγ)
  have hhead_geom : (∑ n ∈ Finset.range N0, (q ^ γ) ^ n) ≤ (1 - q ^ γ)⁻¹ := by
    have hle := hgeomγ.sum_le_tsum (Finset.range N0)
      (fun n _ => pow_nonneg (half_rpow_nonneg γ) n)
    rw [tsum_geometric_of_lt_one (half_rpow_nonneg γ) (half_rpow_lt_one hγ)] at hle
    exact hle
  have hhead_bound : (∑ n ∈ Finset.range N0, f n) ≤ L ^ γ * (1 - q ^ γ)⁻¹ := by
    refine hhead.trans ?_
    gcongr
  -- tail bound
  have hsumm_tail : Summable (fun m : ℕ => f (m + N0)) :=
    (summable_nat_add_iff N0).2 hsumm
  have hgeom3 : Summable (fun m : ℕ => (q ^ 3) ^ m) :=
    summable_geometric_of_lt_one (pow_nonneg (by norm_num) 3) (by norm_num)
  have htail_term : ∀ m : ℕ, f (m + N0) ≤ a ^ γ * (q ^ 3) ^ m := by
    intro m
    have hrle : L * q ^ (m + N0) ≤ a := by
      rw [pow_add]
      have hqm : q ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      calc L * (q ^ m * q ^ N0) = (L * q ^ N0) * q ^ m := by ring
        _ ≤ a * 1 := by
          exact mul_le_mul hN0spec hqm (by positivity) ha.le
        _ = a := mul_one a
    have hrnn : 0 ≤ L * q ^ (m + N0) := mul_nonneg hL.le (pow_nonneg (by norm_num) _)
    have h1 : (a + L * q ^ (m + N0)) ^ (-β) ≤ a ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos ha (by linarith) (by linarith)
    have hcube : (L * q ^ (m + N0)) ^ 3 ≤ a ^ 3 * (q ^ 3) ^ m := by
      have hrq : L * q ^ (m + N0) ≤ a * q ^ m := by
        rw [pow_add]
        calc L * (q ^ m * q ^ N0) = (L * q ^ N0) * q ^ m := by ring
          _ ≤ a * q ^ m := mul_le_mul_of_nonneg_right hN0spec (pow_nonneg (by norm_num) m)
      have h3 := pow_le_pow_left₀ (by positivity) hrq 3
      have hq3 : (q ^ m) ^ 3 = (q ^ 3) ^ m := by
        rw [← pow_mul, mul_comm, pow_mul]
      calc (L * q ^ (m + N0)) ^ 3 ≤ (a * q ^ m) ^ 3 := h3
        _ = a ^ 3 * (q ^ 3) ^ m := by rw [mul_pow, hq3]
    have hcomb : a ^ (-β) * a ^ 3 = a ^ γ := by
      have h3 : a ^ (3 : ℝ) = a ^ 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hγdef, ← h3, ← Real.rpow_add ha]
      congr 1; ring
    calc f (m + N0)
        = (a + L * q ^ (m + N0)) ^ (-β) * (L * q ^ (m + N0)) ^ 3 := rfl
      _ ≤ a ^ (-β) * (a ^ 3 * (q ^ 3) ^ m) :=
          mul_le_mul h1 hcube (by positivity) (Real.rpow_nonneg (by positivity) _)
      _ = (a ^ (-β) * a ^ 3) * (q ^ 3) ^ m := by ring
      _ = a ^ γ * (q ^ 3) ^ m := by rw [hcomb]
  have htail : (∑' m : ℕ, f (m + N0)) ≤ a ^ γ * (1 - q ^ 3)⁻¹ := by
    have hle := hsumm_tail.tsum_le_tsum (fun m => htail_term m) (hgeom3.mul_left _)
    calc (∑' m : ℕ, f (m + N0)) ≤ ∑' m : ℕ, a ^ γ * (q ^ 3) ^ m := hle
      _ = a ^ γ * ∑' m : ℕ, (q ^ 3) ^ m := tsum_mul_left
      _ = a ^ γ * (1 - q ^ 3)⁻¹ := by
        rw [tsum_geometric_of_lt_one (pow_nonneg (by norm_num) 3) (by norm_num)]
  have h73 : (1 - q ^ 3)⁻¹ = (8 / 7 : ℝ) := by
    simp [hq]; norm_num
  rw [h73] at htail
  have hqγ : q ^ γ = (1 / 2 : ℝ) ^ (3 - β) := by rw [hq, hγdef]
  have hLγ : L ^ γ = L ^ (3 - β) := by rw [hγdef]
  calc (∑ n ∈ Finset.range N0, f n) + ∑' m : ℕ, f (m + N0)
      ≤ L ^ γ * (1 - q ^ γ)⁻¹ + a ^ γ * (8 / 7) := add_le_add hhead_bound htail
    _ = L ^ (3 - β) / (1 - (1 / 2 : ℝ) ^ (3 - β)) +
          (8 / 7 : ℝ) * a ^ (3 - β) := by
        rw [hqγ, hLγ, div_eq_mul_inv]; ring

/-- Dyadic weighted sum at the borderline exponent `β = 3` (`d = 0`):
`∑ (a + L 2^{-n})^{-3} (L 2^{-n})^3 ≤ C (1 + log (L / a))`. -/
lemma tsum_dyadic_rpow_mul_cube_three_le {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    (haL : a ≤ L) :
    (∑' n : ℕ, (a + L * (1 / 2 : ℝ) ^ n) ^ (-3 : ℝ) *
        (L * (1 / 2 : ℝ) ^ n) ^ 3) ≤
      4 * (1 + Real.log (L / a)) := by
  set q : ℝ := 1 / 2 with hq
  set f : ℕ → ℝ := fun n => (a + L * (1 / 2 : ℝ) ^ n) ^ (-3 : ℝ) *
    (L * (1 / 2 : ℝ) ^ n) ^ 3 with hf
  have hsumm : Summable f := by
    rw [hf]
    exact summable_dyadic_rpow_mul_cube (a := a) (L := L) (β := 3) ha hL.le (by norm_num)
  have hex : ∃ n : ℕ, L * q ^ n ≤ a := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos ha hL) (by norm_num : q < 1)
    refine ⟨n, ?_⟩
    have hlt : L * q ^ n < L * (a / L) := mul_lt_mul_of_pos_left hn hL
    have hlt' : L * q ^ n < a := by
      rwa [mul_div_cancel₀ _ hL.ne'] at hlt
    exact le_of_lt hlt'
  set N0 : ℕ := Nat.find hex with hN0def
  have hN0spec : L * q ^ N0 ≤ a := Nat.find_spec hex
  have hN0min : ∀ m < N0, a < L * q ^ m := fun m hm => not_le.mp (Nat.find_min hex hm)
  have hsplit := hsumm.sum_add_tsum_nat_add N0
  rw [← hsplit]
  -- head terms are bounded by `1`
  have hhead : (∑ n ∈ Finset.range N0, f n) ≤ (N0 : ℝ) := by
    calc (∑ n ∈ Finset.range N0, f n)
        ≤ ∑ _n ∈ Finset.range N0, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnlt : n < N0 := Finset.mem_range.mp hn
          have hlt : a < L * q ^ n := hN0min n hnlt
          have hrpos : 0 < L * q ^ n := lt_trans ha hlt
          have hpow : (a + L * q ^ n) ^ (-3 : ℝ) ≤ (L * q ^ n) ^ (-3 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos hrpos (by linarith) (by norm_num)
          have hmul := mul_le_mul_of_nonneg_right hpow (pow_nonneg hrpos.le 3)
          have hcomb : (L * q ^ n) ^ (-3 : ℝ) * (L * q ^ n) ^ 3 = 1 := by
            have h1 := Real.rpow_add hrpos (-3 : ℝ) (3 : ℝ)
            rw [show (-3 : ℝ) + 3 = 0 by ring, Real.rpow_zero] at h1
            have h3 : (L * q ^ n) ^ (3 : ℝ) = (L * q ^ n) ^ 3 := by
              rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            rw [h3] at h1
            exact h1.symm
          calc f n ≤ (L * q ^ n) ^ (-3 : ℝ) * (L * q ^ n) ^ 3 := hmul
            _ = 1 := hcomb
      _ = (N0 : ℝ) := by simp
  -- `N0 ≤ 1 + 2 log (L / a)`
  have hN0log : (N0 : ℝ) ≤ 1 + 2 * Real.log (L / a) := by
    have hlog0 : 0 ≤ Real.log (L / a) :=
      Real.log_nonneg ((le_div_iff₀ ha).2 (by nlinarith [haL]))
    by_cases hN00 : N0 = 0
    · rw [hN00]
      simp
      linarith
    · have hN01 : 1 ≤ N0 := Nat.one_le_iff_ne_zero.mpr hN00
      have hprev : a < L * q ^ (N0 - 1) := hN0min (N0 - 1) (by omega)
      have h2pow : a * (2 : ℝ) ^ (N0 - 1) < L := by
        have hqk : q ^ (N0 - 1) = ((2 : ℝ) ^ (N0 - 1))⁻¹ := by
          rw [hq, ← inv_pow]; norm_num
        rw [hqk] at hprev
        have hpos : 0 < (2 : ℝ) ^ (N0 - 1) := by positivity
        calc a * (2 : ℝ) ^ (N0 - 1)
            < (L * ((2 : ℝ) ^ (N0 - 1))⁻¹) * (2 : ℝ) ^ (N0 - 1) :=
              mul_lt_mul_of_pos_right hprev hpos
          _ = L := by field_simp
      have hLR : (2 : ℝ) ^ (N0 - 1) < L / a := by
        rw [lt_div_iff₀ ha]
        nlinarith
      have hloglt : Real.log ((2 : ℝ) ^ (N0 - 1)) < Real.log (L / a) := by
        apply Real.log_lt_log (by positivity) hLR
      rw [Real.log_pow] at hloglt
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      have hlog2pos : 0 < Real.log 2 := by linarith
      have hcast : ((N0 - 1 : ℕ) : ℝ) = (N0 : ℝ) - 1 := by
        rw [Nat.cast_sub hN01]; norm_num
      rw [hcast] at hloglt
      have hdiv : (N0 : ℝ) - 1 < Real.log (L / a) / Real.log 2 := by
        rw [lt_div_iff₀ hlog2pos]
        nlinarith
      have hratio : Real.log (L / a) / Real.log 2 ≤ 2 * Real.log (L / a) := by
        rw [div_le_iff₀ hlog2pos]
        nlinarith
      linarith
  -- tail
  have hsumm_tail : Summable (fun m : ℕ => f (m + N0)) :=
    (summable_nat_add_iff N0).2 hsumm
  have hgeom3 : Summable (fun m : ℕ => (1 / 8 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have htail_term : ∀ m : ℕ, f (m + N0) ≤ (1 / 8 : ℝ) ^ m := by
    intro m
    have hrnn : 0 ≤ L * q ^ (m + N0) := mul_nonneg hL.le (pow_nonneg (by norm_num) _)
    have h1 : (a + L * q ^ (m + N0)) ^ (-3 : ℝ) ≤ a ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos ha (by linarith) (by norm_num)
    have hcube : (L * q ^ (m + N0)) ^ 3 ≤ a ^ 3 * (1 / 8 : ℝ) ^ m := by
      have hrq : L * q ^ (m + N0) ≤ a * q ^ m := by
        rw [pow_add]
        have hqm : q ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        calc L * (q ^ m * q ^ N0) = (L * q ^ N0) * q ^ m := by ring
          _ ≤ a * q ^ m := mul_le_mul_of_nonneg_right hN0spec (pow_nonneg (by norm_num) m)
      have h3 := pow_le_pow_left₀ (by positivity) hrq 3
      have hq3 : (q ^ m) ^ 3 = (1 / 8 : ℝ) ^ m := by
        rw [← pow_mul, mul_comm, pow_mul]; simp [hq]; norm_num
      calc (L * q ^ (m + N0)) ^ 3 ≤ (a * q ^ m) ^ 3 := h3
        _ = a ^ 3 * (1 / 8 : ℝ) ^ m := by rw [mul_pow, hq3]
    have hcomb : a ^ (-3 : ℝ) * a ^ 3 = 1 := by
      have h1 := Real.rpow_add ha (-3 : ℝ) (3 : ℝ)
      rw [show (-3 : ℝ) + 3 = 0 by ring, Real.rpow_zero] at h1
      have h3 : a ^ (3 : ℝ) = a ^ 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h3] at h1
      exact h1.symm
    calc f (m + N0)
        = (a + L * q ^ (m + N0)) ^ (-3 : ℝ) * (L * q ^ (m + N0)) ^ 3 := rfl
      _ ≤ a ^ (-3 : ℝ) * (a ^ 3 * (1 / 8 : ℝ) ^ m) :=
          mul_le_mul h1 hcube (by positivity) (Real.rpow_nonneg (by positivity) _)
      _ = (a ^ (-3 : ℝ) * a ^ 3) * (1 / 8 : ℝ) ^ m := by ring
      _ = (1 / 8 : ℝ) ^ m := by rw [hcomb, one_mul]
  have htail : (∑' m : ℕ, f (m + N0)) ≤ (8 / 7 : ℝ) := by
    have hle := hsumm_tail.tsum_le_tsum (fun m => htail_term m) hgeom3
    calc (∑' m : ℕ, f (m + N0)) ≤ ∑' m : ℕ, (1 / 8 : ℝ) ^ m := hle
      _ = (1 - (1 / 8 : ℝ))⁻¹ := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = (8 / 7 : ℝ) := by norm_num
  calc (∑ n ∈ Finset.range N0, f n) + ∑' m : ℕ, f (m + N0)
      ≤ (N0 : ℝ) + 8 / 7 := add_le_add hhead htail
    _ ≤ (1 + 2 * Real.log (L / a)) + 8 / 7 := by linarith
    _ ≤ 4 * (1 + Real.log (L / a)) := by
        have hlog0 : 0 ≤ Real.log (L / a) :=
      Real.log_nonneg ((le_div_iff₀ ha).2 (by nlinarith [haL]))
        linarith

end RieszChaos.ProofsB.S11
