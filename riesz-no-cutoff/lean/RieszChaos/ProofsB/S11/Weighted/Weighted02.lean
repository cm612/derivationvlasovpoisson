module

public import RieszChaos.ProofsB.S11.Weighted.Bounds
public import RieszChaos.ProofsB.ShlWeighted

public import RieszChaos.ProofsB.S11.Weighted.Weighted01

/-!
# S11 force-weighted estimate

Dyadic shifted cutoff/tail bounds and the proof of
`fiber_weighted_expect_bound`
(`E_j 1_G (u k_3 + k_2) |K(x_j - ζ)| ≲_* R_*^d (a + u)^{-1+d}`),
obtained from the two-parameter S7 bound `twopred_fiber_bound_uniform` and the
spatial shell decomposition of `|K|`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S7
lemma tsum_shifted_tail_le {a L u s β : ℝ} (ha : 0 < a) (hL : 0 < L) (hu : 0 < u)
    (hs : 0 < s) (hsβ : s < β) :
    (∑' j : ℕ, if u < L * (1 / 2 : ℝ) ^ j then
        (a + L * (1 / 2 : ℝ) ^ (j + 1)) ^ (-β) * (L * (1 / 2 : ℝ) ^ j) ^ s else 0) ≤
      ((2 : ℝ) ^ β * ((1 - (2 : ℝ) ^ (s - β))⁻¹ + (1 - (1 / 2 : ℝ) ^ s)⁻¹)) *
        (max a u) ^ (s - β) := by
  set q : ℝ := 1 / 2 with hq
  have hq0 : (0 : ℝ) ≤ q := by rw [hq]; norm_num
  have hq1 : q < (1 : ℝ) := by rw [hq]; norm_num
  set g : ℕ → ℝ := fun j => if u < L * q ^ j then
    (a + L * q ^ (j + 1)) ^ (-β) * (L * q ^ j) ^ s else 0 with hg
  set h : ℕ → ℝ := fun n => if u / 2 < L * q ^ n then
    (2 : ℝ) ^ s * ((a + L * q ^ n) ^ (-β) * (L * q ^ n) ^ s) else 0 with hh
  have hgeom : Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ s) ^ n) :=
    summable_geometric_of_lt_one (half_rpow_nonneg s) (half_rpow_lt_one hs)
  have hh_summ : Summable h := by
    refine Summable.of_nonneg_of_le
      (f := fun n : ℕ => ((2 : ℝ) ^ s * (a ^ (-β) * L ^ s)) *
        (((1 / 2 : ℝ) ^ s) ^ n)) (fun n => ?_) (fun n => ?_) (hgeom.mul_left _)
    · by_cases hc : u / 2 < L * q ^ n
      · simp only [h, hc, if_true]
        have hbase : 0 < a + L * q ^ n := by
          have : 0 ≤ L * q ^ n := mul_nonneg hL.le (pow_nonneg hq0 n)
          linarith
        exact mul_nonneg (by positivity)
          (mul_nonneg (Real.rpow_nonneg hbase.le _) (Real.rpow_nonneg (by positivity) _))
      · simp [h, hc]
    · by_cases hc : u / 2 < L * q ^ n
      · simp only [h, hc, if_true]
        have hbase : a ≤ a + L * q ^ n := by
          have : 0 ≤ L * q ^ n := mul_nonneg hL.le (pow_nonneg hq0 n)
          linarith
        have hpow : (a + L * q ^ n) ^ (-β) ≤ a ^ (-β) :=
          Real.rpow_le_rpow_of_nonpos ha hbase (by linarith)
        have hcube : (L * q ^ n) ^ s = L ^ s * ((1 / 2 : ℝ) ^ s) ^ n := by
          rw [Real.mul_rpow hL.le (pow_nonneg hq0 n), half_pow_rpow s n]
        calc (2 : ℝ) ^ s * ((a + L * q ^ n) ^ (-β) * (L * q ^ n) ^ s)
            ≤ (2 : ℝ) ^ s * (a ^ (-β) * (L ^ s * ((1 / 2 : ℝ) ^ s) ^ n)) := by
              rw [hcube]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)
          _ = ((2 : ℝ) ^ s * (a ^ (-β) * L ^ s)) * (((1 / 2 : ℝ) ^ s) ^ n) := by ring
      · simp only [h, hc, if_false, Pi.zero_apply]
        exact mul_nonneg (by positivity) (pow_nonneg (half_rpow_nonneg s) n)
  have hg_summ : Summable g := by
    refine Summable.of_nonneg_of_le
      (f := fun j : ℕ => (a ^ (-β) * L ^ s) * (((1 / 2 : ℝ) ^ s) ^ j))
      (fun j => ?_) (fun j => ?_) (hgeom.mul_left _)
    · by_cases hc : u < L * q ^ j
      · simp only [g, hc, if_true]
        have hbase : 0 < a + L * q ^ (j + 1) := by
          have : 0 ≤ L * q ^ (j + 1) := mul_nonneg hL.le (pow_nonneg hq0 _)
          linarith
        exact mul_nonneg (Real.rpow_nonneg hbase.le _) (Real.rpow_nonneg (by positivity) _)
      · simp [g, hc]
    · by_cases hc : u < L * q ^ j
      · simp only [g, hc, if_true]
        have hbase : a ≤ a + L * q ^ (j + 1) := by
          have : 0 ≤ L * q ^ (j + 1) := mul_nonneg hL.le (pow_nonneg hq0 _)
          linarith
        have hpow : (a + L * q ^ (j + 1)) ^ (-β) ≤ a ^ (-β) :=
          Real.rpow_le_rpow_of_nonpos ha hbase (by linarith)
        have hpow2 : (L * q ^ j) ^ s = L ^ s * ((1 / 2 : ℝ) ^ s) ^ j := by
          rw [Real.mul_rpow hL.le (pow_nonneg hq0 j), half_pow_rpow s j]
        calc (a + L * q ^ (j + 1)) ^ (-β) * (L * q ^ j) ^ s
            ≤ a ^ (-β) * (L ^ s * ((1 / 2 : ℝ) ^ s) ^ j) := by
              rw [hpow2]
              exact mul_le_mul_of_nonneg_right hpow (by positivity)
          _ = (a ^ (-β) * L ^ s) * (((1 / 2 : ℝ) ^ s) ^ j) := by ring
      · simp only [g, hc, if_false, Pi.zero_apply]
        exact mul_nonneg (by positivity) (pow_nonneg (half_rpow_nonneg s) j)
  have hpoint : ∀ j : ℕ, g j ≤ h (j + 1) := by
    intro j
    by_cases hc : u < L * q ^ j
    · have hqstep : q ^ j = 2 * q ^ (j + 1) := by
        rw [pow_succ]; rw [hq]; ring
      have hEq2 : L * q ^ j = 2 * (L * q ^ (j + 1)) := by rw [hqstep]; ring
      have hc' : u / 2 < L * q ^ (j + 1) := by linarith
      have hgval : g j = (a + L * q ^ (j + 1)) ^ (-β) * (L * q ^ j) ^ s := by
        rw [hg]; exact if_pos hc
      have hhval : h (j + 1) = (2 : ℝ) ^ s *
          ((a + L * q ^ (j + 1)) ^ (-β) * (L * q ^ (j + 1)) ^ s) := by
        rw [hh]; exact if_pos hc'
      rw [hgval, hhval, hEq2, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
      exact le_of_eq (by ring)
    · have hgval : g j = 0 := by
        rw [hg]; exact if_neg hc
      rw [hgval]
      by_cases hc' : u / 2 < L * q ^ (j + 1)
      · have hhval : h (j + 1) = (2 : ℝ) ^ s *
            ((a + L * q ^ (j + 1)) ^ (-β) * (L * q ^ (j + 1)) ^ s) := by
          rw [hh]; exact if_pos hc'
        rw [hhval]
        have hbase : 0 < a + L * q ^ (j + 1) := by
          have : 0 ≤ L * q ^ (j + 1) := mul_nonneg hL.le (pow_nonneg hq0 _)
          linarith
        exact mul_nonneg (by positivity)
          (mul_nonneg (Real.rpow_nonneg hbase.le _) (Real.rpow_nonneg (by positivity) _))
      · have hhval : h (j + 1) = 0 := by
          rw [hh]; exact if_neg hc'
        rw [hhval]
  have hle1 : (∑' j : ℕ, g j) ≤ ∑' j : ℕ, h (j + 1) :=
    hg_summ.tsum_le_tsum (fun j => hpoint j) ((summable_nat_add_iff 1).2 hh_summ)
  have hle2 : (∑' j : ℕ, h (j + 1)) ≤ ∑' n : ℕ, h n := by
    have hsp := hh_summ.sum_add_tsum_nat_add 1
    have hh0 : 0 ≤ h 0 := by
      by_cases hc : u / 2 < L * q ^ 0
      · have hhval : h 0 = (2 : ℝ) ^ s *
            ((a + L * q ^ 0) ^ (-β) * (L * q ^ 0) ^ s) := by
          rw [hh]; exact if_pos hc
        rw [hhval]
        have hbase : 0 < a + L * q ^ 0 := by
          have : 0 ≤ L * q ^ 0 := mul_nonneg hL.le (pow_nonneg hq0 0)
          linarith
        exact mul_nonneg (by positivity)
          (mul_nonneg (Real.rpow_nonneg hbase.le _) (Real.rpow_nonneg (by positivity) _))
      · have hhval : h 0 = 0 := by rw [hh]; exact if_neg hc
        rw [hhval]
    simp only [Finset.range_one, Finset.sum_singleton] at hsp
    linarith
  have htail := dyadic_rpow_tail_le (a := a) (L := L) (u := u / 2) (s := s) (β := β)
    ha hL (by positivity) hs hsβ
  have htail_eq : (∑' n : ℕ, h n) = (2 : ℝ) ^ s *
      (∑' n : ℕ, if u / 2 < L * (1 / 2 : ℝ) ^ n then
        (a + L * (1 / 2 : ℝ) ^ n) ^ (-β) * (L * (1 / 2 : ℝ) ^ n) ^ s else 0) := by
    rw [← tsum_mul_left]
    apply tsum_congr; intro n
    by_cases hc : u / 2 < L * q ^ n
    · have hhval : h n = (2 : ℝ) ^ s *
          ((a + L * q ^ n) ^ (-β) * (L * q ^ n) ^ s) := by
        rw [hh]; exact if_pos hc
      have hval : (if u / 2 < L * (1 / 2 : ℝ) ^ n then
          (a + L * (1 / 2 : ℝ) ^ n) ^ (-β) * (L * (1 / 2 : ℝ) ^ n) ^ s else 0) =
          (a + L * q ^ n) ^ (-β) * (L * q ^ n) ^ s := by
        rw [if_pos (by simpa [hq] using hc)]
      rw [hhval, hval]
    · have hhval : h n = 0 := by rw [hh]; exact if_neg hc
      have hval : (if u / 2 < L * (1 / 2 : ℝ) ^ n then
          (a + L * (1 / 2 : ℝ) ^ n) ^ (-β) * (L * (1 / 2 : ℝ) ^ n) ^ s else 0) = 0 := by
        rw [if_neg (by simpa [hq] using hc)]
      rw [hhval, hval, mul_zero]
  have hmax_le : max a u ≤ 2 * max a (u / 2) := by
    apply max_le
    · exact le_trans (le_max_left a (u / 2)) (by linarith [le_max_left a (u / 2)])
    · have hhalf : u / 2 ≤ max a (u / 2) := le_max_right a (u / 2)
      linarith
  have hmaxpow : (max a (u / 2)) ^ (s - β) ≤ (2 : ℝ) ^ (β - s) * (max a u) ^ (s - β) := by
    have hMpos : 0 < max a (u / 2) := lt_of_lt_of_le ha (le_max_left _ _)
    have hMupos : 0 < max a u := lt_of_lt_of_le ha (le_max_left _ _)
    have hτ : s - β < 0 := by linarith
    have h1 : (2 * max a (u / 2)) ^ (s - β) ≤ (max a u) ^ (s - β) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hmax_le hτ.le
    have h2 : (2 * max a (u / 2)) ^ (s - β) =
        (2 : ℝ) ^ (s - β) * (max a (u / 2)) ^ (s - β) := by
      rw [Real.mul_rpow (by norm_num) hMpos.le]
    rw [h2] at h1
    have hmul := mul_le_mul_of_nonneg_left h1
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (β - s))
    have hcancel : (2 : ℝ) ^ (β - s) * (2 : ℝ) ^ (s - β) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      simp
    calc (max a (u / 2)) ^ (s - β)
        = ((2 : ℝ) ^ (β - s) * (2 : ℝ) ^ (s - β)) * (max a (u / 2)) ^ (s - β) := by
          rw [hcancel, one_mul]
      _ = (2 : ℝ) ^ (β - s) * ((2 : ℝ) ^ (s - β) * (max a (u / 2)) ^ (s - β)) := by ring
      _ ≤ (2 : ℝ) ^ (β - s) * (max a u) ^ (s - β) := hmul
  have hconst_nn : 0 ≤ (1 - (2 : ℝ) ^ (s - β))⁻¹ + (1 - (1 / 2 : ℝ) ^ s)⁻¹ := by
    have h1 : (1 - (2 : ℝ) ^ (s - β))⁻¹ ≥ 0 := by
      have h2 : (2 : ℝ) ^ (s - β) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      have hpos : 0 < 1 - (2 : ℝ) ^ (s - β) := by linarith
      positivity
    have h2 : (1 - (1 / 2 : ℝ) ^ s)⁻¹ ≥ 0 := by
      have hpos := one_sub_half_rpow_pos hs
      positivity
    linarith
  calc (∑' j : ℕ, g j) ≤ ∑' j : ℕ, h (j + 1) := hle1
    _ ≤ ∑' n : ℕ, h n := hle2
    _ = (2 : ℝ) ^ s * (∑' n : ℕ, if u / 2 < L * (1 / 2 : ℝ) ^ n then
        (a + L * (1 / 2 : ℝ) ^ n) ^ (-β) * (L * (1 / 2 : ℝ) ^ n) ^ s else 0) := htail_eq
    _ ≤ (2 : ℝ) ^ s * (((1 - (2 : ℝ) ^ (s - β))⁻¹ + (1 - (1 / 2 : ℝ) ^ s)⁻¹) *
          (max a (u / 2)) ^ (s - β)) := by
        exact mul_le_mul_of_nonneg_left htail (by positivity)
    _ ≤ (2 : ℝ) ^ s * (((1 - (2 : ℝ) ^ (s - β))⁻¹ + (1 - (1 / 2 : ℝ) ^ s)⁻¹) *
          ((2 : ℝ) ^ (β - s) * (max a u) ^ (s - β))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hmaxpow hconst_nn) (by positivity)
    _ = ((2 : ℝ) ^ β * ((1 - (2 : ℝ) ^ (s - β))⁻¹ + (1 - (1 / 2 : ℝ) ^ s)⁻¹)) *
          (max a u) ^ (s - β) := by
        have hpow2 : (2 : ℝ) ^ s * (2 : ℝ) ^ (β - s) = (2 : ℝ) ^ β := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
        set C : ℝ := (1 - (2 : ℝ) ^ (s - β))⁻¹ + (1 - (1 / 2 : ℝ) ^ s)⁻¹
        set M : ℝ := (max a u) ^ (s - β)
        calc (2 : ℝ) ^ s * (C * ((2 : ℝ) ^ (β - s) * M))
            = ((2 : ℝ) ^ s * (2 : ℝ) ^ (β - s)) * (C * M) := by ring
          _ = (2 : ℝ) ^ β * (C * M) := by rw [hpow2]
          _ = ((2 : ℝ) ^ β * C) * M := by ring

lemma tsum_shifted_cutoff_three_le {a L u : ℝ} (ha : 0 < a) (hL : 0 < L) (hu : 0 < u) :
    (∑' j : ℕ, if L * (1 / 2 : ℝ) ^ j ≤ u then
        (a + L * (1 / 2 : ℝ) ^ (j + 1)) ^ (-3 : ℝ) * (L * (1 / 2 : ℝ) ^ j) ^ 3 else 0) ≤
      8 * (if min L u ≤ a then (8 / 7 : ℝ) * (min L u / a) ^ 3
        else 4 * (1 + Real.log (min L u / a))) := by
  set q : ℝ := 1 / 2 with hq
  have hq0 : (0 : ℝ) ≤ q := by rw [hq]; norm_num
  have hq1 : q < (1 : ℝ) := by rw [hq]; norm_num
  set g : ℕ → ℝ := fun j => if L * q ^ j ≤ u then
    (a + L * q ^ (j + 1)) ^ (-3 : ℝ) * (L * q ^ j) ^ 3 else 0 with hg
  have hgeom : Summable (fun j : ℕ => (1 / 8 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hg_summ : Summable g := by
    refine Summable.of_nonneg_of_le
      (f := fun j : ℕ => (a ^ (-3 : ℝ) * L ^ 3) * (1 / 8 : ℝ) ^ j)
      (fun j => ?_) (fun j => ?_) (hgeom.mul_left _)
    · by_cases h : L * q ^ j ≤ u
      · have hgval : g j = (a + L * q ^ (j + 1)) ^ (-3 : ℝ) * (L * q ^ j) ^ 3 := by
          rw [hg]; exact if_pos h
        rw [hgval]
        have hbase : 0 < a + L * q ^ (j + 1) := by
          have : 0 ≤ L * q ^ (j + 1) := mul_nonneg hL.le (pow_nonneg hq0 _)
          linarith
        exact mul_nonneg (Real.rpow_nonneg hbase.le _) (pow_nonneg (by positivity) 3)
      · have hgval : g j = 0 := by rw [hg]; exact if_neg h
        rw [hgval]
    · by_cases h : L * q ^ j ≤ u
      · have hgval : g j = (a + L * q ^ (j + 1)) ^ (-3 : ℝ) * (L * q ^ j) ^ 3 := by
          rw [hg]; exact if_pos h
        rw [hgval]
        have hbase : a ≤ a + L * q ^ (j + 1) := by
          have : 0 ≤ L * q ^ (j + 1) := mul_nonneg hL.le (pow_nonneg hq0 _)
          linarith
        have hpow : (a + L * q ^ (j + 1)) ^ (-3 : ℝ) ≤ a ^ (-3 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos ha hbase (by norm_num)
        have hcube : (L * q ^ j) ^ 3 = L ^ 3 * (1 / 8 : ℝ) ^ j := by
          rw [mul_pow, ← half_pow_cube]
        calc (a + L * q ^ (j + 1)) ^ (-3 : ℝ) * (L * q ^ j) ^ 3
            ≤ a ^ (-3 : ℝ) * (L ^ 3 * (1 / 8 : ℝ) ^ j) := by
              rw [hcube]
              exact mul_le_mul_of_nonneg_right hpow (by positivity)
          _ = (a ^ (-3 : ℝ) * L ^ 3) * (1 / 8 : ℝ) ^ j := by ring
      · have hgval : g j = 0 := by rw [hg]; exact if_neg h
        rw [hgval]
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ha.le _) (pow_nonneg hL.le 3))
          (pow_nonneg (by norm_num) j)
  have hex : ∃ k : ℕ, L * q ^ k ≤ u := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hu hL) hq1
    refine ⟨k, ?_⟩
    have hlt : L * q ^ k < L * (u / L) := mul_lt_mul_of_pos_left hk hL
    have hlt' : L * q ^ k < u := by rwa [mul_div_cancel₀ _ hL.ne'] at hlt
    exact le_of_lt hlt'
  set K : ℕ := Nat.find hex with hKdef
  have hKspec : L * q ^ K ≤ u := Nat.find_spec hex
  have hKmin : ∀ m < K, u < L * q ^ m := fun m hm => not_le.mp (Nat.find_min hex hm)
  have hsplit := hg_summ.sum_add_tsum_nat_add K
  have hprefix0 : (∑ j ∈ Finset.range K, g j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjlt : j < K := Finset.mem_range.mp hj
    have hnot : ¬ L * q ^ j ≤ u := not_le.mpr (hKmin j hjlt)
    have hgval : g j = 0 := by rw [hg]; exact if_neg hnot
    rw [hgval]
  have hshift : (∑' m : ℕ, g (m + K)) = ∑' m : ℕ,
      (a + L * q ^ (m + K + 1)) ^ (-3 : ℝ) * (L * q ^ (m + K)) ^ 3 := by
    apply tsum_congr; intro m
    have hcond : L * q ^ (m + K) ≤ u := by
      have hqle : q ^ (m + K) ≤ q ^ K :=
        pow_le_pow_of_le_one hq0 hq1.le (Nat.le_add_left K m)
      exact le_trans (mul_le_mul_of_nonneg_left hqle hL.le) hKspec
    have hgval : g (m + K) = (a + L * q ^ (m + K + 1)) ^ (-3 : ℝ) *
        (L * q ^ (m + K)) ^ 3 := by rw [hg]; exact if_pos hcond
    rw [hgval]
  rw [← hsplit, hprefix0, zero_add, hshift]
  set rK : ℝ := L * q ^ K with hrKdef
  have hrKpos : 0 < rK := mul_pos hL (pow_pos (by rw [hq]; norm_num) K)
  set F : ℕ → ℝ := fun n => (a + rK * q ^ n) ^ (-3 : ℝ) * (rK * q ^ n) ^ 3 with hF
  have hterm : ∀ m : ℕ,
      (a + L * q ^ (m + K + 1)) ^ (-3 : ℝ) * (L * q ^ (m + K)) ^ 3 = 8 * F (m + 1) := by
    intro m
    have hL1 : L * q ^ (m + K) = rK * q ^ m := by rw [hrKdef, pow_add]; ring
    have hL2 : L * q ^ (m + K + 1) = rK * q ^ (m + 1) := by
      rw [hrKdef, pow_add, pow_add]; ring
    have hqstep : q ^ m = 2 * q ^ (m + 1) := by
      rw [pow_succ]; rw [hq]; ring
    rw [hL1, hL2, hF, hqstep]
    ring
  have hsum_eq : (∑' m : ℕ,
      (a + L * q ^ (m + K + 1)) ^ (-3 : ℝ) * (L * q ^ (m + K)) ^ 3) =
      ∑' m : ℕ, 8 * F (m + 1) := by
    apply tsum_congr; intro m; exact hterm m
  rw [hsum_eq]
  have hFsumm : Summable F := by
    have h := summable_dyadic_rpow_mul_cube (a := a) (L := rK) (β := 3)
      ha hrKpos.le (by norm_num)
    simpa [hF, hq] using h
  have hshift_le : (∑' m : ℕ, F (m + 1)) ≤ ∑' n : ℕ, F n := by
    have hsp := hFsumm.sum_add_tsum_nat_add 1
    have hF0 : 0 ≤ F 0 := by
      rw [hF]; exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)
    simp only [Finset.range_one, Finset.sum_singleton] at hsp
    linarith
  have hcut := tsum_dyadic_rpow_mul_cube_three_cutoff_le ha hrKpos
  have hmain : (∑' m : ℕ, 8 * F (m + 1)) ≤
      8 * (if rK ≤ a then (8 / 7 : ℝ) * (rK / a) ^ 3 else 4 * (1 + Real.log (rK / a))) := by
    rw [tsum_mul_left]
    have h1 : (∑' m : ℕ, F (m + 1)) ≤ ∑' n : ℕ, F n := hshift_le
    calc 8 * (∑' m : ℕ, F (m + 1))
        ≤ 8 * (∑' n : ℕ, F n) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 8 * (if rK ≤ a then (8 / 7 : ℝ) * (rK / a) ^ 3
            else 4 * (1 + Real.log (rK / a))) :=
          mul_le_mul_of_nonneg_left (by simpa [F, hq] using hcut) (by norm_num)
  by_cases hK0 : K = 0
  · have hrK : rK = L := by rw [hrKdef, hK0, pow_zero, mul_one]
    have hLu : L ≤ u := by rw [← hrK]; exact hKspec
    have hmin : min L u = L := min_eq_left hLu
    rw [hmin, ← hrK]
    exact hmain
  · have hLu : u < L := by
      have hprev : u < L * q ^ (K - 1) := hKmin (K - 1) (by omega)
      have hqpow : q ^ (K - 1) ≤ 1 := pow_le_one₀ hq0 hq1.le
      have hle : L * q ^ (K - 1) ≤ L := by
        simpa [mul_one] using mul_le_mul_of_nonneg_left hqpow hL.le
      linarith
    have hmin : min L u = u := min_eq_right hLu.le
    have hrKle : rK ≤ u := hKspec
    have hmono : (if rK ≤ a then (8 / 7 : ℝ) * (rK / a) ^ 3
        else 4 * (1 + Real.log (rK / a))) ≤
        (if u ≤ a then (8 / 7 : ℝ) * (u / a) ^ 3 else 4 * (1 + Real.log (u / a))) := by
      by_cases hua : u ≤ a
      · have hra : rK ≤ a := le_trans hrKle hua
        rw [if_pos hra, if_pos hua]
        have hdiv : rK / a ≤ u / a := div_le_div_of_nonneg_right hrKle ha.le
        have hdivnn : 0 ≤ rK / a := div_nonneg hrKpos.le ha.le
        have hpow := pow_le_pow_left₀ hdivnn hdiv 3
        exact mul_le_mul_of_nonneg_left hpow (by norm_num)
      · have hua' : a < u := lt_of_not_ge hua
        by_cases hra : rK ≤ a
        · rw [if_pos hra, if_neg hua]
          have hle1 : (8 / 7 : ℝ) * (rK / a) ^ 3 ≤ (8 / 7 : ℝ) * 1 := by
            have hdiv : rK / a ≤ 1 := (div_le_one ha).mpr hra
            have hdivnn : 0 ≤ rK / a := div_nonneg hrKpos.le ha.le
            have hpow := pow_le_pow_left₀ hdivnn hdiv 3
            have hpow1 : (1 : ℝ) ^ 3 = 1 := by norm_num
            rw [hpow1] at hpow
            exact mul_le_mul_of_nonneg_left hpow (by norm_num)
          have hlog : 0 ≤ Real.log (u / a) :=
            Real.log_nonneg ((le_div_iff₀ ha).2 (by linarith))
          have h4 : (4 : ℝ) ≤ 4 * (1 + Real.log (u / a)) := by linarith
          have h87 : (8 / 7 : ℝ) * 1 ≤ (4 : ℝ) := by norm_num
          linarith
        · have hra' : a ≤ rK := le_of_not_ge hra
          rw [if_neg hra, if_neg hua]
          have hdiv : rK / a ≤ u / a := div_le_div_of_nonneg_right hrKle ha.le
          have hlog : Real.log (rK / a) ≤ Real.log (u / a) :=
            Real.log_le_log (div_pos hrKpos ha) hdiv
          have : 1 + Real.log (rK / a) ≤ 1 + Real.log (u / a) := by linarith
          exact mul_le_mul_of_nonneg_left this (by norm_num)
    rw [hmin]
    exact hmain.trans (mul_le_mul_of_nonneg_left hmono (by norm_num))

/-! ## Eventual smallness of the scales -/

lemma eventually_signRstar_lt_half (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∀ᶠ N : ℕ in atTop, signRstar row N < 1 / 2 := by
  have hRpos : 0 < (row.Rstar : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hcomp : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(row.Rstar : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hRpos).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hcomp.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with N hN
  simpa [signRstar, lengthScale] using hN

lemma eventually_signH_lt_one (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∀ᶠ N : ℕ in atTop, signH row N < 1 := by
  have hhpos : 0 < (row.h : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hcomp : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(row.h : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hhpos).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hcomp.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with N hN
  simpa [signH, lengthScale] using hN

/-! ## Restricted fibre-kernel integral with the two-parameter bound -/


end RieszChaos.ProofsB.S11
