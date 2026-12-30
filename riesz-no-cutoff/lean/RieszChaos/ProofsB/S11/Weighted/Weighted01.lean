module

public import RieszChaos.ProofsB.S11.Weighted.Bounds
public import RieszChaos.ProofsB.ShlWeighted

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

/-! ## Shifted dyadic cutoff and tail sums -/

lemma tsum_shifted_cutoff_cube_le {a L u β : ℝ} (ha : 0 < a) (hL : 0 < L) (hu : 0 < u)
    (hβ0 : 0 < β) (hβ3 : β < 3) :
    (∑' j : ℕ, if L * (1 / 2 : ℝ) ^ j ≤ u then
        (a + L * (1 / 2 : ℝ) ^ (j + 1)) ^ (-β) * (L * (1 / 2 : ℝ) ^ j) ^ 3 else 0) ≤
      (8 * (2 : ℝ) ^ β * (1 / (1 - (1 / 2 : ℝ) ^ (3 - β)) + 8 / 7)) *
        ((min L u) ^ 3 * (max a (min L u)) ^ (-β)) := by
  set q : ℝ := 1 / 2 with hq
  have hq0 : (0 : ℝ) ≤ q := by rw [hq]; norm_num
  have hq1 : q < (1 : ℝ) := by rw [hq]; norm_num
  set g : ℕ → ℝ := fun j => if L * q ^ j ≤ u then
    (a + L * q ^ (j + 1)) ^ (-β) * (L * q ^ j) ^ 3 else 0 with hg
  have hgeom : Summable (fun j : ℕ => (1 / 8 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hg_summ : Summable g := by
    refine Summable.of_nonneg_of_le (f := fun j : ℕ => (a ^ (-β) * L ^ 3) * (1 / 8 : ℝ) ^ j)
      (fun j => ?_) (fun j => ?_) (hgeom.mul_left _)
    · by_cases h : L * q ^ j ≤ u
      · simp only [g, h, if_true]
        have hbase : 0 < a + L * q ^ (j + 1) := by
          have : 0 ≤ L * q ^ (j + 1) := mul_nonneg hL.le (pow_nonneg hq0 _)
          linarith
        exact mul_nonneg (Real.rpow_nonneg hbase.le _) (pow_nonneg (by positivity) 3)
      · simp [g, h]
    · by_cases h : L * q ^ j ≤ u
      · simp only [g, h, if_true]
        have hbase : a ≤ a + L * q ^ (j + 1) := by
          have : 0 ≤ L * q ^ (j + 1) := mul_nonneg hL.le (pow_nonneg hq0 _)
          linarith
        have hpow : (a + L * q ^ (j + 1)) ^ (-β) ≤ a ^ (-β) :=
          Real.rpow_le_rpow_of_nonpos ha hbase (by linarith)
        have hcube : (L * q ^ j) ^ 3 = L ^ 3 * (1 / 8 : ℝ) ^ j := by
          rw [mul_pow, ← half_pow_cube]
        calc (a + L * q ^ (j + 1)) ^ (-β) * (L * q ^ j) ^ 3
            ≤ a ^ (-β) * (L ^ 3 * (1 / 8 : ℝ) ^ j) := by
              rw [hcube]
              exact mul_le_mul_of_nonneg_right hpow (by positivity)
          _ = (a ^ (-β) * L ^ 3) * (1 / 8 : ℝ) ^ j := by ring
      · have hrhs : 0 ≤ a ^ (-β) * L ^ 3 :=
          mul_nonneg (Real.rpow_nonneg ha.le _) (pow_nonneg hL.le 3)
        simp [g, h, hrhs]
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
    simp [g, hnot]
  have hshift : (∑' m : ℕ, g (m + K)) = ∑' m : ℕ,
      (a + L * q ^ (m + K + 1)) ^ (-β) * (L * q ^ (m + K)) ^ 3 := by
    apply tsum_congr; intro m
    have hcond : L * q ^ (m + K) ≤ u := by
      have hqle : q ^ (m + K) ≤ q ^ K :=
        pow_le_pow_of_le_one hq0 hq1.le (Nat.le_add_left K m)
      exact le_trans (mul_le_mul_of_nonneg_left hqle hL.le) hKspec
    simp [g, hcond]
  rw [← hsplit, hprefix0, zero_add, hshift]
  set rK : ℝ := L * q ^ K with hrKdef
  have hrKpos : 0 < rK := mul_pos hL (pow_pos (by rw [hq]; norm_num) K)
  set F : ℕ → ℝ := fun n => (a + rK * q ^ n) ^ (-β) * (rK * q ^ n) ^ 3 with hF
  have hFsumm : Summable F := summable_dyadic_rpow_mul_cube ha hrKpos.le hβ0
  have hterm : ∀ m : ℕ,
      (a + L * q ^ (m + K + 1)) ^ (-β) * (L * q ^ (m + K)) ^ 3 = 8 * F (m + 1) := by
    intro m
    have hL1 : L * q ^ (m + K) = rK * q ^ m := by
      rw [hrKdef, pow_add]; ring
    have hL2 : L * q ^ (m + K + 1) = rK * q ^ (m + 1) := by
      rw [hrKdef, pow_add, pow_add]; ring
    have hqstep : q ^ m = 2 * q ^ (m + 1) := by
      rw [pow_succ]
      have hqval : q = 1 / 2 := hq
      rw [hqval]; ring
    rw [hL1, hL2, hF]
    rw [hqstep]
    ring
  have hsum_eq : (∑' m : ℕ,
      (a + L * q ^ (m + K + 1)) ^ (-β) * (L * q ^ (m + K)) ^ 3) =
      ∑' m : ℕ, 8 * F (m + 1) := by
    apply tsum_congr; intro m; exact hterm m
  rw [hsum_eq]
  have hF_shift_summ : Summable (fun m : ℕ => F (m + 1)) :=
    (summable_nat_add_iff 1).2 hFsumm
  have hsum_le1 : (∑' m : ℕ, 8 * F (m + 1)) = 8 * ∑' m : ℕ, F (m + 1) := tsum_mul_left
  have hshift_le : (∑' m : ℕ, F (m + 1)) ≤ ∑' n : ℕ, F n := by
    have hsp := hFsumm.sum_add_tsum_nat_add 1
    have hF0 : 0 ≤ F 0 := by
      rw [hF]
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity)
    simp only [Finset.range_one, Finset.sum_singleton] at hsp
    linarith
  have hcut := tsum_dyadic_rpow_mul_cube_cutoff_le ha hrKpos hβ0 hβ3
  have hCβnn : 0 ≤ 1 / (1 - (1 / 2 : ℝ) ^ (3 - β)) + 8 / 7 := by
    have hpos : 0 < 1 - (1 / 2 : ℝ) ^ (3 - β) :=
      one_sub_half_rpow_pos (by linarith)
    have : 0 ≤ 1 / (1 - (1 / 2 : ℝ) ^ (3 - β)) := by positivity
    linarith [show (0 : ℝ) ≤ 8 / 7 by norm_num]
  have hsum_repr : (∑' j : ℕ, g j) = ∑' m : ℕ, 8 * F (m + 1) := by
    rw [← hsplit, hprefix0, zero_add, hshift, hsum_eq]
  have hsum_repr' : (∑' j : ℕ, if L * q ^ j ≤ u then
      (a + L * q ^ (j + 1)) ^ (-β) * (L * q ^ j) ^ 3 else 0) =
      ∑' m : ℕ, 8 * F (m + 1) := by
    simpa [hg] using hsum_repr
  have hmain : (∑' m : ℕ, 8 * F (m + 1)) ≤
      8 * (1 / (1 - (1 / 2 : ℝ) ^ (3 - β)) + 8 / 7) *
        (rK ^ 3 * (max a rK) ^ (-β)) := by
    have h1 : 8 * (∑' m : ℕ, F (m + 1)) ≤ 8 * (∑' n : ℕ, F n) :=
      mul_le_mul_of_nonneg_left hshift_le (by norm_num)
    have h2 : 8 * (∑' n : ℕ, F n) ≤
        8 * ((1 / (1 - (1 / 2 : ℝ) ^ (3 - β)) + 8 / 7) *
          (rK ^ 3 * (max a rK) ^ (-β))) :=
      mul_le_mul_of_nonneg_left hcut (by norm_num)
    rw [hsum_le1]
    calc 8 * (∑' m : ℕ, F (m + 1)) ≤ 8 * (∑' n : ℕ, F n) := h1
      _ ≤ 8 * ((1 / (1 - (1 / 2 : ℝ) ^ (3 - β)) + 8 / 7) *
            (rK ^ 3 * (max a rK) ^ (-β))) := h2
      _ = 8 * (1 / (1 - (1 / 2 : ℝ) ^ (3 - β)) + 8 / 7) *
            (rK ^ 3 * (max a rK) ^ (-β)) := by ring
  by_cases hK0 : K = 0
  · -- `rK = L = min L u`
    have hrK : rK = L := by rw [hrKdef, hK0, pow_zero, mul_one]
    have hLu : L ≤ u := by rw [← hrK]; exact hKspec
    have hmin : min L u = L := min_eq_left hLu
    rw [hmin, ← hrK]
    have h2 : (2 : ℝ) ^ β ≥ 1 := by
      have := Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hβ0
      linarith
    calc (∑' m : ℕ, 8 * F (m + 1))
        ≤ 8 * (1 / (1 - (1 / 2 : ℝ) ^ (3 - β)) + 8 / 7) *
            (rK ^ 3 * (max a rK) ^ (-β)) := hmain
      _ ≤ 8 * (2 : ℝ) ^ β * (1 / (1 - (1 / 2 : ℝ) ^ (3 - β)) + 8 / 7) *
            (rK ^ 3 * (max a rK) ^ (-β)) := by
          have hnonneg : 0 ≤ 8 * (1 / (1 - (1 / 2 : ℝ) ^ (3 - β)) + 8 / 7) *
              (rK ^ 3 * (max a rK) ^ (-β)) := by
            refine mul_nonneg (by positivity) (mul_nonneg (by positivity)
              (Real.rpow_nonneg (by positivity) _))
          nlinarith
  · -- `K ≥ 1`: `min L u = u`, and `u < L`, `u/2 < rK ≤ u`
    have hKge : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK0
    have hLu : u < L := by
      have hprev : u < L * q ^ (K - 1) := hKmin (K - 1) (by omega)
      have hqpow : q ^ (K - 1) ≤ 1 := pow_le_one₀ hq0 hq1.le
      have hle : L * q ^ (K - 1) ≤ L := by
        simpa [mul_one] using mul_le_mul_of_nonneg_left hqpow hL.le
      linarith
    have hmin : min L u = u := min_eq_right hLu.le
    have hrKle : rK ≤ u := hKspec
    have hrKgt : u / 2 < rK := by
      have hprev : u < L * q ^ (K - 1) := hKmin (K - 1) (by omega)
      have hqprev : L * q ^ (K - 1) = 2 * rK := by
        have hKsplit : q ^ K = q ^ (K - 1) * (1 / 2) := by
          rw [show K = (K - 1) + 1 by omega, pow_succ]
          rw [hq]
          norm_num
        rw [hrKdef, hKsplit]
        ring
      linarith
    have hmax_le : max a u ≤ 2 * max a rK := by
      apply max_le
      · linarith [le_max_left a rK]
      · linarith [hrKle, le_max_right a rK]
    have hmaxpow : (max a rK) ^ (-β) ≤ (2 : ℝ) ^ β * (max a u) ^ (-β) := by
      have hMpos : 0 < max a rK := lt_of_lt_of_le ha (le_max_left a rK)
      have h1 : (2 * max a rK) ^ (-β) ≤ (max a u) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hmax_le (by linarith)
      have h2 : (2 * max a rK) ^ (-β) =
          (2 : ℝ) ^ (-β) * (max a rK) ^ (-β) := by
        rw [Real.mul_rpow (by norm_num) hMpos.le]
      rw [h2] at h1
      have hmul := mul_le_mul_of_nonneg_left h1
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) β)
      have hcancel : (2 : ℝ) ^ β * (2 : ℝ) ^ (-β) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        simp
      calc (max a rK) ^ (-β)
          = ((2 : ℝ) ^ β * (2 : ℝ) ^ (-β)) * (max a rK) ^ (-β) := by rw [hcancel, one_mul]
        _ = (2 : ℝ) ^ β * ((2 : ℝ) ^ (-β) * (max a rK) ^ (-β)) := by ring
        _ ≤ (2 : ℝ) ^ β * (max a u) ^ (-β) := hmul
    have hrpow_le : rK ^ 3 * (max a rK) ^ (-β) ≤
        (2 : ℝ) ^ β * (u ^ 3 * (max a u) ^ (-β)) := by
      have hr3 : rK ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ hrKpos.le hrKle 3
      have hMnn : 0 ≤ (max a rK) ^ (-β) := Real.rpow_nonneg (by positivity) _
      have h1 : rK ^ 3 * (max a rK) ^ (-β) ≤ u ^ 3 * (max a rK) ^ (-β) :=
        mul_le_mul_of_nonneg_right hr3 hMnn
      have h2 : u ^ 3 * (max a rK) ^ (-β) ≤ u ^ 3 * ((2 : ℝ) ^ β * (max a u) ^ (-β)) :=
        mul_le_mul_of_nonneg_left hmaxpow (by positivity)
      rw [show u ^ 3 * ((2 : ℝ) ^ β * (max a u) ^ (-β)) =
        2 ^ β * (u ^ 3 * (max a u) ^ (-β)) by ring] at h2
      exact h1.trans h2
    rw [hmin]
    calc (∑' m : ℕ, 8 * F (m + 1))
        ≤ 8 * (1 / (1 - (1 / 2 : ℝ) ^ (3 - β)) + 8 / 7) *
            (rK ^ 3 * (max a rK) ^ (-β)) := hmain
      _ ≤ 8 * (1 / (1 - (1 / 2 : ℝ) ^ (3 - β)) + 8 / 7) *
            ((2 : ℝ) ^ β * (u ^ 3 * (max a u) ^ (-β))) := by
          exact mul_le_mul_of_nonneg_left hrpow_le
            (mul_nonneg (by norm_num) hCβnn)
      _ = 8 * (2 : ℝ) ^ β * (1 / (1 - (1 / 2 : ℝ) ^ (3 - β)) + 8 / 7) *
            (u ^ 3 * (max a u) ^ (-β)) := by ring


end RieszChaos.ProofsB.S11
