module

public import RieszChaos.ProofsB.S11.Weighted.Dyadic

public import RieszChaos.ProofsB.S11.Weighted.Spatial01

/-!
# S11 spatial dyadic shell sums

Pointwise dyadic shell decomposition of `|K(x_j - ζ)|` (`shl_shell_pointwise`)
and the summation of the two-parameter `eq:twopred` bound
`min(r^3, min(c^3, r^3 c^3 / u^3))` over the spatial shells.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S7
/-- Spatial shell sum in the regime `r ≤ u`:
`∑_k spatialSummand d r u k ≤ C_d r^3 u^{-2+d}`. -/
lemma tsum_spatial_shell_le_of_le_u {d r u : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1 / 2)
    (hr : 0 < r) (hu : 0 < u) (hu1 : u < 1) (hru : r ≤ u) :
    (∑' k : ℕ, spatialSummand d r u k) ≤
      spatialShellConstant d * (r ^ 3 * u ^ (-(2 - d))) := by
  set β : ℝ := 2 - d with hβdef
  have hβ : 0 < β := by rw [hβdef]; linarith
  have hγ : 0 < 1 + d := by linarith
  have h3β : 3 - β = 1 + d := by rw [hβdef]; ring
  set R : ℝ := (1 / 2 : ℝ) ^ (-β) with hRdef
  have hR1 : 1 < R := dyadic_ratio_gt_one hβ
  have hRpos : 0 < R := by linarith
  have hsumm := summable_spatialSummand hd0 hd1 hr hu
  have hgeom : Summable (fun m : ℕ => ((1 / 2 : ℝ) ^ (1 + d)) ^ m) :=
    summable_geometric_of_lt_one (half_rpow_nonneg (1 + d)) (half_rpow_lt_one hγ)
  have hex : ∃ k : ℕ, (1 / 2 : ℝ) ^ k ≤ u := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hu (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨k, le_of_lt hk⟩
  set K : ℕ := Nat.find hex with hKdef
  have hKspec : (1 / 2 : ℝ) ^ K ≤ u := Nat.find_spec hex
  have hKmin : ∀ m < K, u < (1 / 2 : ℝ) ^ m := fun m hm => not_le.mp (Nat.find_min hex hm)
  have hRK : R ^ K ≤ R * u ^ (-β) := by
    rw [hRdef]; exact dyadic_ratio_pow_le_of_first hβ hu hu1 hKspec hKmin
  have hsplit := hsumm.sum_add_tsum_nat_add K
  rw [← hsplit]
  have hhead : (∑ k ∈ Finset.range K, spatialSummand d r u k) ≤
      r ^ 3 * R * (R ^ K / (R - 1)) := by
    have hterm : ∀ k ∈ Finset.range K, spatialSummand d r u k ≤ r ^ 3 * R * R ^ k := by
      intro k hk
      have hk_min : u < (1 / 2 : ℝ) ^ k := hKmin k (Finset.mem_range.mp hk)
      have hmin_eq := spatial_min_of_le_u (r := r) (c := ((1 / 2 : ℝ) ^ k)) (u := u)
        hr.le (by positivity) hu hru
      rw [spatialSummand, hmin_eq]
      have hratio : 1 ≤ (((1 / 2 : ℝ) ^ k) ^ 3 / u ^ 3) := by
        rw [one_le_div (by positivity)]
        exact pow_le_pow_left₀ hu.le hk_min.le 3
      rw [min_eq_left hratio, mul_one]
      have hcoeff := dyadic_coeff_eq β k
      have hβeq : -(2 - d) = -β := by rw [hβdef]
      rw [hβeq, hcoeff, ← hRdef]
      exact le_of_eq (by ring)
    calc (∑ k ∈ Finset.range K, spatialSummand d r u k)
        ≤ ∑ k ∈ Finset.range K, r ^ 3 * R * R ^ k := Finset.sum_le_sum hterm
      _ = r ^ 3 * R * ∑ k ∈ Finset.range K, R ^ k := by rw [Finset.mul_sum]
      _ ≤ r ^ 3 * R * (R ^ K / (R - 1)) := by
          exact mul_le_mul_of_nonneg_left (geom_sum_le_of_one_lt hR1 K) (by positivity)
  have hhead' : (∑ k ∈ Finset.range K, spatialSummand d r u k) ≤
      (R * (R / (R - 1))) * (r ^ 3 * u ^ (-β)) := by
    have hposR : 0 < R - 1 := by linarith
    have hdiv : R ^ K / (R - 1) ≤ (R * u ^ (-β)) / (R - 1) :=
      div_le_div_of_nonneg_right hRK hposR.le
    have hstep : r ^ 3 * R * (R ^ K / (R - 1)) ≤
        r ^ 3 * R * ((R * u ^ (-β)) / (R - 1)) :=
      mul_le_mul_of_nonneg_left hdiv (by positivity)
    refine hhead.trans (hstep.trans ?_)
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact le_of_eq (by ring)
  have htail_term : ∀ m : ℕ, spatialSummand d r u (m + K) ≤
      R * r ^ 3 * u ^ (-β) * ((1 / 2 : ℝ) ^ (1 + d)) ^ m := by
    intro m
    have hqle : (1 / 2 : ℝ) ^ (m + K) ≤ u := by
      have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) (Nat.le_add_left K m)
      exact le_trans this hKspec
    have hqnon : 0 ≤ (1 / 2 : ℝ) ^ (m + K) := by positivity
    have hmin_eq := spatial_min_of_le_u (r := r) (c := ((1 / 2 : ℝ) ^ (m + K))) (u := u)
      hr.le hqnon hu hru
    have hratio_le : (((1 / 2 : ℝ) ^ (m + K)) ^ 3 / u ^ 3) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact pow_le_pow_left₀ hqnon hqle 3
    have hstep1 : spatialSummand d r u (m + K) =
        ((1 / 2 : ℝ) ^ (m + K + 1)) ^ (-(2 - d)) *
          (r ^ 3 * (((1 / 2 : ℝ) ^ (m + K)) ^ 3 / u ^ 3)) := by
      unfold spatialSummand
      rw [hmin_eq, min_eq_right hratio_le]
    have hcoeff := dyadic_coeff_eq β (m + K)
    have hβeq : -(2 - d) = -β := by rw [hβdef]
    have hstep2 : ((1 / 2 : ℝ) ^ (m + K + 1)) ^ (-(2 - d)) *
          (r ^ 3 * (((1 / 2 : ℝ) ^ (m + K)) ^ 3 / u ^ 3)) =
        R * R ^ (m + K) * (r ^ 3 * (((1 / 2 : ℝ) ^ (m + K)) ^ 3 / u ^ 3)) := by
      rw [hβeq, hcoeff, ← hRdef]
    have hqKpow : ((1 / 2 : ℝ) ^ (1 + d)) ^ K ≤ u ^ (1 + d) :=
      half_rpow_pow_le hγ hu hKspec
    have hqpow_split : (1 / 2 : ℝ) ^ (m + K) = (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ K := by
      rw [pow_add]
    have hpowcube : ((1 / 2 : ℝ) ^ (m + K)) ^ 3 =
        ((1 / 2 : ℝ) ^ 3) ^ m * ((1 / 2 : ℝ) ^ 3) ^ K := by
      have hc1 : (((1 / 2 : ℝ) ^ m) ^ 3) = (1 / 8 : ℝ) ^ m := half_pow_cube m
      have hc2 : (((1 / 2 : ℝ) ^ K) ^ 3) = (1 / 8 : ℝ) ^ K := half_pow_cube K
      have hc3 : ((1 / 2 : ℝ) ^ 3) ^ m = (1 / 8 : ℝ) ^ m := by
        rw [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]
      have hc4 : ((1 / 2 : ℝ) ^ 3) ^ K = (1 / 8 : ℝ) ^ K := by
        rw [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]
      rw [hqpow_split, mul_pow, hc1, hc2, hc3, hc4]
    have hRq : R * (1 / 2 : ℝ) ^ 3 = (1 / 2 : ℝ) ^ (1 + d) := by
      rw [← h3β, hRdef]; exact dyadic_ratio_mul_cube β
    have hcombine : R * R ^ (m + K) *
        (r ^ 3 * (((1 / 2 : ℝ) ^ (m + K)) ^ 3 / u ^ 3)) =
        R * r ^ 3 * (((R * (1 / 2 : ℝ) ^ 3) ^ m) *
          ((R * (1 / 2 : ℝ) ^ 3) ^ K)) / u ^ 3 := by
      rw [pow_add, hpowcube, mul_pow]
      ring
    have hle1 : ((R * (1 / 2 : ℝ) ^ 3) ^ m) * ((R * (1 / 2 : ℝ) ^ 3) ^ K) ≤
        ((1 / 2 : ℝ) ^ (1 + d)) ^ m * u ^ (1 + d) := by
      rw [hRq]
      exact mul_le_mul_of_nonneg_left hqKpow (pow_nonneg (by positivity) m)
    have hupow : u ^ (1 + d) = u ^ 3 * u ^ (-β) := by
      rw [← Real.rpow_natCast u 3, ← Real.rpow_add hu]
      congr 1
      rw [hβdef]; ring
    have hle2 : R * r ^ 3 *
        (((1 / 2 : ℝ) ^ (1 + d)) ^ m * u ^ (1 + d)) / u ^ 3 =
        R * r ^ 3 * u ^ (-β) * ((1 / 2 : ℝ) ^ (1 + d)) ^ m := by
      rw [hupow]
      field_simp
    rw [hstep1, hstep2]
    calc R * R ^ (m + K) * (r ^ 3 * (((1 / 2 : ℝ) ^ (m + K)) ^ 3 / u ^ 3))
        = R * r ^ 3 * (((R * (1 / 2 : ℝ) ^ 3) ^ m) *
            ((R * (1 / 2 : ℝ) ^ 3) ^ K)) / u ^ 3 := hcombine
      _ ≤ R * r ^ 3 * (((1 / 2 : ℝ) ^ (1 + d)) ^ m * u ^ (1 + d)) / u ^ 3 := by
          have hmul : R * r ^ 3 * (((R * (1 / 2 : ℝ) ^ 3) ^ m) *
              ((R * (1 / 2 : ℝ) ^ 3) ^ K)) ≤
              R * r ^ 3 * (((1 / 2 : ℝ) ^ (1 + d)) ^ m * u ^ (1 + d)) :=
            mul_le_mul_of_nonneg_left hle1 (by positivity)
          exact div_le_div_of_nonneg_right hmul (by positivity)
      _ = R * r ^ 3 * u ^ (-β) * ((1 / 2 : ℝ) ^ (1 + d)) ^ m := hle2
  have htail : (∑' m : ℕ, spatialSummand d r u (m + K)) ≤
      R * r ^ 3 * u ^ (-β) * (1 - (1 / 2 : ℝ) ^ (1 + d))⁻¹ := by
    have htail_summ : Summable (fun m : ℕ => spatialSummand d r u (m + K)) :=
      (summable_nat_add_iff K).2 hsumm
    have hle := htail_summ.tsum_le_tsum (fun m => htail_term m)
      (hgeom.mul_left (R * r ^ 3 * u ^ (-β)))
    calc (∑' m : ℕ, spatialSummand d r u (m + K))
        ≤ ∑' m : ℕ, R * r ^ 3 * u ^ (-β) * ((1 / 2 : ℝ) ^ (1 + d)) ^ m := hle
      _ = R * r ^ 3 * u ^ (-β) * ∑' m : ℕ, ((1 / 2 : ℝ) ^ (1 + d)) ^ m := tsum_mul_left
      _ = R * r ^ 3 * u ^ (-β) * (1 - (1 / 2 : ℝ) ^ (1 + d))⁻¹ := by
          rw [tsum_geometric_of_lt_one (half_rpow_nonneg (1 + d)) (half_rpow_lt_one hγ)]
  have htail' : (∑' m : ℕ, spatialSummand d r u (m + K)) ≤
      (R * (1 / (1 - (1 / 2 : ℝ) ^ (1 + d)))) * (r ^ 3 * u ^ (-β)) := by
    refine htail.trans ?_
    exact le_of_eq (by ring)
  calc (∑ k ∈ Finset.range K, spatialSummand d r u k) +
        (∑' m : ℕ, spatialSummand d r u (m + K))
      ≤ (R * (R / (R - 1))) * (r ^ 3 * u ^ (-β)) +
          (R * (1 / (1 - (1 / 2 : ℝ) ^ (1 + d)))) * (r ^ 3 * u ^ (-β)) :=
        add_le_add hhead' htail'
    _ = spatialShellConstant d * (r ^ 3 * u ^ (-(2 - d))) := by
        have hRdef' : R = (1 / 2 : ℝ) ^ (-(2 - d)) := by rw [hRdef, hβdef]
        simp only [spatialShellConstant]
        rw [← hRdef']
        ring

/-- Spatial shell sum in the regime `u ≤ r`:
`∑_k spatialSummand d r u k ≤ C_d r^{1+d}`. -/
lemma tsum_spatial_shell_le_of_ge_u {d r u : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1 / 2)
    (hr : 0 < r) (hr1 : r < 1) (hu : 0 < u) (hur : u ≤ r) :
    (∑' k : ℕ, spatialSummand d r u k) ≤
      spatialShellConstant d * r ^ (1 + d) := by
  set β : ℝ := 2 - d with hβdef
  have hβ : 0 < β := by rw [hβdef]; linarith
  have hγ : 0 < 1 + d := by linarith
  have h3β : 3 - β = 1 + d := by rw [hβdef]; ring
  set R : ℝ := (1 / 2 : ℝ) ^ (-β) with hRdef
  have hR1 : 1 < R := dyadic_ratio_gt_one hβ
  have hRpos : 0 < R := by linarith
  have hsumm := summable_spatialSummand hd0 hd1 hr hu
  have hgeom : Summable (fun m : ℕ => ((1 / 2 : ℝ) ^ (1 + d)) ^ m) :=
    summable_geometric_of_lt_one (half_rpow_nonneg (1 + d)) (half_rpow_lt_one hγ)
  have hex : ∃ k : ℕ, (1 / 2 : ℝ) ^ k ≤ r := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨k, le_of_lt hk⟩
  set K : ℕ := Nat.find hex with hKdef
  have hKspec : (1 / 2 : ℝ) ^ K ≤ r := Nat.find_spec hex
  have hKmin : ∀ m < K, r < (1 / 2 : ℝ) ^ m := fun m hm => not_le.mp (Nat.find_min hex hm)
  have hRK : R ^ K ≤ R * r ^ (-β) := by
    rw [hRdef]; exact dyadic_ratio_pow_le_of_first hβ hr hr1 hKspec hKmin
  have hsplit := hsumm.sum_add_tsum_nat_add K
  rw [← hsplit]
  have hhead : (∑ k ∈ Finset.range K, spatialSummand d r u k) ≤
      r ^ 3 * R * (R ^ K / (R - 1)) := by
    have hterm : ∀ k ∈ Finset.range K, spatialSummand d r u k ≤ r ^ 3 * R * R ^ k := by
      intro k hk
      have hk_min : r < (1 / 2 : ℝ) ^ k := hKmin k (Finset.mem_range.mp hk)
      have hmin_eq := spatial_min_of_ge_u (r := r) (c := ((1 / 2 : ℝ) ^ k)) (u := u)
        hr.le (by positivity) hu hur
      rw [spatialSummand, hmin_eq]
      have hqge : r ^ 3 ≤ (((1 / 2 : ℝ) ^ k) ^ 3) :=
        pow_le_pow_left₀ hr.le hk_min.le 3
      rw [min_eq_left hqge]
      have hcoeff := dyadic_coeff_eq β k
      have hβeq : -(2 - d) = -β := by rw [hβdef]
      rw [hβeq, hcoeff, ← hRdef]
      exact le_of_eq (by ring)
    calc (∑ k ∈ Finset.range K, spatialSummand d r u k)
        ≤ ∑ k ∈ Finset.range K, r ^ 3 * R * R ^ k := Finset.sum_le_sum hterm
      _ = r ^ 3 * R * ∑ k ∈ Finset.range K, R ^ k := by rw [Finset.mul_sum]
      _ ≤ r ^ 3 * R * (R ^ K / (R - 1)) := by
          exact mul_le_mul_of_nonneg_left (geom_sum_le_of_one_lt hR1 K) (by positivity)
  have hhead' : (∑ k ∈ Finset.range K, spatialSummand d r u k) ≤
      (R * (R / (R - 1))) * r ^ (1 + d) := by
    have hposR : 0 < R - 1 := by linarith
    have hdiv : R ^ K / (R - 1) ≤ (R * r ^ (-β)) / (R - 1) :=
      div_le_div_of_nonneg_right hRK hposR.le
    have hstep : r ^ 3 * R * (R ^ K / (R - 1)) ≤
        r ^ 3 * R * ((R * r ^ (-β)) / (R - 1)) :=
      mul_le_mul_of_nonneg_left hdiv (by positivity)
    refine hhead.trans (hstep.trans ?_)
    refine le_of_eq ?_
    have hpow : r ^ 3 * r ^ (-β) = r ^ (1 + d) := by
      have h3r : r ^ (3 : ℝ) = r ^ 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [← h3r, ← Real.rpow_add hr]
      have hexp : (3 : ℝ) + -β = 1 + d := by rw [hβdef]; ring
      rw [hexp]
    calc r ^ 3 * R * ((R * r ^ (-β)) / (R - 1)) =
          (r ^ 3 * r ^ (-β)) * (R * (R / (R - 1))) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; ring
      _ = r ^ (1 + d) * (R * (R / (R - 1))) := by rw [hpow]
      _ = (R * (R / (R - 1))) * r ^ (1 + d) := by ring
  have htail_term : ∀ m : ℕ, spatialSummand d r u (m + K) ≤
      R * r ^ (1 + d) * ((1 / 2 : ℝ) ^ (1 + d)) ^ m := by
    intro m
    have hqle : (1 / 2 : ℝ) ^ (m + K) ≤ r := by
      have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1) (Nat.le_add_left K m)
      exact le_trans this hKspec
    have hqnon : 0 ≤ (1 / 2 : ℝ) ^ (m + K) := by positivity
    have hmin_eq := spatial_min_of_ge_u (r := r) (c := ((1 / 2 : ℝ) ^ (m + K))) (u := u)
      hr.le hqnon hu hur
    have hle : (((1 / 2 : ℝ) ^ (m + K)) ^ 3) ≤ r ^ 3 :=
      pow_le_pow_left₀ hqnon hqle 3
    have hstep1 : spatialSummand d r u (m + K) =
        ((1 / 2 : ℝ) ^ (m + K + 1)) ^ (-(2 - d)) * (((1 / 2 : ℝ) ^ (m + K)) ^ 3) := by
      unfold spatialSummand
      rw [hmin_eq, min_eq_right hle]
    have hcoeff := dyadic_coeff_eq β (m + K)
    have hβeq : -(2 - d) = -β := by rw [hβdef]
    have hstep2 : ((1 / 2 : ℝ) ^ (m + K + 1)) ^ (-(2 - d)) * (((1 / 2 : ℝ) ^ (m + K)) ^ 3) =
        R * R ^ (m + K) * (((1 / 2 : ℝ) ^ (m + K)) ^ 3) := by
      rw [hβeq, hcoeff, ← hRdef]
    have hqpowcube : ((1 / 2 : ℝ) ^ (m + K)) ^ 3 =
        ((1 / 2 : ℝ) ^ 3) ^ m * ((1 / 2 : ℝ) ^ 3) ^ K := by
      have hc1 : (((1 / 2 : ℝ) ^ m) ^ 3) = (1 / 8 : ℝ) ^ m := half_pow_cube m
      have hc2 : (((1 / 2 : ℝ) ^ K) ^ 3) = (1 / 8 : ℝ) ^ K := half_pow_cube K
      have hc3 : ((1 / 2 : ℝ) ^ 3) ^ m = (1 / 8 : ℝ) ^ m := by
        rw [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]
      have hc4 : ((1 / 2 : ℝ) ^ 3) ^ K = (1 / 8 : ℝ) ^ K := by
        rw [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]
      rw [pow_add, mul_pow, hc1, hc2, hc3, hc4]
    have hRq : R * (1 / 2 : ℝ) ^ 3 = (1 / 2 : ℝ) ^ (1 + d) := by
      rw [← h3β, hRdef]; exact dyadic_ratio_mul_cube β
    have hRq_pow : ∀ n : ℕ, (R * (1 / 2 : ℝ) ^ 3) ^ n = ((1 / 2 : ℝ) ^ (1 + d)) ^ n := by
      intro n; rw [hRq]
    have hcombine : R * R ^ (m + K) * (((1 / 2 : ℝ) ^ (m + K)) ^ 3) =
        R * ((R * (1 / 2 : ℝ) ^ 3) ^ m * ((R * (1 / 2 : ℝ) ^ 3) ^ K)) := by
      rw [pow_add, hqpowcube, mul_pow]
      ring
    have hqK3 : ((1 / 2 : ℝ) ^ (1 + d)) ^ K ≤ r ^ (1 + d) :=
      half_rpow_pow_le hγ hr hKspec
    rw [hstep1, hstep2]
    calc R * R ^ (m + K) * (((1 / 2 : ℝ) ^ (m + K)) ^ 3)
        = R * ((R * (1 / 2 : ℝ) ^ 3) ^ m * ((R * (1 / 2 : ℝ) ^ 3) ^ K)) := hcombine
      _ = R * (((1 / 2 : ℝ) ^ (1 + d)) ^ m * ((1 / 2 : ℝ) ^ (1 + d)) ^ K) := by
          rw [hRq_pow, hRq_pow]
      _ ≤ R * (((1 / 2 : ℝ) ^ (1 + d)) ^ m * r ^ (1 + d)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hqK3 (pow_nonneg (by positivity) m)) (by positivity)
      _ = R * r ^ (1 + d) * ((1 / 2 : ℝ) ^ (1 + d)) ^ m := by ring
  have htail : (∑' m : ℕ, spatialSummand d r u (m + K)) ≤
      R * r ^ (1 + d) * (1 - (1 / 2 : ℝ) ^ (1 + d))⁻¹ := by
    have htail_summ : Summable (fun m : ℕ => spatialSummand d r u (m + K)) :=
      (summable_nat_add_iff K).2 hsumm
    have hle := htail_summ.tsum_le_tsum (fun m => htail_term m)
      (hgeom.mul_left (R * r ^ (1 + d)))
    calc (∑' m : ℕ, spatialSummand d r u (m + K))
        ≤ ∑' m : ℕ, R * r ^ (1 + d) * ((1 / 2 : ℝ) ^ (1 + d)) ^ m := hle
      _ = R * r ^ (1 + d) * ∑' m : ℕ, ((1 / 2 : ℝ) ^ (1 + d)) ^ m := tsum_mul_left
      _ = R * r ^ (1 + d) * (1 - (1 / 2 : ℝ) ^ (1 + d))⁻¹ := by
          rw [tsum_geometric_of_lt_one (half_rpow_nonneg (1 + d)) (half_rpow_lt_one hγ)]
  have htail' : (∑' m : ℕ, spatialSummand d r u (m + K)) ≤
      (R * (1 / (1 - (1 / 2 : ℝ) ^ (1 + d)))) * r ^ (1 + d) := by
    refine htail.trans ?_
    exact le_of_eq (by ring)
  calc (∑ k ∈ Finset.range K, spatialSummand d r u k) +
        (∑' m : ℕ, spatialSummand d r u (m + K))
      ≤ (R * (R / (R - 1))) * r ^ (1 + d) +
          (R * (1 / (1 - (1 / 2 : ℝ) ^ (1 + d)))) * r ^ (1 + d) :=
        add_le_add hhead' htail'
    _ = spatialShellConstant d * r ^ (1 + d) := by
        have hRdef' : R = (1 / 2 : ℝ) ^ (-(2 - d)) := by rw [hRdef, hβdef]
        simp only [spatialShellConstant]
        rw [← hRdef']
        ring


end RieszChaos.ProofsB.S11
