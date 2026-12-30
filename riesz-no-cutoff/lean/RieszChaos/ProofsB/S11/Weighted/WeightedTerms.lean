module

public import RieszChaos.ProofsB.S11.Weighted.WeightedAux

/-!
# S11 force-weighted estimate: per-term bounds and the d = 0 double sum
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S7

lemma termA_two_le {d a u M R : ℝ} (hd0 : 0 ≤ d) (ha : 0 < a) (hR : 0 < R)
    (hu : 0 < u) (huM : u ≤ M) (hM2R : M ≤ 2 * R) :
    u ^ (-(2 - d)) * (u ^ 3 * M ^ (-(2 - d))) ≤
      ((2 : ℝ) ^ d * R ^ d) * M ^ (-1 + d) := by
  have hMpos : 0 < M := lt_of_lt_of_le hu huM
  have hMsplit : M ^ (-(2 - d)) = M ^ (-1 + d) * M ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hMpos]
    congr 1
    ring
  have h3 : u ^ 3 = u ^ (3 : ℝ) := (Real.rpow_natCast u 3).symm
  have husplit : u ^ (-(2 - d)) * u ^ 3 = u ^ (1 + d) := by
    rw [h3, ← Real.rpow_add hu]
    congr 1
    ring
  have husplit2 : u ^ (1 + d) = u ^ d * u := by
    have h : u ^ (d + 1) = u ^ d * u ^ (1 : ℝ) := Real.rpow_add hu d 1
    rw [Real.rpow_one] at h
    have hd1 : d + 1 = 1 + d := by ring
    rwa [hd1] at h
  have hM2R' : (2 * R) ^ d = (2 : ℝ) ^ d * R ^ d := by
    rw [Real.mul_rpow (by norm_num) hR.le]
  have hud : u ^ d ≤ (2 : ℝ) ^ d * R ^ d := by
    have h := Real.rpow_le_rpow hu.le (by linarith : u ≤ 2 * R) hd0
    rwa [hM2R'] at h
  have hratio : u / M ≤ 1 := by
    rw [div_le_one hMpos]
    exact huM
  have hratio_nn : 0 ≤ u / M := by positivity
  calc u ^ (-(2 - d)) * (u ^ 3 * M ^ (-(2 - d)))
      = (u ^ (-(2 - d)) * u ^ 3) * M ^ (-(2 - d)) := by ring
    _ = u ^ (1 + d) * M ^ (-(2 - d)) := by rw [husplit]
    _ = (u ^ d * u) * (M ^ (-1 + d) * M ^ (-1 : ℝ)) := by rw [husplit2, hMsplit]
    _ = M ^ (-1 + d) * (u ^ d * (u / M)) := by
        rw [Real.rpow_neg_one]
        field_simp [hMpos.ne']
    _ ≤ M ^ (-1 + d) * (u ^ d * 1) := by gcongr
    _ = M ^ (-1 + d) * u ^ d := by ring
    _ ≤ M ^ (-1 + d) * ((2 : ℝ) ^ d * R ^ d) :=
        mul_le_mul_of_nonneg_left hud (Real.rpow_nonneg hMpos.le _)
    _ = ((2 : ℝ) ^ d * R ^ d) * M ^ (-1 + d) := by ring

lemma termB_two_le {d u M R : ℝ} (hd0 : 0 ≤ d) (hR : 0 < R)
    (hu : 0 < u) (huM : u ≤ M) (hM2R : M ≤ 2 * R) :
    M ^ ((1 + d) - (2 - d)) ≤
      ((2 : ℝ) ^ d * R ^ d) * M ^ (-1 + d) := by
  have hMpos : 0 < M := lt_of_lt_of_le hu huM
  have hexp : (1 + d) - (2 - d) = (-1 + d) + d := by ring
  have hM2R' : (2 * R) ^ d = (2 : ℝ) ^ d * R ^ d := by
    rw [Real.mul_rpow (by norm_num) hR.le]
  have hMd : M ^ d ≤ (2 : ℝ) ^ d * R ^ d := by
    have h := Real.rpow_le_rpow hMpos.le hM2R hd0
    rwa [hM2R'] at h
  rw [hexp, Real.rpow_add hMpos]
  calc M ^ (-1 + d) * M ^ d
      ≤ M ^ (-1 + d) * ((2 : ℝ) ^ d * R ^ d) :=
        mul_le_mul_of_nonneg_left hMd (Real.rpow_nonneg hMpos.le _)
    _ = ((2 : ℝ) ^ d * R ^ d) * M ^ (-1 + d) := by ring

lemma termA_three_le {d u M R : ℝ} (hd0 : 0 ≤ d) (hR : 0 < R)
    (hu : 0 < u) (huM : u ≤ M) (hM2R : M ≤ 2 * R) :
    u * (u ^ (-(2 - d)) * (u ^ 3 * M ^ (-(3 - d)))) ≤
      ((2 : ℝ) ^ d * R ^ d) * M ^ (-1 + d) := by
  have hMpos : 0 < M := lt_of_lt_of_le hu huM
  have hMsplit : M ^ (-(3 - d)) = M ^ (-1 + d) * M ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hMpos]
    congr 1
    ring
  have hMneg2 : M ^ (-2 : ℝ) = M⁻¹ * M⁻¹ := by
    have h : M ^ (-2 : ℝ) = M ^ ((-1 : ℝ) + (-1 : ℝ)) := by
      congr 1; ring
    rw [h, Real.rpow_add hMpos, Real.rpow_neg_one]
  have h3 : u ^ 3 = u ^ (3 : ℝ) := (Real.rpow_natCast u 3).symm
  have husplit : u ^ (-(2 - d)) * u ^ 3 = u ^ (1 + d) := by
    rw [h3, ← Real.rpow_add hu]
    congr 1
    ring
  have hu2d : u * u ^ (1 + d) = u ^ (2 + d) := by
    have h : u ^ ((1 : ℝ) + (1 + d)) = u ^ (1 : ℝ) * u ^ (1 + d) :=
      Real.rpow_add hu 1 (1 + d)
    rw [Real.rpow_one] at h
    have hexp : (1 : ℝ) + (1 + d) = 2 + d := by ring
    rw [hexp] at h
    exact h.symm
  have hu2 : u ^ (2 + d) = u ^ d * u ^ 2 := by
    have h : u ^ (d + 2) = u ^ d * u ^ (2 : ℝ) := Real.rpow_add hu d 2
    rw [Real.rpow_two] at h
    have hexp : d + 2 = 2 + d := by ring
    rw [hexp] at h
    exact h
  have hM2R' : (2 * R) ^ d = (2 : ℝ) ^ d * R ^ d := by
    rw [Real.mul_rpow (by norm_num) hR.le]
  have hud : u ^ d ≤ (2 : ℝ) ^ d * R ^ d := by
    have h := Real.rpow_le_rpow hu.le (by linarith : u ≤ 2 * R) hd0
    rwa [hM2R'] at h
  have hratio : u / M ≤ 1 := by
    rw [div_le_one hMpos]
    exact huM
  have hratio_nn : 0 ≤ u / M := by positivity
  have hratio2 : (u / M) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u / M)]
  calc u * (u ^ (-(2 - d)) * (u ^ 3 * M ^ (-(3 - d))))
      = (u * (u ^ (-(2 - d)) * u ^ 3)) * M ^ (-(3 - d)) := by ring
    _ = u ^ (2 + d) * M ^ (-(3 - d)) := by rw [husplit, hu2d]
    _ = (u ^ d * u ^ 2) * (M ^ (-1 + d) * M ^ (-2 : ℝ)) := by rw [hu2, hMsplit]
    _ = M ^ (-1 + d) * (u ^ d * (u / M) ^ 2) := by
        rw [hMneg2]
        field_simp [hMpos.ne']
    _ ≤ M ^ (-1 + d) * (u ^ d * 1) := by gcongr
    _ = M ^ (-1 + d) * u ^ d := by ring
    _ ≤ M ^ (-1 + d) * ((2 : ℝ) ^ d * R ^ d) :=
        mul_le_mul_of_nonneg_left hud (Real.rpow_nonneg hMpos.le _)
    _ = ((2 : ℝ) ^ d * R ^ d) * M ^ (-1 + d) := by ring

lemma termB_three_le {d u M R : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1 / 2)
    (hR : 0 < R) (hu : 0 < u) (huM : u ≤ M) (hM2R : M ≤ 2 * R) :
    u * M ^ ((1 + d) - (3 - d)) ≤
      ((2 : ℝ) ^ d * R ^ d) * M ^ (-1 + d) := by
  have hMpos : 0 < M := lt_of_lt_of_le hu huM
  have hexp : (1 + d) - (3 - d) = (-1 + d) + (-1 + d) := by ring
  have hmul : M ^ ((1 + d) - (3 - d)) =
      M ^ (-1 + d) * M ^ (-1 + d) := by
    rw [hexp, Real.rpow_add hMpos]
  have hexpneg : -1 + d ≤ 0 := by linarith
  have hMle : M ^ (-1 + d) ≤ u ^ (-1 + d) :=
    Real.rpow_le_rpow_of_nonpos hu huM hexpneg
  have hucomb : u * u ^ (-1 + d) = u ^ d := by
    have h : u ^ ((1 : ℝ) + (-1 + d)) = u ^ (1 : ℝ) * u ^ (-1 + d) :=
      Real.rpow_add hu 1 (-1 + d)
    rw [Real.rpow_one] at h
    have hexp' : (1 : ℝ) + (-1 + d) = d := by ring
    rw [hexp'] at h
    exact h.symm
  have hM2R' : (2 * R) ^ d = (2 : ℝ) ^ d * R ^ d := by
    rw [Real.mul_rpow (by norm_num) hR.le]
  have hud : u ^ d ≤ (2 : ℝ) ^ d * R ^ d := by
    have h := Real.rpow_le_rpow hu.le (by linarith : u ≤ 2 * R) hd0
    rwa [hM2R'] at h
  calc u * M ^ ((1 + d) - (3 - d))
      = M ^ (-1 + d) * (u * M ^ (-1 + d)) := by rw [hmul]; ring
    _ ≤ M ^ (-1 + d) * (u * u ^ (-1 + d)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMle hu.le)
          (Real.rpow_nonneg hMpos.le _)
    _ = M ^ (-1 + d) * u ^ d := by rw [hucomb]
    _ ≤ M ^ (-1 + d) * ((2 : ℝ) ^ d * R ^ d) :=
        mul_le_mul_of_nonneg_left hud (Real.rpow_nonneg hMpos.le _)
    _ = ((2 : ℝ) ^ d * R ^ d) * M ^ (-1 + d) := by ring

/-- Basic comparison of `max a u` powers with the target scale. -/
lemma max_rpow_le_target {a u d : ℝ} (ha : 0 < a) (hu : 0 < u) (hd1 : d < 1 / 2) :
    (max a u) ^ (-1 + d) ≤
      (2 : ℝ) ^ (1 - d) * (a + u) ^ (-1 + d) := by
  set M : ℝ := max a u with hM
  have hMge_a : a ≤ M := by rw [hM]; exact le_max_left _ _
  have hMge_u : u ≤ M := by rw [hM]; exact le_max_right _ _
  have hMpos : 0 < M := lt_of_lt_of_le ha hMge_a
  have hsum_pos : 0 < a + u := by linarith
  have hub : a + u ≤ 2 * M := by linarith
  have hexp : -1 + d ≤ 0 := by linarith
  have hbase : (2 * M) ^ (-1 + d) ≤ (a + u) ^ (-1 + d) :=
    Real.rpow_le_rpow_of_nonpos hsum_pos hub hexp
  have hMsplit : M ^ (-1 + d) =
      (2 : ℝ) ^ (1 - d) * (2 * M) ^ (-1 + d) := by
    have hmul : (2 * M) ^ (-1 + d) =
        (2 : ℝ) ^ (-1 + d) * M ^ (-1 + d) :=
      Real.mul_rpow (by norm_num) hMpos.le
    rw [hmul]
    have htwo : (2 : ℝ) ^ (1 - d) * (2 : ℝ) ^ (-1 + d) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have hzero : (1 - d) + (-1 + d) = 0 := by ring
      rw [hzero, Real.rpow_zero]
    calc M ^ (-1 + d) = 1 * M ^ (-1 + d) := by ring
      _ = ((2 : ℝ) ^ (1 - d) * (2 : ℝ) ^ (-1 + d)) * M ^ (-1 + d) := by rw [htwo]
      _ = (2 : ℝ) ^ (1 - d) * ((2 : ℝ) ^ (-1 + d) * M ^ (-1 + d)) := by ring
  rw [hMsplit]
  exact mul_le_mul_of_nonneg_left hbase
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)

/-- Summability of the shifted dyadic double sums for any positive kernel
exponent `β`. -/
lemma weighted_double_sum_le_three
    {d a L u : ℝ} (hd : d = 0)
    (ha : 0 < a) (hL : 0 < L) (hL1 : L < 1) (hu : 0 < u) (hu1 : u < 1) :
    (∑' j : ℕ, (a + L * (1 / 2 : ℝ) ^ (j + 1)) ^ (-(3 : ℝ)) *
      (∑' k : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ j) u k)) ≤
      spatialShellConstant d *
        (u ^ (-(2 - d)) *
            (8 * (if min L u ≤ a then (8 / 7 : ℝ) * (min L u / a) ^ 3
              else 4 * (1 + Real.log (min L u / a)))) +
          ((2 : ℝ) ^ (3 : ℝ) * ((1 - (2 : ℝ) ^ ((1 + d) - (3 : ℝ)))⁻¹ +
              (1 - (1 / 2 : ℝ) ^ (1 + d))⁻¹)) *
            (max a u) ^ ((1 + d) - (3 : ℝ))) := by
  have hd0 : 0 ≤ d := by rw [hd]
  have hd1 : d < 1 / 2 := by rw [hd]; norm_num
  have htail : 1 + d < (3 : ℝ) := by rw [hd]; norm_num
  set q : ℝ := 1 / 2 with hq
  have hq0 : (0 : ℝ) ≤ q := by rw [hq]; norm_num
  have hq1 : q < (1 : ℝ) := by rw [hq]; norm_num
  set Csp : ℝ := spatialShellConstant d with hCsp
  have hCsp_nn : 0 ≤ Csp := by rw [hCsp]; exact spatialShellConstant_nonneg hd0 hd1
  set r : ℕ → ℝ := fun j => L * q ^ j with hr
  set rv : ℕ → ℝ := fun j => (a + L * q ^ (j + 1)) ^ (-(3 : ℝ)) with hrv
  set W : ℕ → ℝ := fun j => ∑' k : ℕ, spatialSummand d (r j) u k with hW
  have hrpos : ∀ j, 0 < r j := fun j => mul_pos hL (pow_pos (by rw [hq]; norm_num) j)
  have hrlt1 : ∀ j, r j < 1 := by
    intro j
    have hqle : q ^ j ≤ 1 := pow_le_one₀ hq0 hq1.le
    have hle : r j ≤ L := by
      rw [hr]
      simpa [mul_one] using mul_le_mul_of_nonneg_left hqle hL.le
    linarith
  have hrv_nonneg : ∀ j, 0 ≤ rv j := by
    intro j; rw [hrv]; exact Real.rpow_nonneg (by positivity) _
  have hW_nonneg : ∀ j, 0 ≤ W j := by
    intro j; rw [hW]; exact tsum_nonneg fun k => spatialSummand_nonneg (hrpos j).le hu k
  -- bound each spatial sum
  have hWb : ∀ j, W j ≤
      Csp * (if r j ≤ u then r j ^ 3 * u ^ (-(2 - d)) else r j ^ (1 + d)) := by
    intro j
    by_cases hju : r j ≤ u
    · have h := tsum_spatial_shell_le_of_le_u (d := d) (r := r j) (u := u)
        hd0 hd1 (hrpos j) hu hu1 hju
      rw [if_pos hju]
      exact h.trans_eq (by rw [hCsp])
    · have hju' : u ≤ r j := le_of_not_ge hju
      have h := tsum_spatial_shell_le_of_ge_u (d := d) (r := r j) (u := u)
        hd0 hd1 (hrpos j) (hrlt1 j) hu hju'
      rw [if_neg hju]
      exact h.trans_eq (by rw [hCsp])
  -- tail exponent decomposition
  set A : ℕ → ℝ := fun j => if r j ≤ u then rv j * r j ^ 3 else 0 with hA
  set B : ℕ → ℝ := fun j => if u < r j then rv j * r j ^ (1 + d) else 0 with hB
  set g : ℕ → ℝ := fun j => u ^ (-(2 - d)) * A j + B j with hg
  have hA_nn : ∀ j, 0 ≤ A j := by
    intro j
    by_cases h : r j ≤ u
    · simp only [hA, if_pos h]
      exact mul_nonneg (hrv_nonneg j) (pow_nonneg (hrpos j).le 3)
    · simp only [hA, if_neg h]
      exact le_rfl
  have hB_nn : ∀ j, 0 ≤ B j := by
    intro j
    by_cases h : u < r j
    · simp only [hB, if_pos h]
      exact mul_nonneg (hrv_nonneg j) (Real.rpow_nonneg (hrpos j).le _)
    · simp only [hB, if_neg h]
      exact le_rfl
  have hg_nn : ∀ j, 0 ≤ g j := by
    intro j; rw [hg]
    have hu_nn : 0 ≤ u ^ (-(2 - d)) := Real.rpow_nonneg hu.le _
    exact add_nonneg (mul_nonneg hu_nn (hA_nn j)) (hB_nn j)
  -- summability of a geometric majorant
  have hgeom1 : Summable (fun j : ℕ => (1 / 8 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hgeom2 : Summable (fun j : ℕ => (q ^ (1 + d)) ^ j) := by
    apply summable_geometric_of_lt_one (half_rpow_nonneg (1 + d))
    exact half_rpow_lt_one (by linarith)
  have hA_summ : Summable A := by
    refine Summable.of_nonneg_of_le (f := fun j : ℕ =>
      (a ^ (-(3 : ℝ)) * L ^ 3) * (1 / 8 : ℝ) ^ j) (fun j => hA_nn j) (fun j => ?_)
      (hgeom1.mul_left _)
    simp only [hA]
    by_cases h : r j ≤ u
    · rw [if_pos h]
      have hrvle : rv j ≤ a ^ (-(3 : ℝ)) := by
        rw [hrv]
        exact Real.rpow_le_rpow_of_nonpos ha (by
          have : 0 ≤ L * q ^ (j + 1) := mul_nonneg hL.le (pow_nonneg hq0 _)
          linarith) (by linarith)
      have hr3 : r j ^ 3 = L ^ 3 * (1 / 8 : ℝ) ^ j := by
        rw [hr, mul_pow, ← half_pow_cube]
      rw [hr3]
      calc rv j * (L ^ 3 * (1 / 8 : ℝ) ^ j)
          ≤ a ^ (-(3 : ℝ)) * (L ^ 3 * (1 / 8 : ℝ) ^ j) :=
            mul_le_mul_of_nonneg_right hrvle (by positivity)
        _ = (a ^ (-(3 : ℝ)) * L ^ 3) * (1 / 8 : ℝ) ^ j := by ring
    · rw [if_neg h]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ha.le _) (pow_nonneg hL.le 3))
        (pow_nonneg (by norm_num) j)
  have hB_summ : Summable B := by
    refine Summable.of_nonneg_of_le (f := fun j : ℕ =>
      (a ^ (-(3 : ℝ)) * L ^ (1 + d)) * (q ^ (1 + d)) ^ j) (fun j => hB_nn j) (fun j => ?_)
      (hgeom2.mul_left _)
    simp only [hB]
    by_cases h : u < r j
    · rw [if_pos h]
      have hrvle : rv j ≤ a ^ (-(3 : ℝ)) := by
        rw [hrv]
        exact Real.rpow_le_rpow_of_nonpos ha (by
          have : 0 ≤ L * q ^ (j + 1) := mul_nonneg hL.le (pow_nonneg hq0 _)
          linarith) (by linarith)
      have hpow : r j ^ (1 + d) = L ^ (1 + d) * (q ^ (1 + d)) ^ j := by
        rw [hr, Real.mul_rpow hL.le (pow_nonneg hq0 j), half_pow_rpow (1 + d) j]
      rw [hpow]
      calc rv j * (L ^ (1 + d) * (q ^ (1 + d)) ^ j)
          ≤ a ^ (-(3 : ℝ)) * (L ^ (1 + d) * (q ^ (1 + d)) ^ j) :=
            mul_le_mul_of_nonneg_right hrvle (by positivity)
        _ = (a ^ (-(3 : ℝ)) * L ^ (1 + d)) * (q ^ (1 + d)) ^ j := by ring
    · rw [if_neg h]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ha.le _)
        (Real.rpow_nonneg hL.le _)) (pow_nonneg (half_rpow_nonneg _) j)
  have hg_summ : Summable g := by
    have h := (hA_summ.mul_left (u ^ (-(2 - d)))).add hB_summ
    simpa [hg] using h
  -- identify `∑ g` with cutoff and tail sums
  have hg_eq : (∑' j : ℕ, g j) =
      u ^ (-(2 - d)) * (∑' j : ℕ, A j) + ∑' j : ℕ, B j := by
    have hA_mul : Summable (fun j : ℕ => u ^ (-(2 - d)) * A j) := hA_summ.mul_left _
    calc (∑' j : ℕ, g j)
        = ∑' j : ℕ, (u ^ (-(2 - d)) * A j + B j) := rfl
      _ = (∑' j : ℕ, u ^ (-(2 - d)) * A j) + ∑' j : ℕ, B j :=
          hA_mul.tsum_add hB_summ
      _ = u ^ (-(2 - d)) * (∑' j : ℕ, A j) + ∑' j : ℕ, B j := by rw [tsum_mul_left]
  have hA_bound : (∑' j : ℕ, A j) ≤
      8 * (if min L u ≤ a then (8 / 7 : ℝ) * (min L u / a) ^ 3
        else 4 * (1 + Real.log (min L u / a))) := by
    have h := tsum_shifted_cutoff_three_le (a := a) (L := L) (u := u)
      ha hL hu
    simpa [hA, hrv, hr, hq] using h
  have hB_bound : (∑' j : ℕ, B j) ≤
      ((2 : ℝ) ^ (3 : ℝ) * ((1 - (2 : ℝ) ^ ((1 + d) - (3 : ℝ)))⁻¹ +
          (1 - (1 / 2 : ℝ) ^ (1 + d))⁻¹)) * (max a u) ^ ((1 + d) - (3 : ℝ)) := by
    have h := tsum_shifted_tail_le (a := a) (L := L) (u := u) (s := 1 + d) (β := (3 : ℝ))
      ha hL hu (by linarith) htail
    simpa [hB, hrv, hr, hq] using h
  -- pointwise bound and summation
  have hterm : ∀ j : ℕ, rv j * W j ≤ Csp * g j := by
    intro j
    by_cases hju : r j ≤ u
    · have hWj := hWb j
      rw [if_pos hju] at hWj
      have h := mul_le_mul_of_nonneg_left hWj (hrv_nonneg j)
      rw [← mul_assoc, mul_comm (rv j) Csp, mul_assoc] at h
      have hgval : g j = rv j * (r j ^ 3 * u ^ (-(2 - d))) := by
        simp only [hg, hA, hB, if_pos hju, if_neg (not_lt.mpr hju)]
        ring
      rw [hgval]
      exact h
    · have hju' : u < r j := lt_of_not_ge hju
      have hWj := hWb j
      rw [if_neg hju] at hWj
      have h := mul_le_mul_of_nonneg_left hWj (hrv_nonneg j)
      rw [← mul_assoc, mul_comm (rv j) Csp, mul_assoc] at h
      have hgval : g j = rv j * r j ^ (1 + d) := by
        simp only [hg, hA, hB, if_neg hju, if_pos hju']
        ring
      rw [hgval]
      exact h
  have hrvW_summ : Summable (fun j : ℕ => rv j * W j) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (hrv_nonneg j) (hW_nonneg j))
      (fun j => hterm j) (hg_summ.mul_left Csp)
  have hsum_le : (∑' j : ℕ, rv j * W j) ≤ Csp * (∑' j : ℕ, g j) := by
    have h := hrvW_summ.tsum_le_tsum (fun j => hterm j) (hg_summ.mul_left Csp)
    calc (∑' j : ℕ, rv j * W j) ≤ ∑' j : ℕ, Csp * g j := h
      _ = Csp * (∑' j : ℕ, g j) := tsum_mul_left
  calc (∑' j : ℕ, (a + L * (1 / 2 : ℝ) ^ (j + 1)) ^ (-(3 : ℝ)) *
        (∑' k : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ j) u k))
      = ∑' j : ℕ, rv j * W j := by
          apply tsum_congr; intro j; simp [hrv, hW, hr, hq]
    _ ≤ Csp * (∑' j : ℕ, g j) := hsum_le
    _ = Csp * (u ^ (-(2 - d)) * (∑' j : ℕ, A j) + ∑' j : ℕ, B j) := by rw [hg_eq]
    _ ≤ Csp * (u ^ (-(2 - d)) *
          (8 * (if min L u ≤ a then (8 / 7 : ℝ) * (min L u / a) ^ 3
            else 4 * (1 + Real.log (min L u / a)))) +
          ((2 : ℝ) ^ (3 : ℝ) * ((1 - (2 : ℝ) ^ ((1 + d) - (3 : ℝ)))⁻¹ +
              (1 - (1 / 2 : ℝ) ^ (1 + d))⁻¹)) * (max a u) ^ ((1 + d) - (3 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ hCsp_nn
        exact add_le_add (mul_le_mul_of_nonneg_left hA_bound (Real.rpow_nonneg hu.le _))
          hB_bound
    _ = spatialShellConstant d *
        (u ^ (-(2 - d)) *
            (8 * (if min L u ≤ a then (8 / 7 : ℝ) * (min L u / a) ^ 3
              else 4 * (1 + Real.log (min L u / a)))) +
          ((2 : ℝ) ^ (3 : ℝ) * ((1 - (2 : ℝ) ^ ((1 + d) - (3 : ℝ)))⁻¹ +
              (1 - (1 / 2 : ℝ) ^ (1 + d))⁻¹)) *
            (max a u) ^ ((1 + d) - (3 : ℝ))) := by rw [hCsp]

end RieszChaos.ProofsB.S11
