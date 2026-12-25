module

public import RieszChaos.ProofsB.S11.Weighted.WeightedZero

/-!
# S11 force-weighted estimate: shifted double sums in the L <= u regime
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S7

lemma weighted_double_sum_two_le_of_L_le
    {d a L u R : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1 / 2)
    (ha : 0 < a) (haR : a ≤ R) (hR : 0 < R) (hLdef : L = 2 * R)
    (hL1 : L < 1) (hu : 0 < u) (hu1 : u < 1) (hLu : L ≤ u) :
    (∑' m : ℕ,
      (a + L * (1 / 2 : ℝ) ^ (m + 1)) ^ (-(2 - d)) *
        (∑' q : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ m) u q)) ≤
      spatialShellConstant d * shiftCutConst (2 - d) * (2 : ℝ) ^ d *
        R ^ d * (max a u) ^ (-1 + d) := by
  classical
  have hL : 0 < L := by rw [hLdef]; positivity
  have haL : a ≤ L := by
    rw [hLdef]; linarith
  have hau : a ≤ u := le_trans haL hLu
  have hM : max a u = u := max_eq_right hau
  let Ccut : ℝ := 8 * (2 : ℝ) ^ (2 - d) *
    (1 / (1 - (1 / 2 : ℝ) ^ (3 - (2 - d))) + 8 / 7)
  have hden1 : 0 < 1 - (1 / 2 : ℝ) ^ (3 - (2 - d)) := by
    apply one_sub_half_rpow_pos; linarith
  have hbase2 : 0 < (2 : ℝ) ^ (2 - d) := Real.rpow_pos_of_pos (by norm_num) _
  have hCcutnn : 0 ≤ Ccut := by dsimp only [Ccut]; positivity
  have hCspnn : 0 ≤ spatialShellConstant d := spatialShellConstant_nonneg hd0 hd1
  have hβ0 : 0 < 2 - d := by linarith
  have hβ3 : 2 - d < 3 := by linarith
  let rv : ℕ → ℝ := fun m => (a + L * (1 / 2 : ℝ) ^ (m + 1)) ^ (-(2 - d))
  let r : ℕ → ℝ := fun m => L * (1 / 2 : ℝ) ^ m
  let S : ℕ → ℝ := fun m => if r m ≤ u then rv m * r m ^ 3 else 0
  have hrpos : ∀ m, 0 < r m := by
    intro m; dsimp only [r]
    exact mul_pos hL (pow_pos (by norm_num) m)
  have hSnn : ∀ m, 0 ≤ S m := by
    intro m
    by_cases h : r m ≤ u
    · simp only [S, h, if_true]
      exact mul_nonneg (Real.rpow_nonneg (by
        have hp : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) := pow_nonneg (by norm_num) _
        have := mul_nonneg hL.le hp
        have : 0 ≤ a := ha.le
        linarith) _) (pow_nonneg (hrpos m).le 3)
    · simp only [S, h, if_false]
      exact le_rfl
  have hSsumm : Summable S := by
    have hgeom : Summable (fun m : ℕ => (1 / 8 : ℝ) ^ m) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine Summable.of_nonneg_of_le (f := fun m : ℕ =>
      (a ^ (-(2 - d)) * L ^ 3) * (1 / 8 : ℝ) ^ m) hSnn (fun m => ?_)
      (hgeom.mul_left _)
    by_cases h : r m ≤ u
    · simp only [S, h, if_true]
      have hrvle : rv m ≤ a ^ (-(2 - d)) := by
        dsimp only [rv]
        have hbase : a ≤ a + L * (1 / 2 : ℝ) ^ (m + 1) := by
          have hp : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) := pow_nonneg (by norm_num) _
          have := mul_nonneg hL.le hp
          linarith
        exact Real.rpow_le_rpow_of_nonpos ha hbase (by linarith)
      have hr3 : r m ^ 3 = L ^ 3 * (1 / 8 : ℝ) ^ m := by
        dsimp only [r]
        rw [mul_pow, half_pow_cube]
      calc rv m * r m ^ 3 ≤ a ^ (-(2 - d)) * (L ^ 3 * (1 / 8 : ℝ) ^ m) := by
            rw [hr3]
            exact mul_le_mul_of_nonneg_right hrvle (by positivity)
        _ = (a ^ (-(2 - d)) * L ^ 3) * (1 / 8 : ℝ) ^ m := by ring
    · simp only [S, h, if_false]
      positivity
  have hsumm_rvW : Summable (fun m : ℕ => rv m *
      ∑' q : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ m) u q) :=
    summable_weighted_double_sum (d := d) (a := a) (L := L) (u := u) (β := 2 - d)
      hd0 hd1 ha hL hL1 hu hu1 hβ0
  have hpoint : ∀ m : ℕ, rv m *
        (∑' q : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ m) u q) ≤
      spatialShellConstant d * u ^ (-(2 - d)) * S m := by
    intro m
    have hrm_le : r m ≤ u := by
      dsimp only [r]
      have hqle : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hle : r m ≤ L := by
        dsimp only [r]
        simpa using mul_le_mul_of_nonneg_left hqle hL.le
      exact le_trans hle hLu
    have hW := tsum_spatial_shell_le_of_le_u (d := d) (r := r m) (u := u)
      hd0 hd1 (hrpos m) hu hu1 hrm_le
    have hSm : S m = rv m * r m ^ 3 := by
      dsimp only [S]
      rw [if_pos hrm_le]
    have h1 : rv m * (∑' q : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ m) u q) ≤
        rv m * (spatialShellConstant d * (r m ^ 3 * u ^ (-(2 - d)))) :=
      mul_le_mul_of_nonneg_left hW (by
        dsimp only [rv]
        exact Real.rpow_nonneg (by
          have hp : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) := pow_nonneg (by norm_num) _
          have := mul_nonneg hL.le hp
          linarith) _)
    rw [hSm]
    calc rv m * (∑' q : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ m) u q)
        ≤ rv m * (spatialShellConstant d * (r m ^ 3 * u ^ (-(2 - d)))) := h1
      _ = spatialShellConstant d * u ^ (-(2 - d)) * (rv m * r m ^ 3) := by ring
  have hsum_le : (∑' m : ℕ, rv m *
        (∑' q : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ m) u q)) ≤
      spatialShellConstant d * u ^ (-(2 - d)) * (∑' m : ℕ, S m) := by
    have h := hsumm_rvW.tsum_le_tsum hpoint (hSsumm.mul_left _)
    calc (∑' m : ℕ, rv m *
          (∑' q : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ m) u q))
        ≤ ∑' m : ℕ, spatialShellConstant d * u ^ (-(2 - d)) * S m := h
      _ = spatialShellConstant d * u ^ (-(2 - d)) * (∑' m : ℕ, S m) := by
          rw [tsum_mul_left]
  have hSbound : (∑' m : ℕ, S m) ≤ Ccut * L ^ (1 + d) := by
    have h := tsum_shifted_cutoff_cube_le (a := a) (L := L) (u := u) (β := 2 - d)
      ha hL hu hβ0 hβ3
    have hmin : min L u = L := min_eq_left hLu
    have hmax : max a L = L := max_eq_right haL
    rw [hmin, hmax] at h
    have hLpow : L ^ 3 * L ^ (-(2 - d)) = L ^ (1 + d) := by
      rw [← Real.rpow_natCast L 3, ← Real.rpow_add hL]
      congr 1; ring
    calc (∑' m : ℕ, S m)
        ≤ 8 * (2 : ℝ) ^ (2 - d) *
            (1 / (1 - (1 / 2 : ℝ) ^ (3 - (2 - d))) + 8 / 7) *
              (L ^ 3 * L ^ (-(2 - d))) := h
      _ = Ccut * L ^ (1 + d) := by
          dsimp only [Ccut]
          rw [hLpow]
  have hmain_exp : u ^ (-(2 - d)) * L ^ (1 + d) ≤
      ((2 : ℝ) ^ d * R ^ d) * u ^ (-1 + d) := by
    have hu_s : u ^ (-(2 - d)) = u ^ (-1 + d) * u ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hu]
      congr 1; ring
    have hLpow2 : L ^ (1 + d) = L * L ^ d := by
      have h : L ^ ((1 : ℝ) + d) = L ^ (1 : ℝ) * L ^ d := Real.rpow_add hL 1 d
      rw [Real.rpow_one] at h
      exact h
    have hLd : L ^ d = (2 : ℝ) ^ d * R ^ d := by
      rw [hLdef]
      exact Real.mul_rpow (by norm_num) hR.le
    have hratio : L / u ≤ 1 := by
      rw [div_le_one hu]
      exact hLu
    have hratio_nn : 0 ≤ L / u := by positivity
    calc u ^ (-(2 - d)) * L ^ (1 + d)
        = u ^ (-1 + d) * (L / u) * ((2 : ℝ) ^ d * R ^ d) := by
            rw [hu_s, hLpow2, hLd, Real.rpow_neg_one]
            field_simp [hu.ne']
      _ ≤ u ^ (-1 + d) * 1 * ((2 : ℝ) ^ d * R ^ d) := by gcongr
      _ = ((2 : ℝ) ^ d * R ^ d) * u ^ (-1 + d) := by ring
  have hmain := mul_le_mul_of_nonneg_left hSbound (by positivity : 0 ≤ spatialShellConstant d * u ^ (-(2 - d)))
  have hfinal : (∑' m : ℕ, rv m *
        (∑' q : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ m) u q)) ≤
      spatialShellConstant d * Ccut * (2 : ℝ) ^ d * R ^ d * (max a u) ^ (-1 + d) := by
    rw [hM]
    calc (∑' m : ℕ, rv m *
          (∑' q : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ m) u q))
        ≤ spatialShellConstant d * u ^ (-(2 - d)) * (∑' m : ℕ, S m) := hsum_le
      _ ≤ spatialShellConstant d * u ^ (-(2 - d)) * (Ccut * L ^ (1 + d)) := hmain
      _ = spatialShellConstant d * Ccut *
            (u ^ (-(2 - d)) * L ^ (1 + d)) := by ring
      _ ≤ spatialShellConstant d * Ccut * (((2 : ℝ) ^ d * R ^ d) * u ^ (-1 + d)) :=
          mul_le_mul_of_nonneg_left hmain_exp (by positivity)
      _ = spatialShellConstant d * Ccut * (2 : ℝ) ^ d * R ^ d * u ^ (-1 + d) := by ring
  have hout : (∑' m : ℕ,
        (a + L * (1 / 2 : ℝ) ^ (m + 1)) ^ (-(2 - d)) *
          (∑' q : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ m) u q)) ≤
      spatialShellConstant d * Ccut * (2 : ℝ) ^ d * R ^ d * (max a u) ^ (-1 + d) := by
    simpa [rv] using hfinal
  dsimp only [Ccut, shiftCutConst] at hout ⊢
  exact hout

lemma weighted_double_sum_three_le_of_L_le
    {d a L u R : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1 / 2) (hdpos : 0 < d)
    (ha : 0 < a) (haR : a ≤ R) (hR : 0 < R) (hLdef : L = 2 * R)
    (hL1 : L < 1) (hu : 0 < u) (hu1 : u < 1) (hLu : L ≤ u) :
    u * (∑' m : ℕ,
      (a + L * (1 / 2 : ℝ) ^ (m + 1)) ^ (-(3 - d)) *
        (∑' q : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ m) u q)) ≤
      spatialShellConstant d * shiftCutConst (3 - d) * (2 : ℝ) ^ d *
        R ^ d * (max a u) ^ (-1 + d) := by
  classical
  have hL : 0 < L := by rw [hLdef]; positivity
  have haL : a ≤ L := by rw [hLdef]; linarith
  have hau : a ≤ u := le_trans haL hLu
  have hM : max a u = u := max_eq_right hau
  let Ccut : ℝ := 8 * (2 : ℝ) ^ (3 - d) *
    (1 / (1 - (1 / 2 : ℝ) ^ (3 - (3 - d))) + 8 / 7)
  have hden1 : 0 < 1 - (1 / 2 : ℝ) ^ (3 - (3 - d)) := by
    apply one_sub_half_rpow_pos; linarith
  have hbase2 : 0 < (2 : ℝ) ^ (3 - d) := Real.rpow_pos_of_pos (by norm_num) _
  have hCcutnn : 0 ≤ Ccut := by dsimp only [Ccut]; positivity
  have hCspnn : 0 ≤ spatialShellConstant d := spatialShellConstant_nonneg hd0 hd1
  have hβ0 : 0 < 3 - d := by linarith
  have hβ3 : 3 - d < 3 := by linarith
  let rv : ℕ → ℝ := fun m => (a + L * (1 / 2 : ℝ) ^ (m + 1)) ^ (-(3 - d))
  let r : ℕ → ℝ := fun m => L * (1 / 2 : ℝ) ^ m
  let S : ℕ → ℝ := fun m => if r m ≤ u then rv m * r m ^ 3 else 0
  have hrpos : ∀ m, 0 < r m := by
    intro m; dsimp only [r]
    exact mul_pos hL (pow_pos (by norm_num) m)
  have hrv_nn : ∀ m, 0 ≤ rv m := by
    intro m; dsimp only [rv]
    refine Real.rpow_nonneg ?_ _
    have hp : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) := pow_nonneg (by norm_num) _
    have := mul_nonneg hL.le hp
    linarith
  have hSnn : ∀ m, 0 ≤ S m := by
    intro m
    by_cases h : r m ≤ u
    · simp only [S, h, if_true]
      exact mul_nonneg (hrv_nn m) (pow_nonneg (hrpos m).le 3)
    · simp only [S, h, if_false]
      exact le_rfl
  have hSsumm : Summable S := by
    have hgeom : Summable (fun m : ℕ => (1 / 8 : ℝ) ^ m) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine Summable.of_nonneg_of_le (f := fun m : ℕ =>
      (a ^ (-(3 - d)) * L ^ 3) * (1 / 8 : ℝ) ^ m) hSnn (fun m => ?_)
      (hgeom.mul_left _)
    by_cases h : r m ≤ u
    · simp only [S, h, if_true]
      have hrvle : rv m ≤ a ^ (-(3 - d)) := by
        dsimp only [rv]
        have hbase : a ≤ a + L * (1 / 2 : ℝ) ^ (m + 1) := by
          have hp : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) := pow_nonneg (by norm_num) _
          have := mul_nonneg hL.le hp
          linarith
        exact Real.rpow_le_rpow_of_nonpos ha hbase (by linarith)
      have hr3 : r m ^ 3 = L ^ 3 * (1 / 8 : ℝ) ^ m := by
        dsimp only [r]
        rw [mul_pow, half_pow_cube]
      calc rv m * r m ^ 3 ≤ a ^ (-(3 - d)) * (L ^ 3 * (1 / 8 : ℝ) ^ m) := by
            rw [hr3]
            exact mul_le_mul_of_nonneg_right hrvle (by positivity)
        _ = (a ^ (-(3 - d)) * L ^ 3) * (1 / 8 : ℝ) ^ m := by ring
    · simp only [S, h, if_false]
      positivity
  have hsumm_rvW : Summable (fun m : ℕ => rv m *
      ∑' q : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ m) u q) :=
    summable_weighted_double_sum (d := d) (a := a) (L := L) (u := u) (β := 3 - d)
      hd0 hd1 ha hL hL1 hu hu1 hβ0
  have hpoint : ∀ m : ℕ, rv m *
        (∑' q : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ m) u q) ≤
      spatialShellConstant d * u ^ (-(2 - d)) * S m := by
    intro m
    have hrm_le : r m ≤ u := by
      dsimp only [r]
      have hqle : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hle : r m ≤ L := by
        dsimp only [r]
        simpa using mul_le_mul_of_nonneg_left hqle hL.le
      exact le_trans hle hLu
    have hW := tsum_spatial_shell_le_of_le_u (d := d) (r := r m) (u := u)
      hd0 hd1 (hrpos m) hu hu1 hrm_le
    have hSm : S m = rv m * r m ^ 3 := by
      dsimp only [S]
      rw [if_pos hrm_le]
    have h1 : rv m * (∑' q : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ m) u q) ≤
        rv m * (spatialShellConstant d * (r m ^ 3 * u ^ (-(2 - d)))) :=
      mul_le_mul_of_nonneg_left hW (hrv_nn m)
    rw [hSm]
    calc rv m * (∑' q : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ m) u q)
        ≤ rv m * (spatialShellConstant d * (r m ^ 3 * u ^ (-(2 - d)))) := h1
      _ = spatialShellConstant d * u ^ (-(2 - d)) * (rv m * r m ^ 3) := by ring
  have hsum_le : (∑' m : ℕ, rv m *
        (∑' q : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ m) u q)) ≤
      spatialShellConstant d * u ^ (-(2 - d)) * (∑' m : ℕ, S m) := by
    have h := hsumm_rvW.tsum_le_tsum hpoint (hSsumm.mul_left _)
    calc (∑' m : ℕ, rv m *
          (∑' q : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ m) u q))
        ≤ ∑' m : ℕ, spatialShellConstant d * u ^ (-(2 - d)) * S m := h
      _ = spatialShellConstant d * u ^ (-(2 - d)) * (∑' m : ℕ, S m) := by
          rw [tsum_mul_left]
  have hSbound : (∑' m : ℕ, S m) ≤ Ccut * L ^ d := by
    have h := tsum_shifted_cutoff_cube_le (a := a) (L := L) (u := u) (β := 3 - d)
      ha hL hu hβ0 hβ3
    have hmin : min L u = L := min_eq_left hLu
    have hmax : max a L = L := max_eq_right haL
    rw [hmin, hmax] at h
    have hLpow : L ^ 3 * L ^ (-(3 - d)) = L ^ d := by
      rw [← Real.rpow_natCast L 3, ← Real.rpow_add hL]
      congr 1; ring
    calc (∑' m : ℕ, S m)
        ≤ 8 * (2 : ℝ) ^ (3 - d) *
            (1 / (1 - (1 / 2 : ℝ) ^ (3 - (3 - d))) + 8 / 7) *
              (L ^ 3 * L ^ (-(3 - d))) := h
      _ = Ccut * L ^ d := by
          dsimp only [Ccut]
          rw [hLpow]
  have hmain_exp : u * (u ^ (-(2 - d)) * L ^ d) =
      ((2 : ℝ) ^ d * R ^ d) * u ^ (-1 + d) := by
    have hu_s : u * u ^ (-(2 - d)) = u ^ (-1 + d) := by
      have h : u ^ ((1 : ℝ) + (-(2 - d))) = u ^ (1 : ℝ) * u ^ (-(2 - d)) :=
        Real.rpow_add hu 1 (-(2 - d))
      rw [Real.rpow_one] at h
      have hexp : (1 : ℝ) + (-(2 - d)) = -1 + d := by ring
      rw [hexp] at h
      exact h.symm
    have hLd : L ^ d = (2 : ℝ) ^ d * R ^ d := by
      rw [hLdef]
      exact Real.mul_rpow (by norm_num) hR.le
    calc u * (u ^ (-(2 - d)) * L ^ d)
        = (u * u ^ (-(2 - d))) * L ^ d := by ring
      _ = u ^ (-1 + d) * L ^ d := by rw [hu_s]
      _ = u ^ (-1 + d) * ((2 : ℝ) ^ d * R ^ d) := by rw [hLd]
      _ = ((2 : ℝ) ^ d * R ^ d) * u ^ (-1 + d) := by ring
  have hfinal : u * (∑' m : ℕ, rv m *
        (∑' q : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ m) u q)) ≤
      spatialShellConstant d * Ccut * (2 : ℝ) ^ d * R ^ d * (max a u) ^ (-1 + d) := by
    rw [hM]
    calc u * (∑' m : ℕ, rv m *
          (∑' q : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ m) u q))
        ≤ u * (spatialShellConstant d * u ^ (-(2 - d)) * (∑' m : ℕ, S m)) :=
          mul_le_mul_of_nonneg_left hsum_le hu.le
      _ = spatialShellConstant d * (u * (u ^ (-(2 - d)) * (∑' m : ℕ, S m))) := by ring
      _ ≤ spatialShellConstant d * (u * (u ^ (-(2 - d)) * (Ccut * L ^ d))) := by
          apply mul_le_mul_of_nonneg_left _ hCspnn
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hSbound (Real.rpow_nonneg hu.le _)) hu.le
      _ = spatialShellConstant d * Ccut * (u * (u ^ (-(2 - d)) * L ^ d)) := by ring
      _ = spatialShellConstant d * Ccut * (((2 : ℝ) ^ d * R ^ d) * u ^ (-1 + d)) := by
          rw [hmain_exp]
      _ = spatialShellConstant d * Ccut * (2 : ℝ) ^ d * R ^ d * u ^ (-1 + d) := by ring
  have hout : u * (∑' m : ℕ,
        (a + L * (1 / 2 : ℝ) ^ (m + 1)) ^ (-(3 - d)) *
          (∑' q : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ m) u q)) ≤
      spatialShellConstant d * Ccut * (2 : ℝ) ^ d * R ^ d * (max a u) ^ (-1 + d) := by
    simpa [rv] using hfinal
  dsimp only [Ccut, shiftCutConst] at hout ⊢
  exact hout

end RieszChaos.ProofsB.S11
