module

public import RieszChaos.ProofsB.S11.Weighted.WeightedLe

/-!
# S11 force-weighted estimate: shifted double sums in the u <= L regime
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S7

lemma weighted_double_sum_three_le_L
    {d a L u R : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1 / 2) (hdpos : 0 < d)
    (ha : 0 < a) (haR : a ≤ R) (hR : 0 < R) (hLdef : L = 2 * R)
    (hL1 : L < 1) (hu : 0 < u) (hu1 : u < 1) (huL : u ≤ L) :
    u * (∑' m : ℕ,
      (a + L * (1 / 2 : ℝ) ^ (m + 1)) ^ (-(3 - d)) *
        (∑' q : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ m) u q)) ≤
      spatialShellConstant d * (shiftCutConst (3 - d) + shiftTailConst d (3 - d)) *
        (2 : ℝ) ^ d * R ^ d * (max a u) ^ (-1 + d) := by
  classical
  set M : ℝ := max a u with hM
  have hL : 0 < L := by rw [hLdef]; positivity
  have hMpos : 0 < M := by
    rw [hM]
    exact lt_of_lt_of_le ha (le_max_left _ _)
  have huM : u ≤ M := by rw [hM]; exact le_max_right _ _
  have hu2R : u ≤ 2 * R := by linarith [huL, hLdef]
  have hM2R : M ≤ 2 * R := by
    rw [hM]
    exact max_le (by linarith) hu2R
  let Ccut : ℝ := 8 * (2 : ℝ) ^ (3 - d) *
    (1 / (1 - (1 / 2 : ℝ) ^ (3 - (3 - d))) + 8 / 7)
  let Ctail : ℝ := (2 : ℝ) ^ (3 - d) *
    ((1 - (2 : ℝ) ^ ((1 + d) - (3 - d)))⁻¹ +
      (1 - (1 / 2 : ℝ) ^ (1 + d))⁻¹)
  have hden1 : 0 < 1 - (1 / 2 : ℝ) ^ (3 - (3 - d)) := by
    apply one_sub_half_rpow_pos
    linarith
  have hbase2 : 0 < (2 : ℝ) ^ (3 - d) := Real.rpow_pos_of_pos (by norm_num) _
  have htwo_lt : (2 : ℝ) ^ ((1 + d) - (3 - d)) < 1 := by
    apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    linarith
  have hden2 : 0 < 1 - (2 : ℝ) ^ ((1 + d) - (3 - d)) := by linarith
  have hden3 : 0 < 1 - (1 / 2 : ℝ) ^ (1 + d) := by
    apply one_sub_half_rpow_pos
    linarith
  have hCcutnn : 0 ≤ Ccut := by
    dsimp only [Ccut]
    positivity
  have hCtailnn : 0 ≤ Ctail := by
    dsimp only [Ctail]
    positivity
  have hCspnn : 0 ≤ spatialShellConstant d := spatialShellConstant_nonneg hd0 hd1
  have hβ0 : 0 < 3 - d := by linarith
  have hβ3 : 3 - d < 3 := by linarith
  have htail : 1 + d < 3 - d := by linarith
  have hW := weighted_double_sum_le (d := d) (a := a) (L := L) (u := u) (β := 3 - d)
    hd0 hd1 ha hL hL1 hu hu1 hβ0 hβ3 htail
  have hmin : min L u = u := min_eq_right huL
  rw [hmin] at hW
  rw [← hM] at hW
  have hA := termA_three_le (d := d) (u := u) (M := M) (R := R)
    hd0 hR hu huM hM2R
  have hB := termB_three_le (d := d) (u := u) (M := M) (R := R)
    hd0 hd1 hR hu huM hM2R
  let X : ℝ := ((2 : ℝ) ^ d * R ^ d) * M ^ (-1 + d)
  have hAterm : u * ((u ^ (-(2 - d)) * Ccut) * (u ^ 3 * M ^ (-(3 - d)))) ≤ Ccut * X := by
    have h1 : u * ((u ^ (-(2 - d)) * Ccut) * (u ^ 3 * M ^ (-(3 - d)))) =
        Ccut * (u * (u ^ (-(2 - d)) * (u ^ 3 * M ^ (-(3 - d))))) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left hA hCcutnn
  have hBterm : u * (Ctail * M ^ ((1 + d) - (3 - d))) ≤ Ctail * X := by
    have h1 : u * (Ctail * M ^ ((1 + d) - (3 - d))) =
        Ctail * (u * M ^ ((1 + d) - (3 - d))) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left hB hCtailnn
  calc u * (∑' m : ℕ,
          (a + L * (1 / 2 : ℝ) ^ (m + 1)) ^ (-(3 - d)) *
            (∑' q : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ m) u q))
        ≤ u * (spatialShellConstant d *
            (u ^ (-(2 - d)) *
                (8 * (2 : ℝ) ^ (3 - d) *
                  (1 / (1 - (1 / 2 : ℝ) ^ (3 - (3 - d))) + 8 / 7)) *
                (u ^ 3 * M ^ (-(3 - d))) +
              (2 : ℝ) ^ (3 - d) *
                ((1 - (2 : ℝ) ^ ((1 + d) - (3 - d)))⁻¹ +
                  (1 - (1 / 2 : ℝ) ^ (1 + d))⁻¹) *
                M ^ ((1 + d) - (3 - d)))) :=
          mul_le_mul_of_nonneg_left hW hu.le
      _ = spatialShellConstant d *
            (u * ((u ^ (-(2 - d)) * Ccut) * (u ^ 3 * M ^ (-(3 - d)))) +
              u * (Ctail * M ^ ((1 + d) - (3 - d)))) := by
          dsimp only [Ccut, Ctail]
          ring
      _ ≤ spatialShellConstant d * (Ccut * X + Ctail * X) :=
          mul_le_mul_of_nonneg_left (add_le_add hAterm hBterm) hCspnn
      _ = spatialShellConstant d *
            (shiftCutConst (3 - d) + shiftTailConst d (3 - d)) *
            (2 : ℝ) ^ d * R ^ d * (max a u) ^ (-1 + d) := by
          dsimp only [X, shiftCutConst, shiftTailConst, Ccut, Ctail, hM]
          ring

lemma weighted_double_sum_two_le_L
    {d a L u R : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1 / 2)
    (ha : 0 < a) (haR : a ≤ R) (hR : 0 < R) (hLdef : L = 2 * R)
    (hL1 : L < 1) (hu : 0 < u) (hu1 : u < 1) (huL : u ≤ L) :
    (∑' m : ℕ,
      (a + L * (1 / 2 : ℝ) ^ (m + 1)) ^ (-(2 - d)) *
        (∑' q : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ m) u q)) ≤
      spatialShellConstant d * (shiftCutConst (2 - d) + shiftTailConst d (2 - d)) *
        (2 : ℝ) ^ d * R ^ d * (max a u) ^ (-1 + d) := by
  classical
  set M : ℝ := max a u with hM
  have hL : 0 < L := by rw [hLdef]; positivity
  have hMpos : 0 < M := by
    rw [hM]
    exact lt_of_lt_of_le ha (le_max_left _ _)
  have huM : u ≤ M := by rw [hM]; exact le_max_right _ _
  have hu2R : u ≤ 2 * R := by linarith [huL, hLdef]
  have hM2R : M ≤ 2 * R := by
    rw [hM]
    exact max_le (by linarith) hu2R
  let Ccut : ℝ := 8 * (2 : ℝ) ^ (2 - d) *
    (1 / (1 - (1 / 2 : ℝ) ^ (3 - (2 - d))) + 8 / 7)
  let Ctail : ℝ := (2 : ℝ) ^ (2 - d) *
    ((1 - (2 : ℝ) ^ ((1 + d) - (2 - d)))⁻¹ +
      (1 - (1 / 2 : ℝ) ^ (1 + d))⁻¹)
  have hden1 : 0 < 1 - (1 / 2 : ℝ) ^ (3 - (2 - d)) := by
    apply one_sub_half_rpow_pos
    linarith
  have hbase2 : 0 < (2 : ℝ) ^ (2 - d) := Real.rpow_pos_of_pos (by norm_num) _
  have htwo_lt : (2 : ℝ) ^ ((1 + d) - (2 - d)) < 1 := by
    apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    linarith
  have hden2 : 0 < 1 - (2 : ℝ) ^ ((1 + d) - (2 - d)) := by linarith
  have hden3 : 0 < 1 - (1 / 2 : ℝ) ^ (1 + d) := by
    apply one_sub_half_rpow_pos
    linarith
  have hCcutnn : 0 ≤ Ccut := by
    dsimp only [Ccut]
    positivity
  have hCtailnn : 0 ≤ Ctail := by
    dsimp only [Ctail]
    positivity
  have hCspnn : 0 ≤ spatialShellConstant d := spatialShellConstant_nonneg hd0 hd1
  have hβ0 : 0 < 2 - d := by linarith
  have hβ3 : 2 - d < 3 := by linarith
  have htail : 1 + d < 2 - d := by linarith
  have hW := weighted_double_sum_le (d := d) (a := a) (L := L) (u := u) (β := 2 - d)
    hd0 hd1 ha hL hL1 hu hu1 hβ0 hβ3 htail
  have hmin : min L u = u := min_eq_right huL
  rw [hmin] at hW
  rw [← hM] at hW
  have hA := termA_two_le (d := d) (a := a) (u := u) (M := M) (R := R)
    hd0 ha hR hu huM hM2R
  have hB := termB_two_le (d := d) (u := u) (M := M) (R := R)
    hd0 hR hu huM hM2R
  let X : ℝ := ((2 : ℝ) ^ d * R ^ d) * M ^ (-1 + d)
  have hAterm : (u ^ (-(2 - d)) * Ccut) * (u ^ 3 * M ^ (-(2 - d))) ≤ Ccut * X := by
    have h1 : (u ^ (-(2 - d)) * Ccut) * (u ^ 3 * M ^ (-(2 - d))) =
        Ccut * (u ^ (-(2 - d)) * (u ^ 3 * M ^ (-(2 - d)))) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left hA hCcutnn
  have hBterm : Ctail * M ^ ((1 + d) - (2 - d)) ≤ Ctail * X :=
    mul_le_mul_of_nonneg_left hB hCtailnn
  calc (∑' m : ℕ,
          (a + L * (1 / 2 : ℝ) ^ (m + 1)) ^ (-(2 - d)) *
            (∑' q : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ m) u q))
        ≤ spatialShellConstant d *
            (u ^ (-(2 - d)) *
                (8 * (2 : ℝ) ^ (2 - d) *
                  (1 / (1 - (1 / 2 : ℝ) ^ (3 - (2 - d))) + 8 / 7)) *
                (u ^ 3 * M ^ (-(2 - d))) +
              (2 : ℝ) ^ (2 - d) *
                ((1 - (2 : ℝ) ^ ((1 + d) - (2 - d)))⁻¹ +
                  (1 - (1 / 2 : ℝ) ^ (1 + d))⁻¹) *
                M ^ ((1 + d) - (2 - d))) := hW
      _ = spatialShellConstant d *
            ((u ^ (-(2 - d)) * Ccut) * (u ^ 3 * M ^ (-(2 - d))) +
              Ctail * M ^ ((1 + d) - (2 - d))) := by
          dsimp only [Ccut, Ctail]
      _ ≤ spatialShellConstant d * (Ccut * X + Ctail * X) :=
          mul_le_mul_of_nonneg_left (add_le_add hAterm hBterm) hCspnn
      _ = spatialShellConstant d *
            (shiftCutConst (2 - d) + shiftTailConst d (2 - d)) *
            (2 : ℝ) ^ d * R ^ d * (max a u) ^ (-1 + d) := by
          dsimp only [X, shiftCutConst, shiftTailConst, Ccut, Ctail, hM]
          ring

end RieszChaos.ProofsB.S11
