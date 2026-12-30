module

public import RieszChaos.ProofsB.S11.Weighted.WeightedTerms

/-!
# S11 force-weighted estimate: arithmetic and d = 0 logarithmic double sum
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S7

lemma arith_three_zero_le_a {a u A C : ℝ} (ha : 0 < a) (hu : 0 < u) (hua : u ≤ a)
    (hA : 0 ≤ A) (hC : 0 ≤ C) :
    u * (u ^ (-(2 : ℝ)) * (A * (u / a) ^ 3) + C * a ^ (-(2 : ℝ))) ≤
      2 * (A + C) * (a + u) ^ (-1 : ℝ) := by
  have hu2 : u ^ (-(2 : ℝ)) = (u ^ 2)⁻¹ := by
    rw [Real.rpow_neg hu.le, Real.rpow_two]
  have ha2 : a ^ (-(2 : ℝ)) = (a ^ 2)⁻¹ := by
    rw [Real.rpow_neg ha.le, Real.rpow_two]
  have hsum1 : (a + u) ^ (-1 : ℝ) = (a + u)⁻¹ := Real.rpow_neg_one (a + u)
  rw [hu2, ha2, hsum1]
  have heq : u * ((u ^ 2)⁻¹ * (A * (u / a) ^ 3) + C * (a ^ 2)⁻¹) =
      A * (u ^ 2 / a ^ 3) + C * (u / a ^ 2) := by
    field_simp [ha.ne', hu.ne']
  rw [heq]
  have hu2a : u ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hu.le hua 2
  have hterm1 : A * (u ^ 2 / a ^ 3) ≤ A * (1 / a) := by
    refine mul_le_mul_of_nonneg_left ?_ hA
    rw [div_le_div_iff₀ (by positivity) ha]
    nlinarith [pow_nonneg ha.le 3, hu2a]
  have hterm2 : C * (u / a ^ 2) ≤ C * (1 / a) := by
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [div_le_div_iff₀ (by positivity) ha]
    nlinarith [pow_nonneg ha.le 2, hua, ha]
  have hsumpos : 0 < a + u := by linarith
  have hle : a + u ≤ 2 * a := by linarith
  have hinv : (2 * a)⁻¹ ≤ (a + u)⁻¹ := inv_anti₀ hsumpos hle
  have ha_inv : (1 : ℝ) / a ≤ 2 * (a + u)⁻¹ := by
    rw [show (1 : ℝ) / a = 2 * (2 * a)⁻¹ by field_simp [ha.ne']]
    exact mul_le_mul_of_nonneg_left hinv (by norm_num)
  calc A * (u ^ 2 / a ^ 3) + C * (u / a ^ 2)
      ≤ A * (1 / a) + C * (1 / a) := add_le_add hterm1 hterm2
    _ = (A + C) * (1 / a) := by ring
    _ ≤ (A + C) * (2 * (a + u)⁻¹) :=
        mul_le_mul_of_nonneg_left ha_inv (by positivity)
    _ = 2 * (A + C) * (a + u)⁻¹ := by ring

lemma arith_three_zero_gt_a {a u C E : ℝ} (ha : 0 < a) (hu : 0 < u) (hau : a < u)
    (hC : 0 ≤ C) (hE : 1 ≤ E) :
    u * (u ^ (-(2 : ℝ)) * (32 * E) + C * u ^ (-(2 : ℝ))) ≤
      2 * (32 + C) * E * (a + u) ^ (-1 : ℝ) := by
  have hu2 : u ^ (-(2 : ℝ)) = (u ^ 2)⁻¹ := by
    rw [Real.rpow_neg hu.le, Real.rpow_two]
  have hsum1 : (a + u) ^ (-1 : ℝ) = (a + u)⁻¹ := Real.rpow_neg_one (a + u)
  rw [hu2, hsum1]
  have heq : u * ((u ^ 2)⁻¹ * (32 * E) + C * (u ^ 2)⁻¹) =
      (32 * E + C) / u := by
    field_simp [hu.ne']
  rw [heq]
  have hle : a + u ≤ 2 * u := by linarith
  have hsumpos : 0 < a + u := by linarith
  have hinv : (2 * u)⁻¹ ≤ (a + u)⁻¹ := inv_anti₀ hsumpos hle
  have hu_inv : (1 : ℝ) / u ≤ 2 * (a + u)⁻¹ := by
    rw [show (1 : ℝ) / u = 2 * (2 * u)⁻¹ by field_simp [hu.ne']]
    exact mul_le_mul_of_nonneg_left hinv (by norm_num)
  have hcoef : 32 * E + C ≤ (32 + C) * E := by
    have hCE : C ≤ C * E := by nlinarith
    nlinarith
  calc (32 * E + C) / u = (32 * E + C) * (1 / u) := by ring
    _ ≤ (32 * E + C) * (2 * (a + u)⁻¹) :=
        mul_le_mul_of_nonneg_left hu_inv (by positivity)
    _ ≤ (32 + C) * E * (2 * (a + u)⁻¹) := by
        exact mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = 2 * (32 + C) * E * (a + u)⁻¹ := by ring

lemma weighted_double_sum_three_zero_le
    {d a L u : ℝ} (hd : d = 0) (ha : 0 < a) (hL : 0 < L) (hL1 : L < 1)
    (hLa : a < L) (hu : 0 < u) (hu1 : u < 1) :
    u * (∑' m : ℕ,
      (a + L * (1 / 2 : ℝ) ^ (m + 1)) ^ (-(3 : ℝ)) *
        (∑' q : ℕ, spatialSummand d (L * (1 / 2 : ℝ) ^ m) u q)) ≤
      (spatialShellConstant (0 : ℝ) *
          (2 * ((64 / 7 : ℝ) + 32 + 2 * shiftTailConst 0 3))) *
        (1 + Real.log (L / a)) * (a + u) ^ (-1 : ℝ) := by
  classical
  subst d
  let Ctail : ℝ := (2 : ℝ) ^ (3 : ℝ) *
    ((1 - (2 : ℝ) ^ ((1 + (0 : ℝ)) - (3 : ℝ)))⁻¹ +
      (1 - (1 / 2 : ℝ) ^ (1 + (0 : ℝ)))⁻¹)
  have hbase2 : 0 < (2 : ℝ) ^ (3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have htwo_lt : (2 : ℝ) ^ ((1 + (0 : ℝ)) - (3 : ℝ)) < 1 := by
    apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    norm_num
  have hden2 : 0 < 1 - (2 : ℝ) ^ ((1 + (0 : ℝ)) - (3 : ℝ)) := by linarith
  have hden3 : 0 < 1 - (1 / 2 : ℝ) ^ (1 + (0 : ℝ)) := by
    apply one_sub_half_rpow_pos
    norm_num
  have hCtailnn : 0 ≤ Ctail := by
    dsimp only [Ctail]
    positivity
  have hCspnn : 0 ≤ spatialShellConstant (0 : ℝ) := spatialShellConstant_nonneg (by norm_num) (by norm_num)
  have hCtail_eq : Ctail = shiftTailConst 0 3 := by
    dsimp only [Ctail, shiftTailConst]
  let K0 : ℝ := spatialShellConstant (0 : ℝ) *
    (2 * ((64 / 7 : ℝ) + 32 + 2 * shiftTailConst 0 3))
  have hK0nn : 0 ≤ K0 := by
    dsimp only [K0]
    have hC : 0 ≤ shiftTailConst 0 3 := by rw [← hCtail_eq]; exact hCtailnn
    positivity
  have hW := weighted_double_sum_le_three (d := (0 : ℝ)) rfl ha hL hL1 hu hu1
  have hW' : (∑' m : ℕ,
        (a + L * (1 / 2 : ℝ) ^ (m + 1)) ^ (-(3 : ℝ)) *
          (∑' q : ℕ, spatialSummand (0 : ℝ) (L * (1 / 2 : ℝ) ^ m) u q)) ≤
      spatialShellConstant (0 : ℝ) *
        (u ^ (-(2 - (0 : ℝ))) *
            (8 * (if min L u ≤ a then (8 / 7 : ℝ) * (min L u / a) ^ 3
              else 4 * (1 + Real.log (min L u / a)))) +
          Ctail * (max a u) ^ ((1 + (0 : ℝ)) - (3 : ℝ))) := by
    simpa [Ctail] using hW
  by_cases hua : u ≤ a
  · -- `u ≤ a`
    have huaL : u ≤ L := le_trans hua (le_of_lt hLa)
    have hmin : min L u = u := min_eq_right huaL
    have hmax : max a u = a := max_eq_left hua
    have hWc := hW'
    rw [hmin, if_pos hua, hmax] at hWc
    have hA8 : 8 * ((8 / 7 : ℝ) * (u / a) ^ 3) = (64 / 7 : ℝ) * (u / a) ^ 3 := by
      ring
    have huexp : u ^ (-(2 - (0 : ℝ))) = u ^ (-(2 : ℝ)) := by norm_num
    have htexp : (1 + (0 : ℝ)) - (3 : ℝ) = -(2 : ℝ) := by norm_num
    rw [huexp, htexp, hA8] at hWc
    have hWc' : (∑' m : ℕ,
          (a + L * (1 / 2 : ℝ) ^ (m + 1)) ^ (-(3 : ℝ)) *
            (∑' q : ℕ, spatialSummand (0 : ℝ) (L * (1 / 2 : ℝ) ^ m) u q)) ≤
        spatialShellConstant (0 : ℝ) *
          (u ^ (-(2 : ℝ)) * ((64 / 7 : ℝ) * (u / a) ^ 3) +
            Ctail * a ^ (-(2 : ℝ))) := hWc
    have harith := arith_three_zero_le_a (a := a) (u := u) (A := (64 / 7 : ℝ)) (C := Ctail)
      ha hu hua (by norm_num) hCtailnn
    have hlog_nn : 0 ≤ Real.log (L / a) := by
      apply Real.log_nonneg
      rw [one_le_div ha]
      exact le_of_lt hLa
    calc u * (∑' m : ℕ,
            (a + L * (1 / 2 : ℝ) ^ (m + 1)) ^ (-(3 : ℝ)) *
              (∑' q : ℕ, spatialSummand (0 : ℝ) (L * (1 / 2 : ℝ) ^ m) u q))
          ≤ u * (spatialShellConstant (0 : ℝ) *
              (u ^ (-(2 : ℝ)) * ((64 / 7 : ℝ) * (u / a) ^ 3) +
                Ctail * a ^ (-(2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hWc' hu.le
        _ = spatialShellConstant (0 : ℝ) *
              (u * (u ^ (-(2 : ℝ)) * ((64 / 7 : ℝ) * (u / a) ^ 3) +
                Ctail * a ^ (-(2 : ℝ)))) := by ring
        _ ≤ spatialShellConstant (0 : ℝ) *
              (2 * ((64 / 7 : ℝ) + Ctail) * (a + u) ^ (-1 : ℝ)) :=
            mul_le_mul_of_nonneg_left harith hCspnn
        _ ≤ spatialShellConstant (0 : ℝ) * (2 * ((64 / 7 : ℝ) + Ctail)) *
              (1 + Real.log (L / a)) * (a + u) ^ (-1 : ℝ) := by
            have hKnn : 0 ≤ 2 * ((64 / 7 : ℝ) + Ctail) := by positivity
            have hcoef : 1 ≤ 1 + Real.log (L / a) := by linarith
            calc spatialShellConstant (0 : ℝ) *
                  (2 * ((64 / 7 : ℝ) + Ctail) * (a + u) ^ (-1 : ℝ))
                = spatialShellConstant (0 : ℝ) * (2 * ((64 / 7 : ℝ) + Ctail)) *
                    (a + u) ^ (-1 : ℝ) := by ring
              _ ≤ spatialShellConstant (0 : ℝ) * (2 * ((64 / 7 : ℝ) + Ctail)) *
                    (1 + Real.log (L / a)) * (a + u) ^ (-1 : ℝ) := by
                  have hpow_nn : 0 ≤ (a + u) ^ (-1 : ℝ) :=
                    Real.rpow_nonneg (by linarith) _
                  have hCKnn : 0 ≤ spatialShellConstant (0 : ℝ) *
                      (2 * ((64 / 7 : ℝ) + Ctail)) := by positivity
                  have h1 := mul_le_mul_of_nonneg_left hcoef hCKnn
                  calc spatialShellConstant (0 : ℝ) * (2 * ((64 / 7 : ℝ) + Ctail)) *
                        (a + u) ^ (-1 : ℝ)
                      = (spatialShellConstant (0 : ℝ) * (2 * ((64 / 7 : ℝ) + Ctail)) * 1) *
                          (a + u) ^ (-1 : ℝ) := by ring
                    _ ≤ (spatialShellConstant (0 : ℝ) * (2 * ((64 / 7 : ℝ) + Ctail)) *
                          (1 + Real.log (L / a)) * (a + u) ^ (-1 : ℝ)) := by
                        simpa [mul_assoc] using mul_le_mul_of_nonneg_right h1 hpow_nn
        _ ≤ K0 * (1 + Real.log (L / a)) * (a + u) ^ (-1 : ℝ) := by
            have hKule : spatialShellConstant (0 : ℝ) * (2 * ((64 / 7 : ℝ) + Ctail)) ≤ K0 := by
              have hdiff : 0 ≤ spatialShellConstant (0 : ℝ) * (2 * (32 + Ctail)) := by positivity
              have hK0eq : K0 = spatialShellConstant (0 : ℝ) * (2 * ((64 / 7 : ℝ) + Ctail)) +
                  spatialShellConstant (0 : ℝ) * (2 * (32 + Ctail)) := by
                dsimp only [K0]
                rw [hCtail_eq]
                ring
              rw [hK0eq]
              linarith
            have hEt_nn : 0 ≤ (1 + Real.log (L / a)) * (a + u) ^ (-1 : ℝ) :=
              mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
            simpa [mul_assoc] using mul_le_mul_of_nonneg_right hKule hEt_nn
  · -- `a < u`
    have hau : a < u := lt_of_not_ge hua
    have hif_neg : ¬ min L u ≤ a := by
      intro hma
      have hmin_ge_a : a < min L u := by
        rw [lt_min_iff]
        exact ⟨hLa, hau⟩
      linarith
    have hmax : max a u = u := max_eq_right hau.le
    have hWc := hW'
    rw [if_neg hif_neg, hmax] at hWc
    have hlog_ge_a : 0 ≤ Real.log (min L u / a) := by
      apply Real.log_nonneg
      rw [one_le_div ha]
      exact le_of_lt (lt_min hLa hau)
    have hmin_le_L : min L u ≤ L := min_le_left _ _
    have hlog_le : Real.log (min L u / a) ≤ Real.log (L / a) := by
      apply Real.log_le_log (by positivity)
      exact div_le_div_of_nonneg_right hmin_le_L ha.le
    have hE : 1 ≤ 1 + Real.log (L / a) := by
      have : 0 ≤ Real.log (L / a) := by
        apply Real.log_nonneg
        rw [one_le_div ha]
        exact le_of_lt hLa
      linarith
    have hlog_ratio_nn : 0 ≤ Real.log (min L u / a) := hlog_ge_a
    have hA_le : 8 * (4 * (1 + Real.log (min L u / a))) ≤ 32 * (1 + Real.log (L / a)) := by
      nlinarith
    have huexp : u ^ (-(2 - (0 : ℝ))) = u ^ (-(2 : ℝ)) := by norm_num
    have htexp : (1 + (0 : ℝ)) - (3 : ℝ) = -(2 : ℝ) := by norm_num
    rw [huexp, htexp] at hWc
    have hWc' : (∑' m : ℕ,
          (a + L * (1 / 2 : ℝ) ^ (m + 1)) ^ (-(3 : ℝ)) *
            (∑' q : ℕ, spatialSummand (0 : ℝ) (L * (1 / 2 : ℝ) ^ m) u q)) ≤
        spatialShellConstant (0 : ℝ) *
          (u ^ (-(2 : ℝ)) * (32 * (1 + Real.log (L / a))) +
            Ctail * u ^ (-(2 : ℝ))) := by
      refine hWc.trans ?_
      apply mul_le_mul_of_nonneg_left ?_ hCspnn
      exact add_le_add (mul_le_mul_of_nonneg_left hA_le (Real.rpow_nonneg hu.le _)) le_rfl
    have harith := arith_three_zero_gt_a (a := a) (u := u) (C := Ctail)
      (E := 1 + Real.log (L / a)) ha hu hau hCtailnn hE
    calc u * (∑' m : ℕ,
            (a + L * (1 / 2 : ℝ) ^ (m + 1)) ^ (-(3 : ℝ)) *
              (∑' q : ℕ, spatialSummand (0 : ℝ) (L * (1 / 2 : ℝ) ^ m) u q))
          ≤ u * (spatialShellConstant (0 : ℝ) *
              (u ^ (-(2 : ℝ)) * (32 * (1 + Real.log (L / a))) +
                Ctail * u ^ (-(2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hWc' hu.le
        _ = spatialShellConstant (0 : ℝ) *
              (u * (u ^ (-(2 : ℝ)) * (32 * (1 + Real.log (L / a))) +
                Ctail * u ^ (-(2 : ℝ)))) := by ring
        _ ≤ spatialShellConstant (0 : ℝ) *
              (2 * (32 + Ctail) * (1 + Real.log (L / a)) * (a + u) ^ (-1 : ℝ)) :=
            mul_le_mul_of_nonneg_left harith hCspnn
        _ = spatialShellConstant (0 : ℝ) * (2 * (32 + Ctail)) *
              (1 + Real.log (L / a)) * (a + u) ^ (-1 : ℝ) := by ring
        _ ≤ K0 * (1 + Real.log (L / a)) * (a + u) ^ (-1 : ℝ) := by
            have hKale : spatialShellConstant (0 : ℝ) * (2 * (32 + Ctail)) ≤ K0 := by
              have hdiff : 0 ≤ spatialShellConstant (0 : ℝ) * (2 * ((64 / 7 : ℝ) + Ctail)) := by positivity
              have hK0eq : K0 = spatialShellConstant (0 : ℝ) * (2 * (32 + Ctail)) +
                  spatialShellConstant (0 : ℝ) * (2 * ((64 / 7 : ℝ) + Ctail)) := by
                dsimp only [K0]
                rw [hCtail_eq]
                ring
              rw [hK0eq]
              linarith
            have hEt_nn : 0 ≤ (1 + Real.log (L / a)) * (a + u) ^ (-1 : ℝ) :=
              mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
            simpa [mul_assoc] using mul_le_mul_of_nonneg_right hKale hEt_nn

end RieszChaos.ProofsB.S11
