module

public import RieszChaos.ProofsB.S3.GoodMainArithmetic

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos

lemma sqrt_lengthScale (p : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    Real.sqrt (lengthScale p N) = lengthScale (p / 2) N := by
  unfold lengthScale
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]
  congr 1
  ring

lemma signH_div_radii_eq (row : ScalesRow) (N : ℕ) (j : Fin 2) (hN : 1 ≤ N) :
    signH row N / predictionRadii row N j =
      lengthScale ((row.h : ℝ) - radiusExp row j) N := by
  rw [show signH row N = lengthScale (row.h : ℝ) N from rfl,
    predictionRadii_eq_lengthScale_target row N j, div_eq_mul_inv,
    lengthScale_inv (radiusExp row j) hN, lengthScale_mul _ _ hN]
  congr 1

lemma force_dev1_le (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (j : Fin 2)
    {C2 : ℝ} (hC2 : 0 ≤ C2) :
    (signH row N / predictionRadii row N j) *
        (Real.sqrt 3 * Real.sqrt (2 * ((N : ℝ) - 1) *
          (4 * (((N : ℝ) ^ 2)⁻¹ *
            (C2 * (N : ℝ) ^ predEta * signH row N))) *
          (N : ℝ) ^ predDelta)) ≤
      (Real.sqrt 3 * Real.sqrt (8 * C2)) *
        lengthScale (3 * (row.h : ℝ) / 2 - radiusExp row j + 1 / 2 -
          (predEta + predDelta) / 2) N := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hNm1nn : 0 ≤ (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  let H : ℝ := signH row N
  let L : ℝ := predictionRadii row N j
  have hHnn : 0 ≤ H := (signH_pos row hN).le
  have hLpos : 0 < L := predictionRadii_pos row hN j
  have hH := show H = lengthScale (row.h : ℝ) N from rfl
  have hL := show L = lengthScale (radiusExp row j) N from
    predictionRadii_eq_lengthScale_target row N j
  have hHL : H / L = lengthScale ((row.h : ℝ) - radiusExp row j) N :=
    signH_div_radii_eq row N j hN
  -- bound the radicand
  have hrad : 2 * ((N : ℝ) - 1) *
        (4 * (((N : ℝ) ^ 2)⁻¹ * (C2 * (N : ℝ) ^ predEta * H))) *
        (N : ℝ) ^ predDelta ≤
      8 * C2 * lengthScale (1 + (row.h : ℝ) - predEta - predDelta) N := by
    have hprod : ((N : ℝ) ^ 2)⁻¹ * (C2 * (N : ℝ) ^ predEta * H) *
          (N : ℝ) ^ predDelta =
        C2 * lengthScale (2 + (row.h : ℝ) - predEta - predDelta) N := by
      rw [inv_sq_N_eq_lengthScale N hN, rpow_eq_lengthScale predEta N,
        rpow_eq_lengthScale predDelta N, hH]
      have ha : lengthScale (2 : ℝ) N * lengthScale (-predEta) N *
            lengthScale (row.h : ℝ) N * lengthScale (-predDelta) N =
          lengthScale (2 + (-predEta) + (row.h : ℝ) + (-predDelta)) N :=
        lengthScale_prod4 _ _ _ _ hN
      calc lengthScale (2 : ℝ) N * (C2 * lengthScale (-predEta) N *
              lengthScale (row.h : ℝ) N) * lengthScale (-predDelta) N
          = C2 * (lengthScale (2 : ℝ) N * lengthScale (-predEta) N *
              lengthScale (row.h : ℝ) N * lengthScale (-predDelta) N) := by ring
        _ = C2 * lengthScale (2 + (-predEta) + (row.h : ℝ) + (-predDelta)) N := by
            rw [ha]
        _ = C2 * lengthScale (2 + (row.h : ℝ) - predEta - predDelta) N := by
            congr 2
            ring
    have hN_eq : (N : ℝ) = lengthScale (-1) N := by
      have h := rpow_eq_lengthScale 1 N
      simpa using h
    have hle : ((N : ℝ) - 1) * (((N : ℝ) ^ 2)⁻¹ *
          (C2 * (N : ℝ) ^ predEta * H) * (N : ℝ) ^ predDelta) ≤
        C2 * lengthScale (1 + (row.h : ℝ) - predEta - predDelta) N := by
      rw [hprod]
      have hNle : (N : ℝ) - 1 ≤ lengthScale (-1) N := by
        linarith [hN_eq]
      have hls_nonneg : 0 ≤ C2 * lengthScale (2 + (row.h : ℝ) - predEta - predDelta) N :=
        mul_nonneg hC2 (lengthScale_nonneg _ hN)
      calc ((N : ℝ) - 1) * (C2 * lengthScale (2 + (row.h : ℝ) - predEta - predDelta) N)
          ≤ lengthScale (-1) N * (C2 * lengthScale (2 + (row.h : ℝ) - predEta - predDelta) N) := by
            gcongr
        _ = C2 * (lengthScale (-1) N * lengthScale (2 + (row.h : ℝ) - predEta - predDelta) N) := by
            ring
        _ = C2 * lengthScale (1 + (row.h : ℝ) - predEta - predDelta) N := by
            rw [lengthScale_mul (-1) (2 + (row.h : ℝ) - predEta - predDelta) hN]
            congr 2
            ring
    have hrewrite : 2 * ((N : ℝ) - 1) *
          (4 * (((N : ℝ) ^ 2)⁻¹ * (C2 * (N : ℝ) ^ predEta * H))) *
          (N : ℝ) ^ predDelta =
        8 * (((N : ℝ) - 1) * (((N : ℝ) ^ 2)⁻¹ *
          (C2 * (N : ℝ) ^ predEta * H) * (N : ℝ) ^ predDelta)) := by ring
    rw [hrewrite]
    calc 8 * (((N : ℝ) - 1) * (((N : ℝ) ^ 2)⁻¹ *
            (C2 * (N : ℝ) ^ predEta * H) * (N : ℝ) ^ predDelta))
        ≤ 8 * (C2 * lengthScale (1 + (row.h : ℝ) - predEta - predDelta) N) := by
          gcongr
      _ = 8 * C2 * lengthScale (1 + (row.h : ℝ) - predEta - predDelta) N := by ring
  have hRnn : 0 ≤ 2 * ((N : ℝ) - 1) *
        (4 * (((N : ℝ) ^ 2)⁻¹ * (C2 * (N : ℝ) ^ predEta * H))) *
        (N : ℝ) ^ predDelta := by
    have h1 : 0 ≤ ((N : ℝ) ^ 2)⁻¹ * (C2 * (N : ℝ) ^ predEta * H) := by
      have := Real.rpow_nonneg hNpos.le predEta
      have := (inv_nonneg.mpr (sq_nonneg (N : ℝ)))
      positivity
    have h2 := Real.rpow_nonneg hNpos.le predDelta
    positivity
  have hsqrt_le : Real.sqrt (2 * ((N : ℝ) - 1) *
        (4 * (((N : ℝ) ^ 2)⁻¹ * (C2 * (N : ℝ) ^ predEta * H))) *
        (N : ℝ) ^ predDelta) ≤
      Real.sqrt (8 * C2 * lengthScale (1 + (row.h : ℝ) - predEta - predDelta) N) :=
    Real.sqrt_le_sqrt hrad
  have hsqrt_mul : Real.sqrt (8 * C2 *
        lengthScale (1 + (row.h : ℝ) - predEta - predDelta) N) =
      Real.sqrt (8 * C2) *
        lengthScale ((1 + (row.h : ℝ) - predEta - predDelta) / 2) N := by
    rw [Real.sqrt_mul (by positivity)]
    rw [sqrt_lengthScale _ hN]
  have hHLnn : 0 ≤ H / L := div_nonneg hHnn hLpos.le
  have hstep1 : Real.sqrt 3 * Real.sqrt (2 * ((N : ℝ) - 1) *
        (4 * (((N : ℝ) ^ 2)⁻¹ * (C2 * (N : ℝ) ^ predEta * H))) *
        (N : ℝ) ^ predDelta) ≤
      Real.sqrt 3 * (Real.sqrt (8 * C2) *
        lengthScale ((1 + (row.h : ℝ) - predEta - predDelta) / 2) N) := by
    rw [← hsqrt_mul]
    exact mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg 3)
  have hstep2 : (H / L) * (Real.sqrt 3 * Real.sqrt (2 * ((N : ℝ) - 1) *
        (4 * (((N : ℝ) ^ 2)⁻¹ * (C2 * (N : ℝ) ^ predEta * H))) *
        (N : ℝ) ^ predDelta)) ≤
      (H / L) * (Real.sqrt 3 * (Real.sqrt (8 * C2) *
        lengthScale ((1 + (row.h : ℝ) - predEta - predDelta) / 2) N)) :=
    mul_le_mul_of_nonneg_left hstep1 hHLnn
  refine le_trans hstep2 ?_
  have hfinal : (H / L) * (Real.sqrt 3 * (Real.sqrt (8 * C2) *
        lengthScale ((1 + (row.h : ℝ) - predEta - predDelta) / 2) N)) =
      (Real.sqrt 3 * Real.sqrt (8 * C2)) *
        lengthScale (3 * (row.h : ℝ) / 2 - radiusExp row j + 1 / 2 -
          (predEta + predDelta) / 2) N := by
    rw [hHL]
    calc lengthScale ((row.h : ℝ) - radiusExp row j) N *
          (Real.sqrt 3 * (Real.sqrt (8 * C2) *
            lengthScale ((1 + (row.h : ℝ) - predEta - predDelta) / 2) N))
        = (Real.sqrt 3 * Real.sqrt (8 * C2)) *
            (lengthScale ((row.h : ℝ) - radiusExp row j) N *
              lengthScale ((1 + (row.h : ℝ) - predEta - predDelta) / 2) N) := by ring
      _ = (Real.sqrt 3 * Real.sqrt (8 * C2)) *
            lengthScale (((row.h : ℝ) - radiusExp row j) +
              ((1 + (row.h : ℝ) - predEta - predDelta) / 2)) N := by
          rw [lengthScale_mul _ _ hN]
      _ = (Real.sqrt 3 * Real.sqrt (8 * C2)) *
            lengthScale (3 * (row.h : ℝ) / 2 - radiusExp row j + 1 / 2 -
              (predEta + predDelta) / 2) N := by
          congr 2
          ring
  rw [hfinal]

lemma gap_cond11 :
    ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      targetExp row j + (1 / 10 : ℝ) ≤
        (row.h : ℝ) - radiusExp row j + 1 - predDelta := by
  intro row hrow j
  rcases hrow with rfl | rfl <;> fin_cases j <;>
    norm_num [targetExp, radiusExp, predictionA0, predictionA1, predictionKappa, predDelta,
      scalesRowSubcritical, scalesRowCoulomb]

lemma extra_bind_eq (row : ScalesRow) (N : ℕ) (j : Fin 2) (hN : 1 ≤ N) :
    (signH row N / predictionRadii row N j) *
        ((1 / (N : ℝ)) * (N : ℝ) ^ predDelta) =
      lengthScale ((row.h : ℝ) - radiusExp row j + 1 - predDelta) N := by
  have hHL := signH_div_radii_eq row N j hN
  have hInv : (1 / (N : ℝ)) = lengthScale 1 N := by
    rw [div_eq_mul_inv, one_mul, inv_eq_lengthScale_one]
  have hrpow : (N : ℝ) ^ predDelta = lengthScale (-predDelta) N := rpow_eq_lengthScale _ _
  rw [hHL, hInv, hrpow, ← mul_assoc, lengthScale_prod3 _ _ _ hN]
  congr 1

lemma eventual_cond4 {C2 : ℝ} (hC2 : 0 ≤ C2) :
    ∀ᶠ N : ℕ in atTop, ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      (Real.sqrt 3 * Real.sqrt (8 * C2)) *
          lengthScale (3 * (row.h : ℝ) / 2 - radiusExp row j + 1 / 2 -
            (predEta + predDelta) / 2) N ≤
        predictionTarget row N j / 32 := by
  have hC : 0 ≤ Real.sqrt 3 * Real.sqrt (8 * C2) := by positivity
  filter_upwards [eventual_uniform_scale_bound (C := Real.sqrt 3 * Real.sqrt (8 * C2))
      (c := 32) (ε := 1 / 100) hC (by norm_num) (by norm_num)
      (p := fun row j => 3 * (row.h : ℝ) / 2 - radiusExp row j + 1 / 2 -
        (predEta + predDelta) / 2)
      (q := fun row j => targetExp row j) gap_cond4,
    eventually_ge_atTop 1] with N hN hN1
  intro row hrow j
  rw [predictionTarget_eq_lengthScale_target]
  exact hN row hrow j

lemma eventual_cond11 :
    ∀ᶠ N : ℕ in atTop, ∀ row, IsSignScaleRow row → ∀ j : Fin 2,
      (signH row N / predictionRadii row N j) *
          ((1 / (N : ℝ)) * (N : ℝ) ^ predDelta) ≤
        predictionTarget row N j / 2048 := by
  filter_upwards [eventual_uniform_scale_bound (C := 1) (c := 2048) (ε := 1 / 10)
      (by norm_num) (by norm_num) (by norm_num)
      (p := fun row j => (row.h : ℝ) - radiusExp row j + 1 - predDelta)
      (q := fun row j => targetExp row j) gap_cond11,
    eventually_ge_atTop 1] with N hN hN1
  intro row hrow j
  have hEq := extra_bind_eq row N j hN1
  rw [hEq, predictionTarget_eq_lengthScale_target]
  simpa using hN row hrow j

lemma predictionTarget_pos_of_row (row : ScalesRow) (N : ℕ) (j : Fin 2) (hN : 1 ≤ N) :
    0 < predictionTarget row N j := by
  rw [predictionTarget_eq_lengthScale_target]
  exact lengthScale_pos (targetExp row j) hN

end RieszChaos
