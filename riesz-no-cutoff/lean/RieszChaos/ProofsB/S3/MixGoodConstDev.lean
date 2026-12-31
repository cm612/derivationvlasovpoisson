module

public import RieszChaos.ProofsB.S3.GoodAssemblyAux

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

lemma row_F_dev_bound_scale {lam : ℝ} (hlam : 0 < lam) (row : ScalesRow) (N : ℕ) (j : Fin 2) (hN : 1 ≤ N)
    {C2 Ccap : ℝ} (hC2 : 0 ≤ C2) (hCcap : 0 ≤ Ccap)
    (h4 : (Real.sqrt 3 * Real.sqrt (8 * C2)) *
        lengthScale (3 * (row.h : ℝ) / 2 - radiusExp row j + 1 / 2 -
          (predEta + predDelta) / 2) N ≤ (lam * predictionTarget row N j) / 32)
    (h5 : (signH row N / predictionRadii row N j) *
        (2 / 3 * (2 * (1 / (N : ℝ)) *
          (Ccap * (predictionRadii row N j) ^ (-1 + (row.d : ℝ)))) *
          (N : ℝ) ^ predDelta) ≤ (lam * predictionTarget row N j) / 32)
    (h11 : (signH row N / predictionRadii row N j) *
        ((1 / (N : ℝ)) * (N : ℝ) ^ predDelta) ≤
        (lam * predictionTarget row N j) / 2048) :
    (signH row N / predictionRadii row N j) *
        (Real.sqrt 3 * (Real.sqrt (2 * (((N - 1 : ℕ) : ℝ) *
            (4 * (((1 / (N : ℝ)) ^ 2) *
              (C2 * (N : ℝ) ^ predEta * signH row N))) *
            ((N : ℝ) ^ predDelta))) +
          2 / 3 * (2 * ((1 / (N : ℝ)) *
              (Ccap * (predictionRadii row N j) ^ (-1 + (row.d : ℝ)))) +
            (1 / (N : ℝ))) * ((N : ℝ) ^ predDelta))) ≤
        3 * (lam * predictionTarget row N j) / 32 := by
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  let H : ℝ := signH row N
  let L : ℝ := predictionRadii row N j
  let T : ℝ := (lam * predictionTarget row N j)
  let t : ℝ := (N : ℝ) ^ predDelta
  let B : ℝ := 2 * (1 / (N : ℝ)) * (Ccap * L ^ (-1 + (row.d : ℝ)))
  let sqT : ℝ := Real.sqrt ((2 * ((N - 1 : ℕ) : ℝ) *
    (4 * (((1 / (N : ℝ)) ^ 2) * (C2 * (N : ℝ) ^ predEta * H)))) * t)
  have hTpos : 0 < T := mul_pos hlam (predictionTarget_pos_of_row row N j hN)
  have hsq : (1 / (N : ℝ)) ^ 2 = ((N : ℝ) ^ 2)⁻¹ := by
    field_simp
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN]; simp
  have hforce := force_dev1_le row hN j hC2
  have hforce' : (H / L) * (Real.sqrt 3 * sqT) ≤
      (Real.sqrt 3 * Real.sqrt (8 * C2)) *
        lengthScale (3 * (row.h : ℝ) / 2 - radiusExp row j + 1 / 2 -
          (predEta + predDelta) / 2) N := by
    have h := hforce
    rw [← hsq, ← hcast] at h
    simpa only [H, L, sqT, t] using h
  have hX_le : (H / L) * (Real.sqrt 3 * sqT) ≤ T / 32 := by
    have h4' : (Real.sqrt 3 * Real.sqrt (8 * C2)) *
        lengthScale (3 * (row.h : ℝ) / 2 - radiusExp row j + 1 / 2 -
          (predEta + predDelta) / 2) N ≤ T / 32 := by simpa [T] using h4
    exact le_trans hforce' h4'
  have hY1_le : Real.sqrt 3 * ((H / L) * (2 / 3 * B * t)) ≤
      (7 / 4) * (T / 32) := by
    have h5' : (H / L) * (2 / 3 * B * t) ≤ T / 32 := by
      simpa [H, L, B, t, T] using h5
    have hbracket_nonneg : 0 ≤ (H / L) * (2 / 3 * B * t) := by
      have hHLnn : 0 ≤ H / L := div_nonneg (signH_pos row hN).le
        (predictionRadii_pos row hN j).le
      have hBnn : 0 ≤ B := by
        dsimp [B]
        have hp : 0 ≤ L ^ (-1 + (row.d : ℝ)) :=
          Real.rpow_nonneg (predictionRadii_pos row hN j).le _
        positivity
      have ht : 0 ≤ t := Real.rpow_nonneg hNpos.le _
      positivity
    calc Real.sqrt 3 * ((H / L) * (2 / 3 * B * t))
        ≤ (7 / 4) * ((H / L) * (2 / 3 * B * t)) :=
          mul_le_mul_of_nonneg_right sqrt_three_le hbracket_nonneg
      _ ≤ (7 / 4) * (T / 32) :=
          mul_le_mul_of_nonneg_left h5' (by norm_num)
  have hY2_le : (Real.sqrt 3 * (2 / 3)) *
      ((H / L) * ((1 / (N : ℝ)) * t)) ≤ T / 1024 := by
    have h11' : (H / L) * ((1 / (N : ℝ)) * t) ≤ T / 2048 := by
      simpa [H, L, t, T] using h11
    have hbase_nonneg : 0 ≤ (H / L) * ((1 / (N : ℝ)) * t) := by
      have hHLnn : 0 ≤ H / L := div_nonneg (signH_pos row hN).le
        (predictionRadii_pos row hN j).le
      have ht : 0 ≤ t := Real.rpow_nonneg hNpos.le _
      positivity
    have hcoef : Real.sqrt 3 * (2 / 3) ≤ 2 := by
      nlinarith [sqrt_three_le, Real.sqrt_nonneg 3]
    calc (Real.sqrt 3 * (2 / 3)) * ((H / L) * ((1 / (N : ℝ)) * t))
        ≤ 2 * ((H / L) * ((1 / (N : ℝ)) * t)) :=
          mul_le_mul_of_nonneg_right hcoef hbase_nonneg
      _ ≤ 2 * (T / 2048) := mul_le_mul_of_nonneg_left h11' (by norm_num)
      _ = T / 1024 := by ring
  have hdecomp : (H / L) *
        (Real.sqrt 3 * (sqT +
          2 / 3 * (B + 1 / (N : ℝ)) * t)) =
      (H / L) * (Real.sqrt 3 * sqT) +
        Real.sqrt 3 * ((H / L) * (2 / 3 * B * t)) +
        (Real.sqrt 3 * (2 / 3)) * ((H / L) * ((1 / (N : ℝ)) * t)) := by
    ring
  have hfinal : (H / L) *
        (Real.sqrt 3 * (sqT +
          2 / 3 * (B + 1 / (N : ℝ)) * t)) ≤ 3 * T / 32 := by
    rw [hdecomp]
    have h7 : (7 / 4) * (T / 32) = 7 * T / 128 := by ring
    have h2' : T / 1024 = T / 1024 := rfl
    linarith [hX_le, hY1_le, hY2_le, hTpos]
  have hsqrt_eq : Real.sqrt (2 * (((N - 1 : ℕ) : ℝ) *
        (4 * (((1 / (N : ℝ)) ^ 2) * (C2 * (N : ℝ) ^ predEta * signH row N))) *
        ((N : ℝ) ^ predDelta))) = sqT := by
    dsimp [sqT]
    congr 1
    ring
  have hinner_eq : 2 / 3 * (2 * ((1 / (N : ℝ)) *
        (Ccap * (predictionRadii row N j) ^ (-1 + (row.d : ℝ)))) +
        (1 / (N : ℝ))) * ((N : ℝ) ^ predDelta) =
      2 / 3 * (B + 1 / (N : ℝ)) * t := by
    dsimp [B, t]
    ring
  rw [hsqrt_eq, hinner_eq]
  change (H / L) * (Real.sqrt 3 * (sqT + 2 / 3 * (B + 1 / (N : ℝ)) * t)) ≤
    3 * T / 32
  exact hfinal


end RieszChaos.ProofsB
