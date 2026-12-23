module

public import CoulombCutoff.Long.S4Pair.ShortAverageFinalDefs
public import CoulombCutoff.Long.S4Pair.RowgAux
public import CoulombCutoff.Long.S4Pair.ShortAverageRetainedCharge
public import CoulombCutoff.Long.S4Pair.ShortAverageTransfer
public import CoulombCutoff.Long.S4Pair.ShortAverageStoppedTimes

/-!
# rev3 section 4.7, `int_R_small`: the numerical budget (node B.4.14)

Proves `ShortAvgNumericsStatement`: the scale relations, the point cost `O(L^{-1/20} p)` and the
block and exponential terms, with `σ' ≤ min(c/2, κ)` and `a = 1/20` (see
`harness/notes/audit-int_R_small.md`, section 2).
-/

@[expose] public section

namespace CoulombCutoff

open Real Finset MeasureTheory Set Filter
open scoped ENNReal

/-- `L = lScale N ≥ 1` for `N ≥ 1`. -/
theorem sNum_lScale_ge_one {N : ℕ} (hN : 1 ≤ N) : 1 ≤ lScale N :=
  Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)

/-- `N = L^{42}` with `L = N^{1/42}`. -/
theorem sNum_N_eq {N : ℕ} : (N : ℝ) = lScale N ^ (42 : ℝ) := by
  unfold lScale
  rw [← Real.rpow_mul (Nat.cast_nonneg N)]
  norm_num

/-- `ε = N^{-β} = L^{-42β}`. -/
theorem sNum_cutoff_eq (β : ℝ) (N : ℕ) : cutoffScale β N = lScale N ^ (-(42 * β)) := by
  unfold cutoffScale lScale
  rw [← Real.rpow_mul (Nat.cast_nonneg N)]
  congr 1
  ring

/-- `log N ≤ 4200 L^{1/100}`. -/
theorem sNum_log_le {N : ℕ} : Real.log N ≤ 4200 * lScale N ^ (1 / 100 : ℝ) := by
  have h := Real.log_le_rpow_div (x := (N : ℝ)) (ε := 1 / 4200) (Nat.cast_nonneg N) (by norm_num)
  have e : (N : ℝ) ^ (1 / 4200 : ℝ) = lScale N ^ (1 / 100 : ℝ) := by
    unfold lScale
    rw [← Real.rpow_mul (Nat.cast_nonneg N)]
    norm_num
  rw [e] at h
  have h2 : lScale N ^ (1 / 100 : ℝ) / (1 / 4200 : ℝ) = 4200 * lScale N ^ (1 / 100 : ℝ) := by
    ring
  linarith

/-- The summand of the point cost is bounded uniformly for `r ∈ [ε, R]`. -/
theorem sNum_summand_le {r R ε m M Λ Cm q FC As L1 Ξ X0 Q N : ℝ} (hε : 0 < ε)
    (hεr : ε ≤ r) (hrR : r ≤ R) (hΛ : 0 ≤ Λ) (hCm : 0 ≤ Cm) (_hq : 0 ≤ q) (_hM : 0 ≤ M)
    (hm : 0 < m) (hN : 0 < N) (hQ : 0 ≤ Q) (hAs : 0 ≤ As) (hL1 : 0 ≤ L1)
    (hΞ : As + L1 ≤ Ξ) (hX0 : X0 = 2 * Λ / (N * m * ε)) :
    6 * Λ * r * Q + 2 * (2 * (2 * Λ * Cm * (r + m ^ 2 * M) + q * FC) + As * (2 * Λ / (N * m * r))
      + L1 * (2 * Λ / (N * m * r))) * Q ≤
    6 * Λ * R * Q + 2 * (2 * (2 * Λ * Cm * (R + m ^ 2 * M) + q * FC) + Ξ * X0) * Q := by
  have hr : 0 < r := hε.trans_le hεr
  have hR : 0 < R := hr.trans_le hrR
  have hX : 2 * Λ / (N * m * r) ≤ 2 * Λ / (N * m * ε) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left hεr (by positivity)
  have hXX : As * (2 * Λ / (N * m * r)) + L1 * (2 * Λ / (N * m * r)) ≤ Ξ * X0 := by
    rw [hX0, ← add_mul]
    exact mul_le_mul hΞ hX (by positivity) (by linarith)
  have h1 : 6 * Λ * r * Q ≤ 6 * Λ * R * Q := by
    apply mul_le_mul_of_nonneg_right _ hQ
    exact mul_le_mul_of_nonneg_left hrR (by positivity)
  have h2 : 2 * Λ * Cm * (r + m ^ 2 * M) ≤ 2 * Λ * Cm * (R + m ^ 2 * M) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have hin : 2 * (2 * (2 * Λ * Cm * (r + m ^ 2 * M) + q * FC) + As * (2 * Λ / (N * m * r))
      + L1 * (2 * Λ / (N * m * r))) ≤
      2 * (2 * (2 * Λ * Cm * (R + m ^ 2 * M) + q * FC) + Ξ * X0) := by
    linarith
  have hin2 := mul_le_mul_of_nonneg_right hin hQ
  linarith


/-- The bracket of the uniform shell bound (the value after `shellScaleLong ≤ 4 τ`). -/
noncomputable def sNumY (Λ Q R m M q FC X0 Ξ Cm : ℝ) : ℝ :=
  6 * Λ * R * Q + 2 * (2 * (2 * Λ * Cm * (R + m ^ 2 * M) + q * FC) + Ξ * X0) * Q

/-- The exponent bound of the uniform shell bound, with explicit atoms. -/
theorem sNum_Y_le {L CΛ CA Cm Co σ γ e m1 a b Λ Q R m M q FC X0 Ξ Nr ε : ℝ} (hL : 1 ≤ L)
    (hΛ : Λ = CΛ * L ^ σ) (hQ : Q = CA * L ^ σ * L ^ a) (hR : R = 4 * L ^ (-γ))
    (hm : m = L ^ (-e)) (hM : M = CA * L ^ σ * L ^ m1) (hq : q = Co * L ^ a)
    (hN : Nr = L ^ (42 : ℝ)) (hε : ε = L ^ (-b))
    (hFC : FC = 2 * Λ / (Nr * m * L ^ (-20 : ℝ)) + 2 * Λ / (Nr * m * ε * L ^ (11 / 10 : ℝ)))
    (hX0 : X0 = 2 * Λ / (Nr * m * ε)) (hΞ : Ξ = (4200 * Co + 1) * L ^ (1 / 10 : ℝ))
    (hCΛ : 0 ≤ CΛ) (hCA : 0 ≤ CA) (hCm : 0 ≤ Cm) (hCo : 0 ≤ Co)
    (h1 : 2 * σ - γ ≤ -(1 / 12)) (h3 : 3 * σ - 2 * e + m1 ≤ -(1 / 12))
    (h4a : a + 2 * σ + e - 22 ≤ -(1 / 12)) (h4b : a + 2 * σ + e + b - 431 / 10 ≤ -(1 / 12))
    (h5 : 2 * σ + e + b - 42 + 1 / 10 ≤ -(1 / 12)) :
    sNumY Λ Q R m M q FC X0 Ξ Cm ≤
      ((24 * CΛ * CA + 32 * CΛ * Cm * CA) + 8 * CΛ * Cm * CA ^ 2 + 8 * Co * CΛ * CA +
        8 * Co * CΛ * CA + 4 * (4200 * Co + 1) * CΛ * CA) * L ^ (a + -(1 / 12)) := by
  have hL0 : 0 < L := by linarith
  have key : sNumY Λ Q R m M q FC X0 Ξ Cm =
      (24 * CΛ * CA + 32 * CΛ * Cm * CA) * L ^ (σ + σ + -γ + a) +
      8 * CΛ * Cm * CA ^ 2 * L ^ (σ + σ + σ + -e + -e + m1 + a) +
      8 * Co * CΛ * CA * L ^ (a + σ + -42 + e + 20 + σ + a) +
      8 * Co * CΛ * CA * L ^ (a + σ + -42 + e + b + -(11 / 10) + σ + a) +
      4 * (4200 * Co + 1) * CΛ * CA * L ^ (1 / 10 + σ + -42 + e + b + σ + a) := by
    unfold sNumY
    subst hΛ hQ hR hm hM hq hΞ hX0 hFC hN hε
    simp only [Real.rpow_add hL0, Real.rpow_neg hL0.le, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [key]
  have hX : 0 ≤ L ^ (a + -(1 / 12)) := Real.rpow_nonneg hL0.le _
  have b1 : L ^ (σ + σ + -γ + a) ≤ L ^ (a + -(1 / 12)) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have b3 : L ^ (σ + σ + σ + -e + -e + m1 + a) ≤ L ^ (a + -(1 / 12)) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have b4a : L ^ (a + σ + -42 + e + 20 + σ + a) ≤ L ^ (a + -(1 / 12)) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have b4b : L ^ (a + σ + -42 + e + b + -(11 / 10) + σ + a) ≤ L ^ (a + -(1 / 12)) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have b5 : L ^ (1 / 10 + σ + -42 + e + b + σ + a) ≤ L ^ (a + -(1 / 12)) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have c1 : 0 ≤ 24 * CΛ * CA + 32 * CΛ * Cm * CA := by positivity
  have c3 : 0 ≤ 8 * CΛ * Cm * CA ^ 2 := by positivity
  have c4 : 0 ≤ 8 * Co * CΛ * CA := by positivity
  have c5 : 0 ≤ 4 * (4200 * Co + 1) * CΛ * CA := by positivity
  calc _ ≤ (24 * CΛ * CA + 32 * CΛ * Cm * CA) * L ^ (a + -(1 / 12)) +
        8 * CΛ * Cm * CA ^ 2 * L ^ (a + -(1 / 12)) +
        8 * Co * CΛ * CA * L ^ (a + -(1 / 12)) +
        8 * Co * CΛ * CA * L ^ (a + -(1 / 12)) +
        4 * (4200 * Co + 1) * CΛ * CA * L ^ (a + -(1 / 12)) := by
        gcongr
    _ = _ := by ring


/-- The exponent inequalities behind `ShortAvgNumericsStatement`: scale relations and the
margins of the point cost, with `σ ≤ κ` and `κ < 10^{-5}`. -/
theorem shortAvg_numeric_exponents {β κ σ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) (_hσ0 : 0 ≤ σ) (hσκ : σ ≤ κ) :
    let y := yExp β; let a := aExp β κ; let γ := gammaExp β κ; let e := eExp β κ
    let m1 := max (aStar β) (2 * y)
    e ≤ 20 ∧ 0 ≤ e ∧ σ ≤ e - m1 - 5 ∧ σ ≤ 2 * e - m1 - (21 + y) ∧
    2 * σ - γ ≤ -(1 / 12) ∧ 3 * σ - 2 * e + m1 ≤ -(1 / 12) ∧
    a + e - 22 + 2 * σ ≤ -(1 / 12) ∧ a + e + y - 221 / 10 + 2 * σ ≤ -(1 / 12) ∧
    2 * σ + e + y - 21 + 1 / 10 ≤ -(1 / 12) ∧ a + y - 8 + σ ≤ -(1 / 4) := by
  obtain ⟨h1, h2⟩ := hβ
  obtain ⟨k1, k2⟩ := hκ
  intro y a γ e m1
  have hy : y = 42 * β - 21 := rfl
  have ha : a = max ((42 + 4 * y) / 11) ((29 * y - 21) / 10) + 10 * κ := rfl
  have hγ : γ = max ((42 + 4 * y) / 11) ((29 * y - 21) / 10) + 9 * κ := rfl
  have he : e = max (21 - 3 * ((42 + 4 * y) / 11) / 2) ((21 + 3 * y) / 2) + 12 * κ := rfl
  have hm1 : m1 = max ((42 + 4 * y) / 11) (2 * y) := rfl
  clear_value y a γ e m1
  have hy0 : 0 ≤ y := by linarith
  have hy1 : y ≤ 63 / 25 := by linarith
  rcases max_choice ((42 + 4 * y) / 11) ((29 * y - 21) / 10) with h1' | h1' <;>
  rcases max_choice (21 - 3 * ((42 + 4 * y) / 11) / 2) ((21 + 3 * y) / 2) with h2' | h2' <;>
  rcases max_choice ((42 + 4 * y) / 11) (2 * y) with h3' | h3' <;>
  · rw [h1'] at ha hγ <;> rw [h2'] at he <;> rw [h3'] at hm1
    have := le_max_left ((42 + 4 * y) / 11) ((29 * y - 21) / 10)
    have := le_max_right ((42 + 4 * y) / 11) ((29 * y - 21) / 10)
    have := le_max_left (21 - 3 * ((42 + 4 * y) / 11) / 2) ((21 + 3 * y) / 2)
    have := le_max_right (21 - 3 * ((42 + 4 * y) / 11) / 2) ((21 + 3 * y) / 2)
    have := le_max_left ((42 + 4 * y) / 11) (2 * y)
    have := le_max_right ((42 + 4 * y) / 11) (2 * y)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The point cost is bounded by `C L^{a-1/20}` for `N ≥ 3`. -/
theorem sNum_pointCost_le {β κ σ CΛ CA Cm Co : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 3 ≤ N) (hσ0 : 0 ≤ σ)
    (hσκ : σ ≤ κ) (hCΛ : 0 ≤ CΛ) (hCA : 0 ≤ CA) (hCm : 0 ≤ Cm) (hCo : 0 ≤ Co) :
    shortAvgPointCost β κ N (CΛ * lScale N ^ σ) (CA * lScale N ^ σ * M1Long β N) Cm
        (Co * pLong β κ N) (Co * Real.log N) (CA * lScale N ^ σ * pLong β κ N) ≤
      (5 * 4200 * ((24 * CΛ * CA + 32 * CΛ * Cm * CA) + 8 * CΛ * Cm * CA ^ 2 +
        8 * Co * CΛ * CA + 8 * Co * CΛ * CA + 4 * (4200 * Co + 1) * CΛ * CA)) *
        lScale N ^ (aExp β κ + -(1 / 20)) := by
  have hN1 : 1 ≤ N := by omega
  have hL : 1 ≤ lScale N := sNum_lScale_ge_one hN1
  have hL0 : 0 < lScale N := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < cutoffScale β N := capAux_cutoffScale_pos β hN1
  have hm : 0 < mLong β κ N := Real.rpow_pos_of_pos hL0 _
  have hlogle := sNum_log_le (N := N)
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  have hmono : lScale N ^ (1 / 100 : ℝ) ≤ lScale N ^ (1 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hL1 : 0 ≤ lScale N ^ (1 / 10 : ℝ) := Real.rpow_nonneg hL0.le _
  have hΞ : Co * Real.log N + lScale N ^ (1 / 10 : ℝ) ≤
      (4200 * Co + 1) * lScale N ^ (1 / 10 : ℝ) := by
    have h4 : Real.log N ≤ 4200 * lScale N ^ (1 / 10 : ℝ) := hlogle.trans (by linarith)
    have h1 := mul_le_mul_of_nonneg_left h4 hCo
    have e : (4200 * Co + 1) * lScale N ^ (1 / 10 : ℝ) =
        Co * (4200 * lScale N ^ (1 / 10 : ℝ)) + lScale N ^ (1 / 10 : ℝ) := by ring
    rw [e]
    linarith
  have hsum : ∀ k ∈ Finset.range (shellCountLong β κ N + 1),
      6 * (CΛ * lScale N ^ σ) * shellScaleLong β N k * (CA * lScale N ^ σ * pLong β κ N) +
        2 * (shortAvgFarLevel β κ N (CΛ * lScale N ^ σ) (CA * lScale N ^ σ * M1Long β N) Cm
            (Co * pLong β κ N) k +
          Co * Real.log N * (2 * (CΛ * lScale N ^ σ) / (N * mLong β κ N * shellScaleLong β N k)) +
          lScale N ^ (1 / 10 : ℝ) * (2 * (CΛ * lScale N ^ σ) /
            (N * mLong β κ N * shellScaleLong β N k))) * (CA * lScale N ^ σ * pLong β κ N) ≤
      sNumY (CΛ * lScale N ^ σ) (CA * lScale N ^ σ * pLong β κ N) (4 * tauLong β κ N)
        (mLong β κ N) (CA * lScale N ^ σ * M1Long β N) (Co * pLong β κ N)
        (shortAvgFarCap β κ N (CΛ * lScale N ^ σ))
        (2 * (CΛ * lScale N ^ σ) / ((N : ℝ) * mLong β κ N * cutoffScale β N))
        ((4200 * Co + 1) * lScale N ^ (1 / 10 : ℝ)) Cm := by
    intro k hk
    have hk' : k ≤ shellCountLong β κ N := by
      have := Finset.mem_range.mp hk
      omega
    have hr0 : 0 < shellScaleLong β N k := shellScaleLong_pos β hN1 k
    have hεr : cutoffScale β N ≤ shellScaleLong β N k := by
      unfold shellScaleLong
      have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      exact le_mul_of_one_le_left hε.le this
    have hrR : shellScaleLong β N k ≤ 4 * tauLong β κ N :=
      shellScaleLong_le_four_tau hβ hκ hN1 hk'
    have hM : 0 ≤ CA * lScale N ^ σ * M1Long β N := by
      unfold M1Long; positivity
    have hQ : 0 ≤ CA * lScale N ^ σ * pLong β κ N := by
      unfold pLong; positivity
    have hΛ : 0 ≤ CΛ * lScale N ^ σ := by positivity
    have hAs : 0 ≤ Co * Real.log N := mul_nonneg hCo hlog0
    have hL1' : 0 ≤ lScale N ^ (1 / 10 : ℝ) := hL1
    have hN' : (0 : ℝ) < N := hN0
    have := sNum_summand_le (r := shellScaleLong β N k) (R := 4 * tauLong β κ N)
      (ε := cutoffScale β N) (m := mLong β κ N) (M := CA * lScale N ^ σ * M1Long β N)
      (Λ := CΛ * lScale N ^ σ) (Cm := Cm) (q := Co * pLong β κ N)
      (FC := shortAvgFarCap β κ N (CΛ * lScale N ^ σ)) (As := Co * Real.log N)
      (L1 := lScale N ^ (1 / 10 : ℝ)) (Ξ := (4200 * Co + 1) * lScale N ^ (1 / 10 : ℝ))
      (X0 := 2 * (CΛ * lScale N ^ σ) / ((N : ℝ) * mLong β κ N * cutoffScale β N))
      (Q := CA * lScale N ^ σ * pLong β κ N) (N := (N : ℝ))
      hε hεr hrR hΛ hCm (by unfold pLong; positivity) (by unfold M1Long; positivity) hm hN'
      hQ hAs hL1' hΞ rfl
    unfold shortAvgFarLevel
    exact this
  have hYnn : 0 ≤ sNumY (CΛ * lScale N ^ σ) (CA * lScale N ^ σ * pLong β κ N)
      (4 * tauLong β κ N) (mLong β κ N) (CA * lScale N ^ σ * M1Long β N) (Co * pLong β κ N)
      (shortAvgFarCap β κ N (CΛ * lScale N ^ σ))
      (2 * (CΛ * lScale N ^ σ) / ((N : ℝ) * mLong β κ N * cutoffScale β N))
      ((4200 * Co + 1) * lScale N ^ (1 / 10 : ℝ)) Cm := by
    unfold sNumY shortAvgFarCap tauLong mLong M1Long pLong cutoffScale
    positivity
  obtain ⟨-, -, -, -, E5, E6, E7, E8, E9, -⟩ := shortAvg_numeric_exponents hβ hκ hσ0 hσκ
  have hy : yExp β = 42 * β - 21 := rfl
  have hYb := sNum_Y_le (L := lScale N) (CΛ := CΛ) (CA := CA) (Cm := Cm) (Co := Co) (σ := σ)
    (γ := gammaExp β κ) (e := eExp β κ) (m1 := max (aStar β) (2 * yExp β)) (a := aExp β κ)
    (b := 42 * β) hL rfl rfl rfl rfl rfl rfl (sNum_N_eq (N := N)) (sNum_cutoff_eq β N) rfl rfl
    rfl hCΛ hCA hCm hCo E5 E6 (by linarith) (by linarith) (by linarith)
  unfold shortAvgPointCost
  refine le_trans (Finset.sum_le_card_nsmul _ _ _ hsum) ?_
  rw [Finset.card_range, nsmul_eq_mul]
  push_cast
  have hK : (shellCountLong β κ N : ℝ) + 1 ≤ 5 * Real.log N :=
    shellCountLong_add_one_le hβ hκ.1 hN
  have step1 := mul_le_mul_of_nonneg_right (show (shellCountLong β κ N : ℝ) + 1 ≤
      5 * (4200 * lScale N ^ (1 / 100 : ℝ)) by linarith [hlogle]) hYnn
  have step2 := mul_le_mul_of_nonneg_left hYb
    (show (0 : ℝ) ≤ 5 * (4200 * lScale N ^ (1 / 100 : ℝ)) by positivity)
  have hpow : lScale N ^ (1 / 100 : ℝ) * lScale N ^ (aExp β κ + -(1 / 12)) ≤
      lScale N ^ (aExp β κ + -(1 / 20)) := by
    rw [← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hC : (0 : ℝ) ≤ (24 * CΛ * CA + 32 * CΛ * Cm * CA) + 8 * CΛ * Cm * CA ^ 2 +
      8 * Co * CΛ * CA + 8 * Co * CΛ * CA + 4 * (4200 * Co + 1) * CΛ * CA := by positivity
  have step3 : 5 * (4200 * lScale N ^ (1 / 100 : ℝ)) *
      (((24 * CΛ * CA + 32 * CΛ * Cm * CA) + 8 * CΛ * Cm * CA ^ 2 +
        8 * Co * CΛ * CA + 8 * Co * CΛ * CA + 4 * (4200 * Co + 1) * CΛ * CA) *
        lScale N ^ (aExp β κ + -(1 / 12))) ≤
      5 * 4200 * ((24 * CΛ * CA + 32 * CΛ * Cm * CA) + 8 * CΛ * Cm * CA ^ 2 +
        8 * Co * CΛ * CA + 8 * Co * CΛ * CA + 4 * (4200 * Co + 1) * CΛ * CA) *
        lScale N ^ (aExp β κ + -(1 / 20)) := by
    calc _ = (5 * 4200 * ((24 * CΛ * CA + 32 * CΛ * Cm * CA) + 8 * CΛ * Cm * CA ^ 2 +
          8 * Co * CΛ * CA + 8 * Co * CΛ * CA + 4 * (4200 * Co + 1) * CΛ * CA)) *
          (lScale N ^ (1 / 100 : ℝ) * lScale N ^ (aExp β κ + -(1 / 12))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  exact step1.trans (step2.trans step3)


/-- The `log`-free constant part of the numerical budget. -/
theorem sNum_block_const_le {σ' L : ℝ} (hσ : σ' ≤ -(1 / 20) + 1 / 4) (hL : 1 ≤ L) :
    L ^ (σ' - 1 / 4) ≤ L ^ (-(1 / 20 : ℝ)) :=
  Real.rpow_le_rpow_of_exponent_le hL (by linarith)

/-- **The numerical budget** (rev3 L1467-1476, L1505-1507): `ShortAvgNumericsStatement`. -/
theorem shortAvg_numerics : ShortAvgNumericsStatement := by
  unfold ShortAvgNumericsStatement
  intro β hβ κ hκ T hT
  obtain ⟨c, hc, hgood⟩ := shortAvg_good_scales hβ hκ
  refine ⟨min (c / 2) κ, 1 / 20, lt_min (by linarith) hκ.1, by norm_num, ?_⟩
  intro σ' hσ'0 hσ'cap CA CΛ Cm Ca Co Cv k hCA hCΛ hCm hCa hCo hCv
  have hσc : σ' ≤ c / 2 := hσ'cap.trans (min_le_left _ _)
  have hσκ : σ' ≤ κ := hσ'cap.trans (min_le_right _ _)
  have hev := hgood hσc (K := CA) (Q := 1) hCA zero_le_one
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨N₂, hN₂⟩ := shortAvg_block_union_negligible hβ.1 hκ.1.le 0 (k + 1) 1 zero_le_one
  obtain ⟨E1, E2, -, -, -, -, -, -, -, -⟩ :=
    shortAvg_numeric_exponents hβ hκ hσ'0.le hσκ
  let CY := (24 * CΛ * CA + 32 * CΛ * Cm * CA) + 8 * CΛ * Cm * CA ^ 2 +
    8 * Co * CΛ * CA + 8 * Co * CΛ * CA + 4 * (4200 * Co + 1) * CΛ * CA
  have hCY : 0 ≤ CY := by positivity
  refine ⟨5 * 4200 * CY * T + 2 + 2 * Ca ^ 2 * (Cv * CΛ) * (T + 1), by positivity,
    max (max N₁ N₂) 3, ?_⟩
  intro N hN
  have hNa : N₁ ≤ N := (le_max_left N₁ N₂).trans ((le_max_left _ 3).trans hN)
  have hN2 : N₂ ≤ N := (le_max_right N₁ N₂).trans ((le_max_left _ 3).trans hN)
  have hN3 : 3 ≤ N := (le_max_right _ 3).trans hN
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hgs := hN₁ N hNa
  simp only [] at hgs
  have hgs2 : mLong β κ N ^ 2 * (CA * lScale N ^ σ' * M1Long β N) ≤ cutoffScale β N ∧
      mLong β κ N * (CA * lScale N ^ σ' * M1Long β N) ≤ lScale N ^ (-5 : ℝ) :=
    ⟨hgs.1, hgs.2.1⟩
  dsimp only
  have hL : 1 ≤ lScale N := sNum_lScale_ge_one hN1
  have hL0 : 0 < lScale N := by linarith
  have hp1 : 1 ≤ pLong β κ N := by
    have hy : 0 ≤ yExp β := by unfold yExp; linarith [hβ.1]
    have hA : 0 ≤ aStar β := by unfold aStar; linarith
    have ha : 0 ≤ aExp β κ := by
      unfold aExp aZero
      have := le_max_left (aStar β) ((29 * yExp β - 21) / 10)
      linarith [hκ.1]
    exact Real.one_le_rpow hL ha
  have hLm : lScale N ^ (-(1 / 20 : ℝ)) = (N : ℝ) ^ (-(1 / 840 : ℝ)) := by
    unfold lScale
    rw [← Real.rpow_mul (Nat.cast_nonneg N)]
    norm_num
  have hM0 : 0 ≤ CA * lScale N ^ σ' * M1Long β N := by
    unfold M1Long; positivity
  have hm_le : mLong β κ N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)
  have hnear : lScale N ^ (-20 : ℝ) ≤ mLong β κ N :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  refine ⟨⟨hN1, hM0, hm_le, hnear, hgs2.2, hgs2.1⟩, ?_⟩
  intro Hc hHc
  have hPC := sNum_pointCost_le hβ hκ hN3 hσ'0.le hσκ hCΛ hCA hCm hCo
  have hLpow : lScale N ^ (aExp β κ + -(1 / 20 : ℝ)) =
      pLong β κ N * lScale N ^ (-(1 / 20 : ℝ)) := by
    unfold pLong
    rw [Real.rpow_add hL0]
  rw [hLpow] at hPC
  have hp0 : 0 ≤ pLong β κ N := by linarith [hp1]
  have hLmnn : 0 ≤ lScale N ^ (-(1 / 20 : ℝ)) := Real.rpow_nonneg hL0.le _
  have hX2 : 0 ≤ 2 * (pLong β κ N * lScale N ^ (-(1 / 20 : ℝ))) := by positivity
  have hcoef : 0 ≤ 2 * (Ca ^ 2 * (Cv * CΛ)) * (T + 1) := by positivity
  have h1 : ENNReal.ofReal (shortAvgPointCost β κ N (CΛ * lScale N ^ σ')
      (CA * lScale N ^ σ' * M1Long β N) Cm (Co * pLong β κ N) (Co * Real.log N)
      (CA * lScale N ^ σ' * pLong β κ N)) * ENNReal.ofReal T ≤
      ENNReal.ofReal (5 * 4200 * CY * (pLong β κ N * lScale N ^ (-(1 / 20 : ℝ))) * T) := by
    rw [← ENNReal.ofReal_mul' hT.le]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right hPC hT.le
  have hexp : Real.exp (-pLong β κ N) ≤ (N : ℝ) ^ (-(k + 1)) := by
    have := hN₂ N hN2 1 (by simp)
    simpa using this
  have h2 : ENNReal.ofReal ((N : ℝ) ^ k) * ENNReal.ofReal (2 * Real.exp (-pLong β κ N)) ≤
      ENNReal.ofReal (2 * (pLong β κ N * lScale N ^ (-(1 / 20 : ℝ)))) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg N) _)]
    apply ENNReal.ofReal_le_ofReal
    have hNk : (N : ℝ) ^ k * (N : ℝ) ^ (-(k + 1)) = (N : ℝ) ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hN0]; congr 1; ring
    have hNinv : (N : ℝ) ^ (-1 : ℝ) ≤ lScale N ^ (-(1 / 20 : ℝ)) := by
      rw [hLm]; exact Real.rpow_le_rpow_of_exponent_le hN1r (by norm_num)
    calc (N : ℝ) ^ k * (2 * Real.exp (-pLong β κ N))
        ≤ (N : ℝ) ^ k * (2 * (N : ℝ) ^ (-(k + 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by norm_num))
            (Real.rpow_nonneg (Nat.cast_nonneg N) _)
      _ = 2 * (N : ℝ) ^ (-1 : ℝ) := by rw [← hNk]; ring
      _ ≤ 2 * (pLong β κ N * lScale N ^ (-(1 / 20 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (hNinv.trans (le_mul_of_one_le_left hLmnn hp1)) (by norm_num)
  have hH : ∀ j ∈ shortAvgBlockIndices T (lScale N ^ (-(13 : ℝ))),
      (((fun j => Finset.range (Hc j)) j).card : ℝ) ≤ Ca * pLong β κ N := fun j hj => by
    simp only [Finset.card_range]
    exact hHc j hj
  have hB : ∀ j ∈ shortAvgBlockIndices T (lScale N ^ (-(13 : ℝ))),
      ∀ k' ∈ Finset.range (shellCountLong β κ N + 1),
      (fun j k => ENNReal.ofReal (Cv * (CΛ * lScale N ^ σ') / (N : ℝ) *
        (shellScaleLong β N k)⁻¹)) j k' ≤
      ENNReal.ofReal ((Cv * CΛ * lScale N ^ σ' / (N : ℝ)) * (shellScaleLong β N k')⁻¹) :=
    fun _ _ _ _ => le_of_eq (by congr 1; ring)
  have hblock := shortAvg_retained_ennreal_budget (ι := ℕ) (β := β) (κ := κ) (T := T)
    (C := Cv * CΛ) (D := Ca) (σ := σ') hβ.2 hκ.2 hT.le (mul_nonneg hCv hCΛ) hCa hN1
    (shellCountLong β κ N) (fun j => Finset.range (Hc j))
    (fun j k => ENNReal.ofReal (Cv * (CΛ * lScale N ^ σ') / (N : ℝ) *
      (shellScaleLong β N k)⁻¹)) hH hB
  simp only [Finset.card_range] at hblock
  have hbc := sNum_block_const_le (σ' := σ') (L := lScale N) (by linarith [hκ.2]) hL
  have hblock_bd : (∑ j ∈ shortAvgBlockIndices T (lScale N ^ (-(13 : ℝ))),
      (Hc j : ℝ≥0∞) ^ 2 * ∑ k ∈ Finset.range (shellCountLong β κ N + 1),
        ENNReal.ofReal (Cv * (CΛ * lScale N ^ σ') / (N : ℝ) * (shellScaleLong β N k)⁻¹)) ≤
      ENNReal.ofReal (2 * (Ca ^ 2 * (Cv * CΛ)) * (T + 1) *
        (pLong β κ N * lScale N ^ (-(1 / 20 : ℝ)))) := by
    refine hblock.trans (ENNReal.ofReal_le_ofReal ?_)
    calc 2 * (Ca ^ 2 * (Cv * CΛ)) * (T + 1) * lScale N ^ (σ' - 1 / 4) * pLong β κ N
        = 2 * (Ca ^ 2 * (Cv * CΛ)) * (T + 1) * (lScale N ^ (σ' - 1 / 4) * pLong β κ N) := by
          ring
      _ ≤ 2 * (Ca ^ 2 * (Cv * CΛ)) * (T + 1) *
          (lScale N ^ (-(1 / 20 : ℝ)) * pLong β κ N) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbc hp0) hcoef
      _ = 2 * (Ca ^ 2 * (Cv * CΛ)) * (T + 1) *
          (pLong β κ N * lScale N ^ (-(1 / 20 : ℝ))) := by ring
  have hX1 : 0 ≤ 5 * 4200 * CY * (pLong β κ N * lScale N ^ (-(1 / 20 : ℝ))) * T := by
    positivity
  have hX3 : 0 ≤ 2 * (Ca ^ 2 * (Cv * CΛ)) * (T + 1) *
      (pLong β κ N * lScale N ^ (-(1 / 20 : ℝ))) := by positivity
  calc _ ≤ ENNReal.ofReal (5 * 4200 * CY * (pLong β κ N * lScale N ^ (-(1 / 20 : ℝ))) * T) +
          ENNReal.ofReal (2 * (pLong β κ N * lScale N ^ (-(1 / 20 : ℝ)))) +
          ENNReal.ofReal (2 * (Ca ^ 2 * (Cv * CΛ)) * (T + 1) *
            (pLong β κ N * lScale N ^ (-(1 / 20 : ℝ)))) :=
        add_le_add (add_le_add h1 h2) hblock_bd
    _ = ENNReal.ofReal (5 * 4200 * CY * (pLong β κ N * lScale N ^ (-(1 / 20 : ℝ))) * T +
          2 * (pLong β κ N * lScale N ^ (-(1 / 20 : ℝ))) +
          2 * (Ca ^ 2 * (Cv * CΛ)) * (T + 1) *
            (pLong β κ N * lScale N ^ (-(1 / 20 : ℝ)))) := by
        rw [ENNReal.ofReal_add (add_nonneg hX1 hX2) hX3, ENNReal.ofReal_add hX1 hX2]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (le_of_eq (by simp only [CY]; ring))

end CoulombCutoff
