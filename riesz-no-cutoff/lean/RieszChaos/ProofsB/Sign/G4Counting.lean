module

public import RieszChaos.ProofsB.S4.S4GoodDefs
public import Mathlib.Tactic.Positivity

/-!
# G4: scale comparisons and the block counting inequality

This module proves the standalone exponent arithmetic of `PLAN-SIGN` G4
(TeX 1808–1815) for both rows of `eq:scales`.

With `D = N^{a₁ + 2κ}` (using the production definitions `predictionA1` and
`predictionKappa`), `a₁ = (2-d)Y_* - 1 - x`, we prove:

* `signD_mul_h_sq_le_one`: `D h² ≤ 1` eventually, for both rows;
* `signD_mul_h_sq_div_le`: `D h² / N ≤ (b'/h)²` eventually, for both rows;
* `signG4_counting`: for `v ≥ 2` blocks and `l` further labels,
  `N^l (D h²/N)^{v+l-1} ≤ (b'/h)^v` eventually (with constant 1; in
  particular `≲_* (b'/h)^v`), for both rows.

All comparisons are exact rational arithmetic from `eq:scales`
(TeX 956–962) and `eq:close` (TeX 1368–1371); no asymptotic loss is used.
-/

@[expose] public section

open Filter Asymptotics
open scoped Topology BigOperators

namespace RieszChaos

/-- `D = N^{a₁ + 2κ}` of TeX 1445, written as a `lengthScale`. -/
noncomputable def signDK (row : ScalesRow) (κ : ℝ) (N : ℕ) : ℝ :=
  lengthScale (-(predictionA1 row + 2 * κ)) N

/-- The paper's `D = N^{a₁ + 2κ}` with `κ = 10⁻⁵`. -/
noncomputable def signD (row : ScalesRow) (N : ℕ) : ℝ :=
  signDK row predictionKappa N

lemma predictionA1_lt_two_h {row : ScalesRow} (hrow : IsSignScaleRow row) :
    predictionA1 row < 2 * (row.h : ℝ) := by
  unfold predictionA1
  rcases hrow with rfl | rfl <;>
    norm_num [scalesRowSubcritical, scalesRowCoulomb]

lemma predictionA1_add_two_bPrime_lt {row : ScalesRow} (hrow : IsSignScaleRow row) :
    predictionA1 row + 2 * (row.bPrime : ℝ) < 1 + 4 * (row.h : ℝ) := by
  unfold predictionA1
  rcases hrow with rfl | rfl <;>
    norm_num [scalesRowSubcritical, scalesRowCoulomb]


lemma signDK_eq_rpow {row : ScalesRow} {κ : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    signDK row κ N = (N : ℝ) ^ (predictionA1 row + 2 * κ) := by
  unfold signDK lengthScale
  congr 1
  ring

lemma signD_eq_rpow {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N) :
    signD row N = (N : ℝ) ^ (predictionA1 row + 2 * predictionKappa) :=
  signDK_eq_rpow hN

/-! ## Rewriting products and quotients of the scales -/

lemma signDK_mul_h_sq_eq {row : ScalesRow} {κ : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    signDK row κ N * signH row N ^ 2 =
      lengthScale (2 * (row.h : ℝ) - predictionA1 row - 2 * κ) N := by
  have hsq : signH row N ^ 2 = lengthScale (2 * (row.h : ℝ)) N := by
    rw [pow_two]
    unfold signH
    rw [lengthScale_mul (p := (row.h : ℝ)) (q := (row.h : ℝ)) (N := N) hN]
    congr 1
    ring
  rw [hsq]
  unfold signDK
  rw [lengthScale_mul (p := -(predictionA1 row + 2 * κ)) (q := 2 * (row.h : ℝ)) (N := N) hN]
  congr 1
  ring

lemma signDK_mul_h_sq_div_eq {row : ScalesRow} {κ : ℝ} {N : ℕ} (hN : 1 ≤ N) :
    signDK row κ N * signH row N ^ 2 / (N : ℝ) =
      lengthScale (1 + 2 * (row.h : ℝ) - predictionA1 row - 2 * κ) N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hinv : (N : ℝ)⁻¹ = lengthScale 1 N := by
    rw [lengthScale, Real.rpow_neg_one]
  rw [div_eq_mul_inv, hinv, signDK_mul_h_sq_eq hN,
    lengthScale_mul (p := _) (q := 1) (N := N) hN]
  congr 1
  ring

lemma signBPrime_div_h_eq {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N) :
    signBPrime row N / signH row N =
      lengthScale ((row.bPrime : ℝ) - (row.h : ℝ)) N := by
  rw [signBPrime, signH]
  exact lengthScale_div _ _ hN

lemma signBPrime_div_h_sq_eq {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N) :
    (signBPrime row N / signH row N) ^ 2 =
      lengthScale (2 * ((row.bPrime : ℝ) - (row.h : ℝ))) N := by
  rw [pow_two, signBPrime_div_h_eq hN,
    lengthScale_mul (p := (row.bPrime : ℝ) - (row.h : ℝ))
      (q := (row.bPrime : ℝ) - (row.h : ℝ)) (N := N) hN]
  congr 1
  ring

lemma signBPrime_div_h_nonneg {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ signBPrime row N / signH row N := by
  have hh := lengthScale_pos (row.h : ℝ) hN
  have hb := lengthScale_nonneg (row.bPrime : ℝ) hN
  rw [signBPrime, signH]
  exact div_nonneg hb hh.le

lemma signBPrime_div_h_le_one {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) :
    signBPrime row N / signH row N ≤ 1 := by
  have hb : (row.h : ℝ) < (row.bPrime : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [signBPrime_div_h_eq hN, lengthScale]
  have hle : 0 ≤ (row.bPrime : ℝ) - (row.h : ℝ) := sub_nonneg.mpr hb.le
  exact Real.rpow_le_one_of_one_le_of_nonpos hNge1 (by linarith)

/-! ## The two comparisons of G4 -/

/-- `D h² ≤ 1` eventually, for both rows and `0 < κ ≤ 10⁻⁵`. -/
theorem signD_mul_h_sq_le_one {row : ScalesRow} (hrow : IsSignScaleRow row)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ predictionKappa) :
    ∀ᶠ N : ℕ in atTop, signDK row κ N * signH row N ^ 2 ≤ 1 := by
  have hp : 0 < 2 * (row.h : ℝ) - predictionA1 row - 2 * κ := by
    have hgap : predictionA1 row + 103 / 1000 ≤ 2 * (row.h : ℝ) := by
      unfold predictionA1
      rcases hrow with rfl | rfl <;>
        norm_num [scalesRowSubcritical, scalesRowCoulomb]
    have hκle : κ ≤ 1 / 100000 := hκ
    linarith
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [signDK_mul_h_sq_eq hN, lengthScale]
  exact Real.rpow_le_one_of_one_le_of_nonpos hNge1 (by linarith)

/-- `D h² / N ≤ (b'/h)²` eventually, for both rows and `0 < κ ≤ 10⁻⁵`. -/
theorem signD_mul_h_sq_div_le {row : ScalesRow} (hrow : IsSignScaleRow row)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ predictionKappa) :
    ∀ᶠ N : ℕ in atTop,
      signDK row κ N * signH row N ^ 2 / (N : ℝ) ≤
        (signBPrime row N / signH row N) ^ 2 := by
  have hlt : (row.bPrime : ℝ) - (row.h : ℝ) <
      (1 + 2 * (row.h : ℝ) - predictionA1 row - 2 * κ) / 2 := by
    have hgap : predictionA1 row + 2 * (row.bPrime : ℝ) + 8 / 100 ≤
        1 + 4 * (row.h : ℝ) := by
      unfold predictionA1
      rcases hrow with rfl | rfl <;>
        norm_num [scalesRowSubcritical, scalesRowCoulomb]
    have hκle : κ ≤ 1 / 100000 := hκ
    linarith
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [signDK_mul_h_sq_div_eq hN, signBPrime_div_h_sq_eq hN, lengthScale, lengthScale]
  apply Real.rpow_le_rpow_of_exponent_le hNge1
  linarith

/-- The pure exponent counting inequality of G4 (TeX 1808–1815): for `v ≥ 2`
disjoint blocks and `l` further labels,
`N^l (D h²/N)^{v+l-1} ≤ (b'/h)^v` eventually, with constant 1. -/
theorem signG4_counting {row : ScalesRow} (hrow : IsSignScaleRow row)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ predictionKappa)
    {v l : ℕ} (hv : 2 ≤ v) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ l *
          (signDK row κ N * signH row N ^ 2 / (N : ℝ)) ^ (v + l - 1)
        ≤ (signBPrime row N / signH row N) ^ v := by
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    signD_mul_h_sq_le_one hrow hκ0 hκ,
    signD_mul_h_sq_div_le hrow hκ0 hκ] with N hN hDh2 hRatio
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  set X : ℝ := signDK row κ N * signH row N ^ 2 with hX
  set Y : ℝ := signBPrime row N / signH row N with hY
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact mul_nonneg (lengthScale_nonneg _ hN) (sq_nonneg _)
  have hY0 : 0 ≤ Y := signBPrime_div_h_nonneg hN
  have hY1 : Y ≤ 1 := signBPrime_div_h_le_one hrow hN
  have hsplit : v + l - 1 = (v - 1) + l := by omega
  have hpow : (X / (N : ℝ)) ^ (v + l - 1) =
      (X / (N : ℝ)) ^ (v - 1) * (X / (N : ℝ)) ^ l := by
    rw [hsplit, pow_add]
  have hkey : (N : ℝ) ^ l * (X / (N : ℝ)) ^ (v + l - 1) =
      X ^ l * (X / (N : ℝ)) ^ (v - 1) := by
    rw [hpow]
    calc (N : ℝ) ^ l * ((X / (N : ℝ)) ^ (v - 1) * (X / (N : ℝ)) ^ l)
        = ((N : ℝ) ^ l * (X / (N : ℝ)) ^ l) * (X / (N : ℝ)) ^ (v - 1) := by ring
      _ = ((N : ℝ) * (X / (N : ℝ))) ^ l * (X / (N : ℝ)) ^ (v - 1) := by
          rw [← mul_pow]
      _ = X ^ l * (X / (N : ℝ)) ^ (v - 1) := by
          have : (N : ℝ) * (X / (N : ℝ)) = X := by field_simp [hNne]
          rw [this]
  rw [hkey]
  have hXl : X ^ l ≤ 1 := pow_le_one₀ hX0 hDh2
  have hXratio0 : 0 ≤ X / (N : ℝ) := div_nonneg hX0 hNpos.le
  have step1 : X ^ l * (X / (N : ℝ)) ^ (v - 1) ≤ (X / (N : ℝ)) ^ (v - 1) := by
    calc X ^ l * (X / (N : ℝ)) ^ (v - 1)
        ≤ 1 * (X / (N : ℝ)) ^ (v - 1) :=
          mul_le_mul_of_nonneg_right hXl (pow_nonneg hXratio0 _)
      _ = (X / (N : ℝ)) ^ (v - 1) := one_mul _
  have step2 : (X / (N : ℝ)) ^ (v - 1) ≤ (Y ^ 2) ^ (v - 1) :=
    pow_le_pow_left₀ hXratio0 hRatio _
  have step3 : (Y ^ 2) ^ (v - 1) = Y ^ (2 * (v - 1)) := by
    rw [pow_mul]
  have step4 : Y ^ (2 * (v - 1)) ≤ Y ^ v := by
    have hexp : v ≤ 2 * (v - 1) := by omega
    exact pow_le_pow_of_le_one hY0 hY1 hexp
  calc X ^ l * (X / (N : ℝ)) ^ (v - 1)
      ≤ (X / (N : ℝ)) ^ (v - 1) := step1
    _ ≤ (Y ^ 2) ^ (v - 1) := step2
    _ = Y ^ (2 * (v - 1)) := step3
    _ ≤ Y ^ v := step4

/-- The paper's `D = N^{a₁+2κ}` with `κ = 10⁻⁵` satisfies the counting
inequality. -/
theorem signD_counting {row : ScalesRow} (hrow : IsSignScaleRow row)
    {v l : ℕ} (hv : 2 ≤ v) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ) ^ l *
          (signD row N * signH row N ^ 2 / (N : ℝ)) ^ (v + l - 1)
        ≤ (signBPrime row N / signH row N) ^ v := by
  exact signG4_counting hrow predictionKappa_pos le_rfl hv

/-- `LessSim` form of the G4 counting inequality. -/
theorem signG4_counting_lessSim {row : ScalesRow} (hrow : IsSignScaleRow row)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ predictionKappa)
    {v l : ℕ} (hv : 2 ≤ v) :
    LessSim
      (fun N => (N : ℝ) ^ l *
        (signDK row κ N * signH row N ^ 2 / (N : ℝ)) ^ (v + l - 1))
      (fun N => (signBPrime row N / signH row N) ^ v) := by
  refine ⟨1, zero_le_one, ?_⟩
  filter_upwards [signG4_counting hrow hκ0 hκ hv,
    eventually_ge_atTop (1 : ℕ)] with N hN hN1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hbase0 : 0 ≤ signDK row κ N * signH row N ^ 2 / (N : ℝ) :=
    div_nonneg (mul_nonneg (lengthScale_nonneg _ hN1) (sq_nonneg _)) hNpos.le
  have hL0 : 0 ≤ (N : ℝ) ^ l *
      (signDK row κ N * signH row N ^ 2 / (N : ℝ)) ^ (v + l - 1) :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg N) l) (pow_nonneg hbase0 _)
  have hR0 : 0 ≤ (signBPrime row N / signH row N) ^ v :=
    pow_nonneg (signBPrime_div_h_nonneg hN1) v
  rw [Real.norm_eq_abs, abs_of_nonneg hL0, Real.norm_eq_abs, abs_of_nonneg hR0]
  simpa using hN


/-- `D h² ≪ 1` in the little-power sense of TeX 949. -/
theorem signG4_Dh2_littlePower {row : ScalesRow} (hrow : IsSignScaleRow row)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ predictionKappa) :
    IsLittlePower (fun N => signDK row κ N * signH row N ^ 2) (fun _ => 1) := by
  have hp : 0 < 2 * (row.h : ℝ) - predictionA1 row - 2 * κ := by
    have hgap : predictionA1 row + 103 / 1000 ≤ 2 * (row.h : ℝ) := by
      unfold predictionA1
      rcases hrow with rfl | rfl <;>
        norm_num [scalesRowSubcritical, scalesRowCoulomb]
    have hκle : κ ≤ 1 / 100000 := hκ
    linarith
  refine ⟨2 * (row.h : ℝ) - predictionA1 row - 2 * κ, hp, ?_⟩
  have hEq : (fun N => signDK row κ N * signH row N ^ 2 / (1 : ℝ)) =ᶠ[atTop]
      lengthScale (2 * (row.h : ℝ) - predictionA1 row - 2 * κ) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    rw [div_one, signDK_mul_h_sq_eq hN]
  exact hEq.trans_isBigO (isBigO_refl _ _)

/-- `D h² / N ≪ (b'/h)²` in the little-power sense of TeX 949. -/
theorem signG4_Dh2_div_littlePower {row : ScalesRow} (hrow : IsSignScaleRow row)
    {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ predictionKappa) :
    IsLittlePower
      (fun N => signDK row κ N * signH row N ^ 2 / (N : ℝ))
      (fun N => (signBPrime row N / signH row N) ^ 2) := by
  have hlt : (row.bPrime : ℝ) - (row.h : ℝ) <
      (1 + 2 * (row.h : ℝ) - predictionA1 row - 2 * κ) / 2 := by
    have hgap : predictionA1 row + 2 * (row.bPrime : ℝ) + 8 / 100 ≤
        1 + 4 * (row.h : ℝ) := by
      unfold predictionA1
      rcases hrow with rfl | rfl <;>
        norm_num [scalesRowSubcritical, scalesRowCoulomb]
    have hκle : κ ≤ 1 / 100000 := hκ
    linarith
  have hpow := isLittlePower_lengthScale
    (p := 1 + 2 * (row.h : ℝ) - predictionA1 row - 2 * κ)
    (q := 2 * ((row.bPrime : ℝ) - (row.h : ℝ))) (by linarith)
  rcases hpow with ⟨c, hc, hO⟩
  refine ⟨c, hc, ?_⟩
  have hEq : (fun N =>
        (signDK row κ N * signH row N ^ 2 / (N : ℝ)) /
          (signBPrime row N / signH row N) ^ 2) =ᶠ[atTop]
      fun N => lengthScale (1 + 2 * (row.h : ℝ) - predictionA1 row - 2 * κ) N /
        lengthScale (2 * ((row.bPrime : ℝ) - (row.h : ℝ))) N := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    rw [signDK_mul_h_sq_div_eq hN, signBPrime_div_h_sq_eq hN]
  exact hEq.trans_isBigO hO

/-- After one integration by parts per block, the counting inequality
`(b'/h)^v` combined with the factor `(b')^{-v}` gives `h^{-v}`. -/
theorem signG4_after_ibp {row : ScalesRow} (hrow : IsSignScaleRow row)
    {v l : ℕ} (hv : 2 ≤ v) :
    ∀ᶠ N : ℕ in atTop,
      (signBPrime row N)⁻¹ ^ v *
          ((N : ℝ) ^ l *
            (signD row N * signH row N ^ 2 / (N : ℝ)) ^ (v + l - 1))
        ≤ (signH row N)⁻¹ ^ v := by
  filter_upwards [signD_counting hrow hv, eventually_ge_atTop (1 : ℕ)] with N hN hN1
  have hb' : 0 < signBPrime row N := lengthScale_pos _ hN1
  have hh : 0 < signH row N := lengthScale_pos _ hN1
  have hfac : 0 ≤ (signBPrime row N)⁻¹ ^ v :=
    pow_nonneg (inv_nonneg.mpr hb'.le) v
  calc (signBPrime row N)⁻¹ ^ v *
        ((N : ℝ) ^ l *
          (signD row N * signH row N ^ 2 / (N : ℝ)) ^ (v + l - 1))
      ≤ (signBPrime row N)⁻¹ ^ v *
          (signBPrime row N / signH row N) ^ v :=
        mul_le_mul_of_nonneg_left hN hfac
    _ = ((signBPrime row N)⁻¹ * (signBPrime row N / signH row N)) ^ v := by
        rw [← mul_pow]
    _ = (signH row N)⁻¹ ^ v := by
        congr 1
        field_simp [hb'.ne', hh.ne']

end RieszChaos
