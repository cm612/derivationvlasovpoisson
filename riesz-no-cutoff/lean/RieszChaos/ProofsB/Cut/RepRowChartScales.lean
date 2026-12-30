module

public import RieszChaos.ProofsB.S5.ForceDeriv.S5ForceDerivExplicit
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter
open scoped Topology

private lemma cut_repeat_tendsto_nat_rpow_zero_of_neg {e : ℝ} (he : e < 0) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ e) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (neg_pos.mpr he)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [Function.comp_def] using h

private lemma cut_repeat_signB_div_signBPrime_eq_rpow (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) :
    signB row N / signBPrime row N =
      (N : ℝ) ^ ((row.bPrime : ℝ) - (row.b : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  unfold signB signBPrime lengthScale
  rw [← Real.rpow_sub hNpos]
  congr 1
  ring

private lemma cut_repeat_signBPrime_div_signB_eq_rpow (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) :
    signBPrime row N / signB row N =
      (N : ℝ) ^ ((row.b : ℝ) - (row.bPrime : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  unfold signB signBPrime lengthScale
  rw [← Real.rpow_sub hNpos]
  congr 1
  ring

private lemma cut_repeat_predictionA0_add_b_sub_bPrime_gt_kappa
    (row : ScalesRow) (hrow : IsSignScaleRow row) :
    predictionKappa < predictionA0 row + (row.b : ℝ) - (row.bPrime : ℝ) := by
  unfold predictionA0 predictionKappa
  rcases hrow with rfl | rfl <;>
    norm_num [scalesRowSubcritical, scalesRowCoulomb]

/-- `predictionTarget N 0 * (b/b') → 0` using `b' - b - a_0 + κ < 0`. -/
private lemma cut_repeat_predictionTarget_zero_mul_ratio_tendsto_zero
    (row : ScalesRow) (hrow : IsSignScaleRow row) :
    Tendsto (fun N : ℕ =>
      predictionTarget row N 0 * (signB row N / signBPrime row N))
      atTop (𝓝 0) := by
  have hexp : (row.bPrime : ℝ) - (row.b : ℝ) +
      (-predictionA0 row + predictionKappa) < 0 := by
    have h := cut_repeat_predictionA0_add_b_sub_bPrime_gt_kappa row hrow
    linarith
  have hlim := cut_repeat_tendsto_nat_rpow_zero_of_neg hexp
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show 0 < N by omega)
  rw [cut_repeat_signB_div_signBPrime_eq_rpow row hN]
  simp only [predictionTarget, ↓reduceIte]
  rw [← Real.rpow_add hNpos]
  congr 1
  ring

/-- `predictionTarget N 1 * (b'/b) → 0` using `a_1 + κ < b' - b`. -/
private lemma cut_repeat_predictionTarget_one_mul_invRatio_tendsto_zero
    (row : ScalesRow) (hrow : IsSignScaleRow row) :
    Tendsto (fun N : ℕ =>
      predictionTarget row N 1 * (signBPrime row N / signB row N))
      atTop (𝓝 0) := by
  have hexp : ((row.b : ℝ) - (row.bPrime : ℝ)) +
      (predictionA1 row + predictionKappa) < 0 := by
    have hm := predictionA1_add_two_kappa_lt_bPrime_sub_b row hrow
    have hk := predictionKappa_pos
    linarith
  have hlim := cut_repeat_tendsto_nat_rpow_zero_of_neg hexp
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show 0 < N by omega)
  rw [cut_repeat_signBPrime_div_signB_eq_rpow row hN]
  simp only [predictionTarget]
  have hite : (if (1 : Fin 2) = 0 then
        (N : ℝ) ^ (-predictionA0 row + predictionKappa)
      else (N : ℝ) ^ (predictionA1 row + predictionKappa)) =
      (N : ℝ) ^ (predictionA1 row + predictionKappa) := by
    rw [ite_eq_right]
    decide
  rw [hite, ← Real.rpow_add hNpos]
  congr 1
  ring

/-- Both normalized error rates that govern the chart comparisons vanish. -/
theorem cut_repeat_chart_rates_zero (row : ScalesRow) (hrow : IsSignScaleRow row) :
    (Tendsto (fun N : ℕ => (signB row N / signBPrime row N) * predictionTarget row N 0)
      atTop (𝓝 0)) ∧
    (Tendsto (fun N : ℕ => (signBPrime row N / signB row N) * predictionTarget row N 1)
      atTop (𝓝 0)) := by
  constructor
  · simpa only [mul_comm] using cut_repeat_predictionTarget_zero_mul_ratio_tendsto_zero row hrow
  · simpa only [mul_comm] using cut_repeat_predictionTarget_one_mul_invRatio_tendsto_zero row hrow

/-- A shared reference remains admissible at both update radii, including
the fine background error at the coarse radius. -/
theorem cut_repeat_chart_update_radii (row : ScalesRow) (hrow : IsSignScaleRow row)
    {c : ℝ} (hc : 0 ≤ c) (hcsmall : c * (predictionP row + 1) ≤ 1 / 16) :
    ∀ᶠ N : ℕ in atTop,
      let b := signBPrime row N
      let B := signB row N
      let e := 4 * (B / b) * predictionTarget row N 0 + 4 * c
      b * e * (predictionP row + 1) ≤ b / 2 ∧
      b * (e + 4 * predictionTarget row N 1) * (predictionP row + 1) ≤ B / 2 := by
  let p := predictionP row + 1
  obtain ⟨hlim₀, hlim₁⟩ := cut_repeat_chart_rates_zero row hrow
  have hd : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hp : 0 ≤ p := by
    dsimp [p]
    linarith [predictionP_pos_s1 hd]
  have hlimit₀ : Tendsto
      (fun N : ℕ => (4 * p) * ((signB row N / signBPrime row N) * predictionTarget row N 0))
      atTop (𝓝 0) := by simpa only [mul_zero] using hlim₀.const_mul (4 * p)
  have hlimit₁ : Tendsto
      (fun N : ℕ => (4 * p) * ((signBPrime row N / signB row N) * predictionTarget row N 1))
      atTop (𝓝 0) := by simpa only [mul_zero] using hlim₁.const_mul (4 * p)
  have hrate₀ := hlimit₀.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  have hrate₁ := hlimit₁.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  filter_upwards [hrate₀, hrate₁, eventually_ge_atTop (1 : ℕ)] with N h₀ h₁ hN
  intro b B e
  have hb : 0 < b := signBPrime_pos' row hN
  have hB : 0 < B := signB_pos' row hN
  have hratio : b / B ≤ 1 :=
    (div_le_one hB).2 (signBPrime_le_signB_le_signH row hrow hN).1
  have hq := (predictionTarget_pos row hrow hN 0).le
  have hre₀ : (4 * p) * ((B / b) * predictionTarget row N 0) ≤ 1 / 8 := h₀
  have hre₁ : (4 * p) * ((b / B) * predictionTarget row N 1) ≤ 1 / 8 := h₁
  change c * p ≤ 1 / 16 at hcsmall
  have hce : 0 ≤ 4 * c * p := by positivity
  have hq0 : 0 ≤ (4 * p) * ((B / b) * predictionTarget row N 0) := by positivity
  have hcoarse₀ := mul_le_of_le_one_left hq0 hratio
  have hcoarseC := mul_le_of_le_one_left hce hratio
  have hfine : e * p ≤ 1 / 2 := by
    have he : e * p = (4 * p) * ((B / b) * predictionTarget row N 0) + 4 * (c * p) := by
      dsimp only [e]
      ring
    rw [he]
    linarith only [hre₀, hcsmall]
  have hcoarse : (b / B) * (e + 4 * predictionTarget row N 1) * p ≤ 1 / 2 := by
    have he : (b / B) * (e + 4 * predictionTarget row N 1) * p =
        (b / B) * ((4 * p) * ((B / b) * predictionTarget row N 0)) +
        (4 * p) * ((b / B) * predictionTarget row N 1) + (b / B) * (4 * c * p) := by
      dsimp only [e]
      ring
    rw [he]
    linarith only [hcoarse₀, hcoarseC, hre₀, hre₁, hcsmall]
  constructor
  · simpa only [mul_assoc, mul_one_div] using mul_le_mul_of_nonneg_left hfine hb.le
  · have hm := mul_le_mul_of_nonneg_left hcoarse hB.le
    have he : B * (b / B * (e + 4 * predictionTarget row N 1) * p) =
        b * (e + 4 * predictionTarget row N 1) * p := by
      field_simp
    rwa [he, mul_one_div] at hm

end RieszChaos.ProofsB
