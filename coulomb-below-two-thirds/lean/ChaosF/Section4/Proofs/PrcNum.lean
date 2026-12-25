module

public import ChaosF.Section4.StepDefs

/-! # Part F, Section 4: scale inequalities for the prices (`S:prices`)

Numerical facts about the powers `N^{jη}` used as scales: monotonicity in the exponent, the
ordering `scH ≤ h` on the three pairs of scales, and `d^♭ ≤ d`.  All exponents are integers
times `η = 10^{-6}`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF

lemma prc_eta_pos : 0 < eta := by unfold eta; norm_num

lemma prc_powScale_pos (j : ℤ) {N : ℕ} (hN : 1 ≤ N) : 0 < powScale j N := by
  unfold powScale
  exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _

lemma prc_powScale_le_one {N : ℕ} (hN : 1 ≤ N) {j : ℤ} (hj : j ≤ 0) : powScale j N ≤ 1 := by
  unfold powScale
  apply Real.rpow_le_one_of_one_le_of_nonpos
  · exact_mod_cast hN
  · have h1 : (j : ℝ) ≤ 0 := by exact_mod_cast hj
    nlinarith [prc_eta_pos]

/-- Monotonicity of the scales in the exponent. -/
lemma prc_powScale_mono {N : ℕ} (hN : 1 ≤ N) {j j' : ℤ} (hjj : j ≤ j') :
    powScale j N ≤ powScale j' N := by
  unfold powScale
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast hN
  · have h1 : (j : ℝ) ≤ (j' : ℝ) := by exact_mod_cast hjj
    nlinarith [prc_eta_pos]

/-- `d^♭ ≤ d`. -/
lemma prc_dFlat_le_scd {N : ℕ} (hN : 1 ≤ N) : Step.dFlat N ≤ scd N := by
  unfold Step.dFlat
  have h1 := prc_powScale_le_one (j := -8000) hN (by norm_num)
  have h2 : 0 < scd N := prc_powScale_pos _ hN
  nlinarith

/-- The inner scale is at most each of the three step scales `h`. -/
lemma prc_scH_le_sch1 {N : ℕ} (hN : 1 ≤ N) : scH N ≤ sch1 N :=
  prc_powScale_mono hN (by norm_num)

lemma prc_scH_le_scHm {N : ℕ} (hN : 1 ≤ N) : scH N ≤ powScale (-233783) N :=
  prc_powScale_mono hN (by norm_num)

/-- On all three pairs of scales, `scH ≤ h`. -/
lemma prc_scH_le_h {N : ℕ} (hN : 1 ≤ N) (h : ℝ) (hh : h = scH N ∨ h = sch1 N ∨ h = powScale (-233783) N) :
    scH N ≤ h := by
  rcases hh with rfl | rfl | rfl
  · exact le_rfl
  · exact prc_scH_le_sch1 hN
  · exact prc_scH_le_scHm hN

/-- Product of two scales. -/
lemma prc_powScale_mul {N : ℕ} (hN : 1 ≤ N) (j j' : ℤ) :
    powScale j N * powScale j' N = powScale (j + j') N := by
  unfold powScale
  have hpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [← Real.rpow_add hpos]
  congr 1
  push_cast
  ring

/-- `d₊ = (N h)^{-1/2}` at the scale `h = N^{jη}`. -/
lemma prc_dPlus_powScale {N : ℕ} (hN : 1 ≤ N) (j : ℤ) :
    dPlus (powScale j N) N = (N : ℝ) ^ (-(1 + (j : ℝ) * eta) / 2) := by
  unfold dPlus powScale
  have hpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h1 : (N : ℝ) * (N : ℝ) ^ ((j : ℝ) * eta) = (N : ℝ) ^ (1 + (j : ℝ) * eta) := by
    rw [Real.rpow_add hpos, Real.rpow_one]
  rw [h1, ← Real.rpow_mul hpos.le]
  congr 1
  ring

/-- `d ≤ d₊` at the inner scale, with `h = scH`. -/
lemma prc_scd_le_dPlus_scH {N : ℕ} (hN : 1 ≤ N) : scd N ≤ dPlus (scH N) N := by
  unfold scd scH
  rw [prc_dPlus_powScale hN]
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast hN
  · norm_num [eta]

end ChaosF.Proofs
