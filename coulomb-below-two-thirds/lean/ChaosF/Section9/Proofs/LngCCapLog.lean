module

public import ChaosF.Section3.Proofs.RfQC
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Logarithmic thresholds for the refined capacity bound -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc eW)

theorem lngC_cap_log (z₀ Cg B : ℝ) (mg : ℕ) (hz : 0 < z₀) (hg : 0 < Cg) (hb : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ L : ℝ, C * logScale N ^ m ≤ L →
      8 ≤ L ∧ B * logScale N ^ 2 ≤ L ∧
      ∃ δ : ℝ, 0 < δ ∧ 3 * δ ≤ z₀ ∧ Cg * logScale N ^ mg ≤ sc δ N ∧ 4 * sc δ N ≤ L := by
  let C := 4 * (Cg + 2) + B
  let m := max mg 2
  obtain ⟨N₀, hN₀⟩ := rf_polylog (Cg + 2) (z₀ / 3) mg (by positivity)
  refine ⟨C, by unfold C; positivity, m, N₀, ?_⟩
  intro N hbig hN L hL
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hn₀ := zero_lt_one.trans hn
  have hlog := rf_one_le_log hN
  have hpow : 1 ≤ logScale N ^ mg := one_le_pow₀ hlog
  let G := (Cg + 2) * logScale N ^ mg
  have hG : 1 < G := by
    calc
      1 < Cg + 2 := by linarith
      _ ≤ G := le_mul_of_one_le_right (by positivity) hpow
  have hGupper : G ≤ (N : ℝ) ^ (z₀ / 3) := hN₀ N hbig
  let δ := Real.logb N G
  have hδ : 0 < δ := Real.logb_pos hn hG
  have hδz : δ ≤ z₀ / 3 := (Real.logb_le_iff_le_rpow hn (zero_lt_one.trans hG)).mpr hGupper
  have hsc : sc δ N = G := Real.rpow_logb hn₀ hn.ne' (zero_lt_one.trans hG)
  have hGle : 4 * G ≤ L := by
    calc
      _ = (4 * (Cg + 2)) * logScale N ^ mg := by unfold G; ring
      _ ≤ C * logScale N ^ m :=
        mul_le_mul (by unfold C; linarith) (pow_le_pow_right₀ hlog (le_max_left _ _))
          (by positivity) (by unfold C; positivity)
      _ ≤ L := hL
  refine ⟨?_, ?_, δ, hδ, by linarith, ?_, by simpa only [hsc] using hGle⟩
  · have htwo : 2 ≤ G := (show 2 ≤ Cg + 2 by linarith).trans
      (le_mul_of_one_le_right (by positivity) hpow)
    linarith
  · exact (mul_le_mul (show B ≤ C by unfold C; linarith)
      (pow_le_pow_right₀ hlog (le_max_right _ _)) (sq_nonneg _) (by unfold C; positivity)).trans hL
  · rw [hsc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma lngC_cap_fast {N : ℕ} (hN : 2 ≤ N) (hL : 4 ≤ logScale N) {U : ℝ}
    (hfast : logScale N ^ 4 * sc eW N ≤ U) :
    sc eW N ≤ U / 8 ∧ logScale N ^ 2 * sc eW N ≤ U / 16 := by
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hw : 0 ≤ sc eW N := Real.rpow_nonneg hn _
  have h2 : (16 : ℝ) ≤ logScale N ^ 2 := by
    simpa only [show (4 : ℝ) ^ 2 = 16 by norm_num] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hL 2
  have h4 : (8 : ℝ) ≤ logScale N ^ 4 := by
    have h := pow_le_pow_right₀ (rf_one_le_log hN) (show 2 ≤ 4 by decide)
    linarith
  constructor
  · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right h4 hw).trans hfast
  · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr
    calc
      _ = (16 * logScale N ^ 2) * sc eW N := by ring
      _ ≤ logScale N ^ 4 * sc eW N := by
        rw [show logScale N ^ 4 = logScale N ^ 2 * logScale N ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)) hw
      _ ≤ _ := hfast

end ChaosF.Proofs
