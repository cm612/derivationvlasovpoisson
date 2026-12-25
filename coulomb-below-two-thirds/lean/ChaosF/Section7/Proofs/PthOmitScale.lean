module

public import ChaosF.Section4.StepDefs

@[expose] public section

namespace ChaosF.Proofs

private theorem pth_omit_step_lower {N : ℕ} (hN : (1 : ℝ) ≤ N) (I : Step N)
    (hs : I.Scales) : scH N ≤ I.h := by
  rcases hs with ⟨hh, _⟩ | ⟨hh, _⟩ | ⟨hh, _⟩
  · rw [hh]
  · rw [hh]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num [eta])
  · rw [hh]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num [eta])

private theorem pth_omit_hc_lower {N : ℕ} (hN : (1 : ℝ) ≤ N) (I : Step N)
    (hs : I.Scales) : powScale (-280000) N ≤ hc I.h N := by
  have hp : (0 : ℝ) < N := zero_lt_one.trans_le hN
  unfold hc
  apply le_min
  · exact (Real.rpow_le_rpow_of_exponent_le hN (by norm_num [eta]) :
      powScale (-280000) N ≤ scH N).trans (pth_omit_step_lower hN I hs)
  · unfold scD scW powScale
    rw [← Real.rpow_mul hp.le, ← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num [eta])

/-- The restart allowance times the cubed forecast time has a power saving on every step class. -/
theorem pth_omit_scale {N : ℕ} (hN : 2 ≤ N) (I : Step N) (hs : I.Scales) :
    pPlus I.h N * scTau N ^ 3 ≤ 2 * powScale (-20000) N * (likelihoodScale N * I.h) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0 : ℝ) < N := zero_lt_one.trans_le hn
  have hc₀ : 0 < hc I.h N := (Real.rpow_pos_of_pos hp _).trans_le (pth_omit_hc_lower hn I hs)
  have hle : hc I.h N ≤ I.h := min_le_left _ _
  have hh : 0 ≤ I.h := hc₀.le.trans hle
  have hmu : muPlus I.h N ≤ 2 * (I.h / hc I.h N) := by
    have h := (one_le_div hc₀).mpr hle
    unfold muPlus
    linarith
  have hpow : scTau N ^ 3 ≤ powScale (-280000) N * powScale (-20000) N := by
    unfold scTau powScale
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  have hτ : scTau N ^ 3 / hc I.h N ≤ powScale (-20000) N := by
    apply (div_le_iff₀ hc₀).mpr
    rw [mul_comm]
    exact hpow.trans (mul_le_mul_of_nonneg_right (pth_omit_hc_lower hn I hs)
      (Real.rpow_nonneg hp.le _))
  have hlik : 0 ≤ likelihoodScale N := Real.rpow_nonneg hp.le _
  calc
    _ ≤ likelihoodScale N * (2 * (I.h / hc I.h N)) * scTau N ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmu hlik)
        (pow_nonneg (Real.rpow_nonneg hp.le _) _)
    _ = (2 * (likelihoodScale N * I.h)) * (scTau N ^ 3 / hc I.h N) := by
      simp only [div_eq_mul_inv]
      ring
    _ ≤ (2 * (likelihoodScale N * I.h)) * powScale (-20000) N :=
      mul_le_mul_of_nonneg_left hτ (by positivity)
    _ = _ := by ring

end ChaosF.Proofs
