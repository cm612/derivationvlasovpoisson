module

public import ChaosF.Section4.StepDefs

@[expose] public section

namespace ChaosF.Proofs

private theorem pth_short_step_range {N : ℕ} (hn : (1 : ℝ) ≤ N) (I : Step N)
    (hs : I.Scales) : powScale (-280000) N ≤ I.h ∧ I.h ≤ sch1 N := by
  rcases hs with ⟨hh, _⟩ | ⟨hh, _⟩ | ⟨hh, _⟩ <;> rw [hh]
  · exact ⟨Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta]),
      Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])⟩
  · exact ⟨Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta]), le_rfl⟩
  · exact ⟨Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta]),
      Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])⟩

/-- The short-step count, multiplied by the restart allowance, has a uniform power saving. -/
theorem pth_short_scale {N : ℕ} (hN : 2 ≤ N) (I : Step N) (hs : I.Scales) :
    pPlus I.h N * (N * I.h ^ 3 * scTau N * scRho N) ≤
      2 * powScale (-20000) N * (likelihoodScale N * I.h) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0 : ℝ) < N := zero_lt_one.trans_le hn
  obtain ⟨hhlo, hhhi⟩ := pth_short_step_range hn I hs
  have hhc : powScale (-280000) N ≤ hc I.h N := by
    apply le_min hhlo
    unfold scD scW powScale
    rw [← Real.rpow_mul hp.le, ← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  have hc₀ : 0 < hc I.h N := (Real.rpow_pos_of_pos hp _).trans_le hhc
  have hh₀ : 0 ≤ I.h := hc₀.le.trans (min_le_left _ _)
  have hmu : muPlus I.h N ≤ 2 * (I.h / hc I.h N) := by
    have h := (one_le_div hc₀).mpr (min_le_left _ _)
    unfold muPlus
    linarith
  let M := (N : ℝ) * I.h ^ 3 * scTau N * scRho N
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg hp.le _
  have hρ : 0 ≤ scRho N := Real.rpow_nonneg hp.le _
  have hM : 0 ≤ M := by unfold M; positivity
  have hM' : M / hc I.h N ≤ powScale (-20000) N := by
    apply (div_le_iff₀ hc₀).mpr
    calc
      M ≤ N * (sch1 N) ^ 3 * scTau N * scRho N := by
        unfold M
        gcongr
      _ ≤ powScale (-280000) N * powScale (-20000) N := by
        unfold sch1 scTau scRho powScale
        conv_lhs =>
          lhs
          lhs
          lhs
          rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp, ← Real.rpow_add hp,
          ← Real.rpow_add hp, ← Real.rpow_add hp]
        exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
      _ ≤ hc I.h N * powScale (-20000) N :=
        mul_le_mul_of_nonneg_right hhc (Real.rpow_nonneg hp.le _)
      _ = _ := mul_comm _ _
  have hlik : 0 ≤ likelihoodScale N := Real.rpow_nonneg hp.le _
  calc
    _ ≤ likelihoodScale N * (2 * (I.h / hc I.h N)) * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmu hlik) hM
    _ = (2 * (likelihoodScale N * I.h)) * (M / hc I.h N) := by
      simp only [div_eq_mul_inv]
      ring
    _ ≤ (2 * (likelihoodScale N * I.h)) * powScale (-20000) N :=
      mul_le_mul_of_nonneg_left hM' (by positivity)
    _ = _ := by ring

end ChaosF.Proofs
