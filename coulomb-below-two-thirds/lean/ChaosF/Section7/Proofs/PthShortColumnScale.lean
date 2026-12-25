module

public import ChaosF.Section4.StepDefs

@[expose] public section

namespace ChaosF.Proofs

private theorem pth_short_column_step_bounds {N : ℕ} (hn : (1 : ℝ) ≤ N) (I : Step N)
    (hs : I.Scales) : scH N ≤ I.h ∧ I.h ≤ sch1 N := by
  rcases hs with ⟨hh, _⟩ | ⟨hh, _⟩ | ⟨hh, _⟩ <;> rw [hh] <;> constructor
  all_goals first | exact le_rfl | exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])

private theorem pth_short_column_core {N : ℕ} (hn : (1 : ℝ) ≤ N) (E : Env)
    (hβ : BetaRange E.β) (z : ℝ) (hz : E.ε N ≤ z) :
    charge N / z ^ 2 ≤ powScale 478000 N := by
  have hp : (0 : ℝ) < N := zero_lt_one.trans_le hn
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos hp _
  calc
    _ ≤ charge N / (E.ε N) ^ 2 := by
      have hq : 0 ≤ charge N := by rw [charge]; positivity
      exact div_le_div_of_nonneg_left hq (pow_pos hε _) (pow_le_pow_left₀ hε.le hz _)
    _ ≤ _ := by
      unfold Env.ε coreRadius powScale
      rw [charge, ← Real.rpow_neg_one, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_sub hp]
      apply Real.rpow_le_rpow_of_exponent_le hn
      norm_num [eta]
      linarith [hβ.2]

private theorem pth_short_column_first {N : ℕ} (hn : (1 : ℝ) ≤ N) (I : Step N)
    (hh : scH N ≤ I.h) (E : Env) (hβ : BetaRange E.β) (z : ℝ) (hz : E.ε N ≤ z) :
    scTau N * charge N * (charge N / z ^ 2) / I.h ≤ powScale (-300000) N := by
  have hp : (0 : ℝ) < N := zero_lt_one.trans_le hn
  have hH : 0 < scH N := Real.rpow_pos_of_pos hp _
  have hq : 0 ≤ charge N := by rw [charge]; positivity
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg hp.le _
  calc
    _ ≤ scTau N * charge N * (charge N / z ^ 2) / scH N :=
      div_le_div_of_nonneg_left (by positivity) hH hh
    _ ≤ scTau N * charge N * powScale 478000 N / scH N := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pth_short_column_core hn E hβ z hz) (mul_nonneg hτ hq)) hH.le
    _ ≤ _ := by
      unfold scTau scH powScale
      rw [charge, ← Real.rpow_neg_one, ← Real.rpow_add hp, ← Real.rpow_add hp, ← Real.rpow_sub hp]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])

private theorem pth_short_column_second {N : ℕ} (hn : (1 : ℝ) ≤ N) (I : Step N)
    (hh : I.h ≤ sch1 N) : scTau N ^ 2 * I.h ≤ powScale (-300000) N := by
  have hp : (0 : ℝ) < N := zero_lt_one.trans_le hn
  calc
    _ ≤ scTau N ^ 2 * sch1 N := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    _ ≤ _ := by
      unfold scTau sch1 powScale
      rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])

/-- The two short-step column terms together have a uniform power saving. -/
theorem pth_short_column_scale {N : ℕ} (hN : 2 ≤ N) (I : Step N) (hs : I.Scales)
    (E : Env) (hβ : BetaRange E.β) (z : ℝ) (hz : E.ε N ≤ z) :
    pPlus I.h N * scTau N * charge N * I.h ^ 2 *
      (charge N / z ^ 2 / I.h ^ 3 + 2 * N * scTau N / I.h) ≤
      6 * powScale (-20000) N * (likelihoodScale N * I.h) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0 : ℝ) < N := zero_lt_one.trans_le hn
  have hz₀ : 0 < z := (Real.rpow_pos_of_pos hp _ : 0 < E.ε N).trans_le hz
  obtain ⟨hhlo, hhhi⟩ := pth_short_column_step_bounds hn I hs
  have hh : 0 < I.h := (Real.rpow_pos_of_pos hp _ : 0 < scH N).trans_le hhlo
  have hhc : powScale (-280000) N ≤ hc I.h N := by
    apply le_min
    · exact (Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta]) :
        powScale (-280000) N ≤ scH N).trans hhlo
    · unfold scD scW powScale
      rw [← Real.rpow_mul hp.le, ← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  have hc₀ : 0 < hc I.h N := (Real.rpow_pos_of_pos hp _).trans_le hhc
  have hmu : muPlus I.h N ≤ 2 * (I.h / hc I.h N) := by
    have h := (one_le_div hc₀).mpr (min_le_left _ _)
    unfold muPlus
    linarith
  let V := likelihoodScale N * I.h
  let X := scTau N * charge N * (charge N / z ^ 2) / I.h + 2 * (scTau N ^ 2 * I.h)
  have hlik : 0 ≤ likelihoodScale N := Real.rpow_nonneg hp.le _
  have hX : 0 ≤ X := by
    have hτ : 0 ≤ scTau N := Real.rpow_nonneg hp.le _
    have hq : 0 ≤ charge N := by rw [charge]; positivity
    unfold X
    positivity
  have hdiv : X / hc I.h N ≤ 3 * powScale (-20000) N := by
    apply (div_le_iff₀ hc₀).mpr
    have hscale : powScale (-300000) N = powScale (-280000) N * powScale (-20000) N := by
      unfold powScale
      rw [← Real.rpow_add hp]
      congr 1
      ring
    calc
      X ≤ powScale (-300000) N + 2 * powScale (-300000) N :=
        add_le_add (pth_short_column_first hn I hhlo E hβ z hz)
          (mul_le_mul_of_nonneg_left (pth_short_column_second hn I hhhi) (by norm_num))
      _ = powScale (-280000) N * (3 * powScale (-20000) N) := by rw [hscale]; ring
      _ ≤ hc I.h N * (3 * powScale (-20000) N) :=
        mul_le_mul_of_nonneg_right hhc (mul_nonneg (by norm_num) (Real.rpow_nonneg hp.le _))
      _ = _ := mul_comm _ _
  calc
    _ = pPlus I.h N * X := by
      unfold X charge
      field_simp [hp.ne', hh.ne', hz₀.ne']
      <;> ring
    _ ≤ likelihoodScale N * (2 * (I.h / hc I.h N)) * X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmu hlik) hX
    _ = 2 * V * (X / hc I.h N) := by unfold V; simp only [div_eq_mul_inv]; ring
    _ ≤ 2 * V * (3 * powScale (-20000) N) :=
      mul_le_mul_of_nonneg_left hdiv (by unfold V; positivity)
    _ = _ := by unfold V; ring

end ChaosF.Proofs
