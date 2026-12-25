module

public import ChaosF.Section7.RestartDefs

/-! # A power gain for the dense omitted-source terms -/

@[expose] public section

namespace ChaosF.Proofs

open S7

theorem pth_third_dense_scale {N : ℕ} (hN : 2 ≤ N) (L : Restart N)
    (hl : L.Outer ∨ L.InnerL) :
    scTau N * powScale 258612 N * (L.I.h * pPlus L.I.h N * (charge N / L.I.d ^ 2 + L.I.h)) ≤
      4 * powScale (-500) N * (likelihoodScale N * L.I.h) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  let r := powScale (-280000) N
  have hr : 0 < r := Real.rpow_pos_of_pos hp _
  have hhc : r ≤ hc L.I.h N := by
    apply le_min
    · rcases hl with ⟨hh, _, _, _⟩ | ⟨hh, _, _, _⟩ <;> rw [hh] <;>
        exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
    · unfold r scD scW powScale
      rw [← Real.rpow_mul hp.le, ← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  have hc₀ := hr.trans_le hhc
  have hh₀ : 0 ≤ L.I.h := (hr.le.trans hhc).trans (min_le_left _ _)
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hlu : muPlus L.I.h N ≤ 2 * (L.I.h / r) := by
    have h₁ := (one_le_div hc₀).mpr (min_le_left L.I.h _)
    have h₂ := div_le_div_of_nonneg_left hh₀ hr hhc
    unfold muPlus
    linarith
  have hterm₁ : scTau N * powScale 258612 N * (L.I.h / r) * (charge N / L.I.d ^ 2) ≤
      powScale (-500) N := by
    rcases hl with ⟨hh, hd, _, _⟩ | ⟨hh, hd, _, _⟩ <;>
      rw [hh, hd] <;> simp only [r, scTau, sch1, scH, scd1, scd, powScale, charge] <;>
      rw [← Real.rpow_neg_one] <;>
      simp only [← Real.rpow_mul_natCast hp.le, ← Real.rpow_sub hp, ← Real.rpow_add hp] <;>
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  have hterm₂ : scTau N * powScale 258612 N * (L.I.h / r) * L.I.h ≤ powScale (-500) N := by
    rcases hl with ⟨hh, _, _, _⟩ | ⟨hh, _, _, _⟩ <;>
      rw [hh] <;> simp only [r, scTau, sch1, scH, powScale] <;>
      simp only [← Real.rpow_sub hp, ← Real.rpow_add hp] <;>
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  have hcoef : 0 ≤ likelihoodScale N * L.I.h := mul_nonneg (Real.rpow_nonneg hp.le _) hh₀
  have ha : 0 ≤ scTau N * powScale 258612 N :=
    mul_nonneg (Real.rpow_nonneg hp.le _) (Real.rpow_nonneg hp.le _)
  have hb : 0 ≤ charge N / L.I.d ^ 2 + L.I.h := add_nonneg (div_nonneg hq (sq_nonneg _)) hh₀
  calc
    _ = scTau N * powScale 258612 N *
        ((likelihoodScale N * L.I.h) * muPlus L.I.h N * (charge N / L.I.d ^ 2 + L.I.h)) := by
      unfold pPlus
      ring
    _ ≤ scTau N * powScale 258612 N *
        ((likelihoodScale N * L.I.h) * (2 * (L.I.h / r)) * (charge N / L.I.d ^ 2 + L.I.h)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlu hcoef) hb) ha
    _ = 2 * (likelihoodScale N * L.I.h) *
        (scTau N * powScale 258612 N * (L.I.h / r) * (charge N / L.I.d ^ 2) +
          scTau N * powScale 258612 N * (L.I.h / r) * L.I.h) := by ring
    _ ≤ 2 * (likelihoodScale N * L.I.h) * (powScale (-500) N + powScale (-500) N) :=
      mul_le_mul_of_nonneg_left (add_le_add hterm₁ hterm₂) (by positivity)
    _ = _ := by ring

end ChaosF.Proofs
