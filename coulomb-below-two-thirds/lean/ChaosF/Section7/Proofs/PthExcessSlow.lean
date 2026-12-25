module

public import ChaosF.Section7.RestartDefs

/-! # Powers for the slow marker terms and discarded pairs -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7

private theorem pth_excess_hmark {N : ℕ} (hp : (0 : ℝ) < N) :
    hMark N = (N : ℝ) ^ (-204288 * eta) := by
  unfold hMark sch1 powScale
  rw [← Real.rpow_add hp]
  congr 1
  push_cast
  ring

theorem pth_excess_slow {N : ℕ} (hN : 2 ≤ N) (L : Restart N) (hl : L.Outer) :
    let B := N * scTau N * scRho N * L.f'
    let g := powScale (-100) N * (likelihoodScale N * L.I.h)
    L.h' / scTau N * (B * (scum N ^ 3 + N * L.I.h * L.I.d ^ 2 * scum N ^ 4)) ≤ 2 * g := by
  intro B g
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  have hh' := hl.2.2.2.trans (pth_excess_hmark hp)
  have hf : L.f' = (N : ℝ) ^ (1 - (204288 + 2 * 501919) * eta) := by
    unfold Restart.f'
    rw [hh']
    unfold scRf powScale
    nth_rw 1 [← Real.rpow_one (N : ℝ)]
    simp only [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
    congr 1
    push_cast
    ring
  have hB : B = (N : ℝ) ^ (125929 * eta) := by
    unfold B
    rw [hf]
    unfold scTau scRho powScale
    nth_rw 1 [← Real.rpow_one (N : ℝ)]
    simp only [← Real.rpow_add hp]
    congr 1
    norm_num [eta]
  have hhd : N * L.I.h * L.I.d ^ 2 = (N : ℝ) ^ (1 - (219583 + 2 * 390269) * eta) := by
    rw [hl.1, hl.2.1]
    unfold sch1 scd1 powScale
    nth_rw 1 [← Real.rpow_one (N : ℝ)]
    simp only [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
    congr 1
    push_cast
    ring
  have h₁ : L.h' / scTau N * (B * scum N ^ 3) ≤ g := by
    unfold g
    rw [hh', hB, hl.1]
    unfold scTau scum scu0 sch1 likelihoodScale powScale
    simp only [← Real.rpow_mul_natCast hp.le, ← Real.rpow_sub hp, ← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  have h₂ : L.h' / scTau N * (B * (N * L.I.h * L.I.d ^ 2 * scum N ^ 4)) ≤ g := by
    unfold g
    rw [hh', hB, hhd, hl.1]
    unfold scTau scum scu0 sch1 likelihoodScale powScale
    simp only [← Real.rpow_mul_natCast hp.le, ← Real.rpow_sub hp, ← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  rw [mul_add, mul_add]
  linarith only [h₁, h₂]

theorem pth_excess_drop {N : ℕ} (hN : 2 ≤ N) (L : Restart N) (hl : L.Outer ∨ L.InnerL) :
    pPlus L.I.h N * (N * L.h' ^ 3 * scTau N * scRho N * (L.h' / scTau N)) ≤
      2 * powScale (-20000) N * (likelihoodScale N * L.I.h) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hp _
  have hhc : powScale (-280000) N ≤ hc L.I.h N := by
    apply le_min
    · rcases hl with ho | hi <;> rw [show L.I.h = _ from by first | exact ho.1 | exact hi.1] <;>
        exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
    · unfold scD scW powScale
      rw [← Real.rpow_mul hp.le, ← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  have hc₀ : 0 < hc L.I.h N := (Real.rpow_pos_of_pos hp _).trans_le hhc
  have hh : 0 ≤ L.I.h := hc₀.le.trans (min_le_left _ _)
  have hmu : muPlus L.I.h N ≤ 2 * (L.I.h / hc L.I.h N) := by
    have h := (one_le_div hc₀).mpr (min_le_left _ _)
    unfold muPlus
    linarith
  let M := (N : ℝ) * L.h' ^ 4 * scRho N
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hp.le (by positivity)) (Real.rpow_nonneg hp.le _)
  have hM' : M ≤ powScale (-280000) N * powScale (-20000) N := by
    unfold M
    rcases hl with ho | hi
    · rw [ho.2.2.2, pth_excess_hmark hp]
      unfold scRho powScale
      nth_rw 1 [← Real.rpow_one (N : ℝ)]
      simp only [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
    · rw [hi.2.2.2]
      unfold scH scRho powScale
      nth_rw 1 [← Real.rpow_one (N : ℝ)]
      simp only [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  have hdiv : M / hc L.I.h N ≤ powScale (-20000) N :=
    (div_le_iff₀ hc₀).mpr (hM'.trans
      ((mul_le_mul_of_nonneg_right hhc (Real.rpow_nonneg hp.le _)).trans_eq (mul_comm _ _)))
  have hlik : 0 ≤ likelihoodScale N := Real.rpow_nonneg hp.le _
  calc
    _ = likelihoodScale N * muPlus L.I.h N * M := by unfold pPlus M; field_simp
    _ ≤ likelihoodScale N * (2 * (L.I.h / hc L.I.h N)) * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmu hlik) hM
    _ = 2 * (likelihoodScale N * L.I.h) * (M / hc L.I.h N) := by ring
    _ ≤ 2 * (likelihoodScale N * L.I.h) * powScale (-20000) N :=
      mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = _ := by ring

end ChaosF.Proofs
