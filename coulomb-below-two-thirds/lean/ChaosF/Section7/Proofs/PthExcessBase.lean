module

public import ChaosF.Section7.RestartDefs

/-! # Power gains for the base terms in the marker excess -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7

theorem pth_excess_base {N : ℕ} (hN : 2 ≤ N) (L : Restart N) (_hl : L.Outer ∨ L.InnerL) :
    let B := N * scTau N * scRho N * L.f'
    let g := powScale (-2000) N * (likelihoodScale N * L.I.h)
    let J := L.h' / scRf N
    (L.InnerL → J * (B * (L.I.h * (L.I.h + a0 L.I.d N))) ≤ 4 * g) ∧
    (L.Outer → J * (B * (L.I.h * scD N + charge N / (L.I.d * scum N) +
      L.I.h * (pPlus L.I.h N * charge N / L.I.h ^ 2))) ≤ 4 * g) := by
  intro B g J
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp := zero_lt_one.trans_le hn
  have hff (p : ℝ) (hh : L.h' = (N : ℝ) ^ p) :
      L.f' = (N : ℝ) ^ (1 + p - 2 * 501919 * eta) := by
    unfold Restart.f' scRf powScale
    rw [hh]
    nth_rw 1 [← Real.rpow_one (N : ℝ)]
    simp only [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
    congr 1
    push_cast
    ring
  have hB (p : ℝ) (hh : L.h' = (N : ℝ) ^ p) :
      B = (N : ℝ) ^ (2 + p - (100194 + 565751 + 2 * 501919) * eta) := by
    unfold B scTau scRho
    rw [hff p hh]
    unfold powScale
    nth_rw 1 [← Real.rpow_one (N : ℝ)]
    simp only [← Real.rpow_add hp]
    congr 1
    push_cast
    ring
  have habs {p : ℝ} (hh : L.h' = (N : ℝ) ^ p) : J = (N : ℝ) ^ (p + 501919 * eta) := by
    unfold J scRf powScale
    rw [hh, ← Real.rpow_sub hp]
    congr 1
    push_cast
    ring
  have hout : L.Outer → L.h' = (N : ℝ) ^ (-204288 * eta) := by
    intro ho
    rw [ho.2.2.2]
    unfold hMark sch1 powScale
    rw [← Real.rpow_add hp]
    congr 1
    push_cast
    ring
  have hin : L.InnerL → L.h' = (N : ℝ) ^ (-260880 * eta) := by
    intro hi
    rw [hi.2.2.2]
    norm_num [scH, powScale]
  let C := J * B
  have hC {p : ℝ} (hh : L.h' = (N : ℝ) ^ p) :
      C = (N : ℝ) ^ (2 + 2 * p - (100194 + 565751 + 501919) * eta) := by
    unfold C
    rw [habs hh, hB _ hh, ← Real.rpow_add hp]
    congr 1
    ring
  have hg (hh : 0 ≤ L.I.h) : 0 ≤ g :=
    mul_nonneg (Real.rpow_nonneg hp.le _) (mul_nonneg (Real.rpow_nonneg hp.le _) hh)
  constructor
  · intro hi
    have hc := hC (hin hi)
    have hg₀ := hg (show 0 ≤ L.I.h by rw [hi.1]; exact Real.rpow_nonneg hp.le _)
    have h₁ : C * (L.I.h * L.I.h) ≤ g := by
      unfold g
      rw [hc, hi.1]
      unfold scH likelihoodScale powScale
      simp only [← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
    have h₂ : C * (L.I.h * (scD N * likelihoodScale N ^ (1 / 3 : ℝ))) ≤ g := by
      unfold g
      rw [hc, hi.1]
      unfold scH scD likelihoodScale powScale
      simp only [← Real.rpow_mul hp.le, ← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
    have h₃ : C * (L.I.h * (charge N / L.I.d ^ 2)) ≤ g := by
      unfold g
      rw [hc, hi.1, hi.2.1]
      unfold scH scd likelihoodScale powScale charge
      simp only [← Real.rpow_neg_one, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_sub hp, ← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
    unfold a0
    dsimp only [C] at h₁ h₂ h₃
    linarith only [h₁, h₂, h₃, hg₀]
  · intro ho
    have hc := hC (hout ho)
    have hh : 0 < L.I.h := by rw [ho.1]; exact Real.rpow_pos_of_pos hp _
    have h₁ : C * (L.I.h * scD N) ≤ g := by
      unfold g
      rw [hc, ho.1]
      unfold sch1 scD likelihoodScale powScale
      simp only [← Real.rpow_add hp]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
    have h₂ : C * (charge N / (L.I.d * scum N)) ≤ g := by
      unfold g
      rw [hc, ho.1, ho.2.1]
      unfold sch1 scd1 scum scu0 likelihoodScale powScale charge
      simp only [← Real.rpow_neg_one, ← Real.rpow_add hp, ← Real.rpow_sub hp]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
    let r := powScale (-280000) N
    have hr : 0 < r := Real.rpow_pos_of_pos hp _
    have hhc : r ≤ ChaosF.hc L.I.h N := by
      apply le_min
      · rw [ho.1]
        exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
      · unfold r scD scW powScale
        rw [← Real.rpow_mul hp.le, ← Real.rpow_add hp]
        exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
    have hhc₀ := hr.trans_le hhc
    have hmu : muPlus L.I.h N ≤ 2 * (L.I.h / r) := by
      have h := (one_le_div hhc₀).mpr (min_le_left L.I.h _)
      have h' := div_le_div_of_nonneg_left hh.le hr hhc
      unfold muPlus
      linarith
    have hq : 0 ≤ charge N := by unfold charge; positivity
    have hlik : 0 ≤ likelihoodScale N := Real.rpow_nonneg hp.le _
    have hC₀ : 0 ≤ C := by rw [hc]; exact Real.rpow_nonneg hp.le _
    have h₃ : C * (L.I.h * (pPlus L.I.h N * charge N / L.I.h ^ 2)) ≤ 2 * g := calc
      _ ≤ C * (L.I.h * (likelihoodScale N * (2 * (L.I.h / r)) * charge N / L.I.h ^ 2)) := by
        unfold pPlus
        gcongr
      _ = 2 * (C * (likelihoodScale N * (charge N / r))) := by field_simp <;> ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        unfold g
        rw [hc, ho.1]
        unfold r sch1 likelihoodScale powScale charge
        simp only [← Real.rpow_neg_one, ← Real.rpow_add hp, ← Real.rpow_sub hp]
        exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
    dsimp only [C] at h₁ h₂ h₃
    linarith only [h₁, h₂, h₃]

end ChaosF.Proofs
