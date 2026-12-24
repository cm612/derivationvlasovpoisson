module

public import ChaosF.Section7.Proofs.OutFarRow

/-! # Part F, Section 9: replacement of the smooth exterior cutoff by a sharp cutoff -/

@[expose] public section

namespace ChaosF.Proofs

open Classical

private lemma lngA_sharp_diff {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) {ε d : ℝ} (hd : 0 < d)
    (x : Pos) :
    ‖(if d < ‖x‖ then coreForce ζ ε x else 0) - outForce χ ζ ε d x‖ ≤
      if d / 4 ≤ ‖x‖ ∧ ‖x‖ ≤ d then ‖coreForce ζ ε x‖ else 0 := by
  by_cases hfar : d < ‖x‖
  · have houter : 2 ≤ ‖x‖ / (d / 4) := (le_div_iff₀ (by positivity)).2 (by linarith)
    rw [ite_eq_left hfar, xt_out_factor, hχ.outer _ houter, sub_zero, one_smul, sub_self, norm_zero]
    simp [not_le_of_gt hfar]
  by_cases hnear : ‖x‖ < d / 4
  · rw [ite_eq_right hfar, xt_out_zero hχ hd hnear.le, sub_zero, norm_zero]
    simp [not_le_of_gt hnear]
  have hcut := hχ.range (‖x‖ / (d / 4))
  rw [ite_eq_right hfar, ite_eq_left ⟨le_of_not_gt hnear, le_of_not_gt hfar⟩,
    zero_sub, norm_neg, xt_out_factor, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hcut.2])]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hcut.1])

theorem lngA_force_sharp {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) {ε d : ℝ} (hd : 0 < d)
    {N : ℕ} (hN : 2 ≤ N) (f : ℝ → Phase → ℝ) (t : ℝ) (Y : Config N) (j : Fin N) :
    ‖charge N • ∑ i ∈ Finset.univ.filter (fun i => i ≠ j ∧ d < ‖(Y i).1 - (Y j).1‖),
        coreForce ζ ε ((Y j).1 - (Y i).1) - ChaosF.E f t (Y j).1‖ ≤
      ‖outRow (outForce χ ζ ε d) f t Y Finset.univ j‖ +
        ∑ i ∈ Finset.univ.filter
          (fun i => i ≠ j ∧ d / 4 ≤ ‖(Y j).1 - (Y i).1‖ ∧ ‖(Y j).1 - (Y i).1‖ ≤ d),
          charge N * ‖coreForce ζ ε ((Y j).1 - (Y i).1)‖ := by
  let I := Finset.univ.erase j
  let x (i : Fin N) := (Y j).1 - (Y i).1
  let B (i : Fin N) : Prop := d / 4 ≤ ‖x i‖ ∧ ‖x i‖ ≤ d
  let F (i : Fin N) : Pos := coreForce ζ ε (x i)
  let Q (i : Fin N) : Pos := if d < ‖x i‖ then F i else 0
  let V (i : Fin N) : Pos := outForce χ ζ ε d (x i)
  have hfilter :
      Finset.univ.filter (fun i => i ≠ j ∧ d < ‖(Y i).1 - (Y j).1‖) =
        I.filter (fun i => d < ‖x i‖) := by
    ext i
    simp [I, x, norm_sub_rev (Y i).1 (Y j).1, and_comm]
  have hBfilter :
      Finset.univ.filter (fun i => i ≠ j ∧ d / 4 ≤ ‖x i‖ ∧ ‖x i‖ ≤ d) = I.filter B := by
    ext i
    simp [I, B, and_comm]
  have hcharge : 0 ≤ charge N := by unfold charge; positivity
  rw [hfilter, out_univ_row hN]
  change ‖charge N • ∑ i ∈ I.filter (fun i => d < ‖x i‖), F i - ChaosF.E f t (Y j).1‖ ≤
    ‖(∑ i ∈ I, charge N • V i) - ChaosF.E f t (Y j).1‖ +
      ∑ i ∈ Finset.univ.filter (fun i => i ≠ j ∧ d / 4 ≤ ‖x i‖ ∧ ‖x i‖ ≤ d), charge N * ‖F i‖
  rw [hBfilter, Finset.sum_filter, Finset.smul_sum, Finset.sum_filter]
  have hsplit : (∑ i ∈ I, charge N • Q i) - ChaosF.E f t (Y j).1 =
      ((∑ i ∈ I, charge N • V i) - ChaosF.E f t (Y j).1) +
      ∑ i ∈ I, charge N • (Q i - V i) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  change ‖(∑ i ∈ I, charge N • Q i) - ChaosF.E f t (Y j).1‖ ≤ _
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg hcharge]
  have hb := mul_le_mul_of_nonneg_left (lngA_sharp_diff hχ (ζ := ζ) (ε := ε) hd (x i)) hcharge
  by_cases hi : d / 4 ≤ ‖x i‖ ∧ ‖x i‖ ≤ d
  · rw [ite_eq_left hi] at hb ⊢
    exact hb
  · rw [ite_eq_right hi, mul_zero] at hb
    rw [ite_eq_right hi]
    exact hb

end ChaosF.Proofs
