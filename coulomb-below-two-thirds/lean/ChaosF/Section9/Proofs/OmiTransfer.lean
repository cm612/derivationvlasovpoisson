module

public import ChaosF.Section9.Proofs.OmiAbsMean

/-! # Comparing sharp rows with smooth rows at the preceding sample -/

@[expose] public section

namespace ChaosF.Proofs

open Classical

lemma omi_point_transfer {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {ε d : ℝ} (hε : 0 < ε) (hεd : ε ≤ d / 16)
    {x y : Pos} (hd : d ≤ ‖y‖) (hm : ‖y - x‖ ≤ d / 2) :
    ‖coreForce ζ ε y‖ ≤ 4 * ‖outForce χ ζ ε d x‖ := by
  have hd0 : 0 < d := by linarith
  have hx := norm_sub_norm_le y x
  have hx' := norm_sub_norm_le x y
  rw [norm_sub_rev x y] at hx'
  have hxl : d / 2 ≤ ‖x‖ := by linarith
  have hxu : ‖x‖ / 2 ≤ ‖y‖ := by linarith
  have hxp : 0 < ‖x‖ := by linarith
  refine (xt_coreForce_norm hζ hε y).trans ?_
  rw [xt_out_eq hχ hζ hε hεd hd0 hxl, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (inv_anti₀ (by positivity : 0 < (‖x‖ / 2) ^ 2)
    (pow_le_pow_left₀ (by positivity) hxu 2)).trans_eq ?_
  field_simp
  norm_num

/-- A single comparison for the full exterior and its restriction to an annulus.
The inner cutoff is inactive on the sampled separations in the sharp sum. -/
theorem omi_transfer {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {ε d D : ℝ} (hε : 0 < ε) (hεd : ε ≤ d / 16) (hdD : 2 * d ≤ D)
    {N : ℕ} (hm : 4 * charge N ^ 5 ≤ d)
    {X Y : Config N} (hXY : ∀ i, ‖(Y i).1 - (X i).1‖ ≤ charge N ^ 5)
    (i : Fin N) (S : Finset (Fin N)) (hS : ∀ j ∈ S, j ≠ i ∧ d ≤ ‖(Y i).1 - (Y j).1‖) :
    let F := fun r k => charge N * ‖outForce χ ζ ε r ((X i).1 - (X k).1)‖
    let V := ∑ j ∈ S, charge N * ‖coreForce ζ ε ((Y i).1 - (Y j).1)‖
    V ≤ 4 * ∑ j ∈ Finset.univ.erase i, F d j ∧
    ((∀ j ∈ S, ‖(Y i).1 - (Y j).1‖ ≤ D / 6) →
      V ≤ 4 * ∑ j ∈ Finset.univ.erase i, (F d j - F D j)) := by
  intro F V
  have hd : 0 < d := by linarith
  have hD : 0 < D := by linarith
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hsub : S ⊆ Finset.univ.erase i :=
    fun j hj => Finset.mem_erase.mpr ⟨(hS j hj).1, Finset.mem_univ _⟩
  have hmove (j : Fin N) :
      ‖((Y i).1 - (Y j).1) - ((X i).1 - (X j).1)‖ ≤ d / 2 := by
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (by linarith [hXY i, hXY j])
  have hV : V ≤ 4 * ∑ j ∈ S, F d j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    dsimp only [F]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (omi_point_transfer hχ hζ hε hεd (hS j hj).2 (hmove j)) hq
  constructor
  · exact hV.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => mul_nonneg hq (norm_nonneg _))) (by norm_num))
  intro hfar
  refine hV.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  calc
    _ = ∑ j ∈ S, (F d j - F D j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have ht := norm_sub_norm_le ((X i).1 - (X j).1) ((Y i).1 - (Y j).1)
      rw [norm_sub_rev ((X i).1 - (X j).1) ((Y i).1 - (Y j).1)] at ht
      have hu : ‖(X i).1 - (X j).1‖ ≤ D / 4 := by
        linarith [hfar j hj, (hS j hj).2, hmove j]
      dsimp only [F]
      rw [xt_out_zero hχ hD hu, norm_zero, mul_zero, sub_zero]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro j _ _
      dsimp only [F]
      rw [← mul_sub]
      exact mul_nonneg hq (omi_abs_diff_nonneg hχ hd hdD _)

end ChaosF.Proofs
