module

public import RieszChaos.Setting.Prelude
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

@[expose] public section

namespace RieszChaos.ProofsB

open scoped BigOperators

/-- Scale the position coordinate, leaving the velocity coordinate fixed. -/
noncomputable def mthree_spatial_scale_map (l : ℝ) : Phase →L[ℝ] Phase :=
  (l • ContinuousLinearMap.fst ℝ Pos Pos).prod (ContinuousLinearMap.snd ℝ Pos Pos)

@[simp]
theorem mthree_spatial_scale_map_apply (l : ℝ) (z : Phase) :
    mthree_spatial_scale_map l z = (l • z.1, z.2) := rfl

theorem mthree_spatial_scale_map_norm {l : ℝ} (hl : 0 ≤ l) (hl₂ : l ≤ 2) :
    ‖mthree_spatial_scale_map l‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  rw [mthree_spatial_scale_map_apply, Prod.norm_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg hl]
  rw [Prod.norm_def]
  exact max_le (mul_le_mul hl₂ (le_max_left _ _) (norm_nonneg _) (by norm_num))
    ((le_max_right _ _).trans (le_mul_of_one_le_left (by positivity) (by norm_num)))

private theorem mthree_spatial_scale_map_sub {l : ℝ} (hl : 0 ≤ l) (z : Phase) :
    ‖mthree_spatial_scale_map l z - mthree_spatial_scale_map 0 z‖ ≤ l * ‖z‖ := by
  simp only [mthree_spatial_scale_map_apply, zero_smul, Prod.mk_sub_mk, sub_zero, sub_self,
    Prod.norm_def, norm_zero, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hl]
  rw [max_eq_left (mul_nonneg hl (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) hl

/-- The multilinear position jet changes by at most one spatial scale factor. -/
theorem mthree_spatial_scale_multilinear_sub {l : ℝ} (hl : 0 ≤ l) (hl₂ : l ≤ 2)
    {k : ℕ} (hk : k ≤ 3) (D : Phase [×k]→L[ℝ] Pos) :
    ‖D.compContinuousLinearMap (fun _ => mthree_spatial_scale_map l) -
      D.compContinuousLinearMap (fun _ => mthree_spatial_scale_map 0)‖ ≤ 12 * ‖D‖ * l := by
  let L := mthree_spatial_scale_map l
  let O := mthree_spatial_scale_map 0
  have hL : ‖L‖ ≤ 2 := mthree_spatial_scale_map_norm hl hl₂
  have hO : ‖O‖ ≤ 2 := mthree_spatial_scale_map_norm le_rfl (by norm_num)
  have h12 : (k : ℝ) * (2 : ℝ) ^ (k - 1) ≤ 12 := by interval_cases k <;> norm_num
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w => ?_
  change ‖D (fun j => L (w j)) - D (fun j => O (w j))‖ ≤ (12 * ‖D‖ * l) * ∏ j, ‖w j‖
  refine (D.norm_image_sub_le' _ _).trans ?_
  let P := ∏ j, ‖w j‖
  have hterm (i : Fin k) :
      (∏ j, if j = i then ‖L (w i) - O (w i)‖ else max ‖L (w j)‖ ‖O (w j)‖) ≤
        (l * (2 : ℝ) ^ (k - 1)) * P := by
    let c : Fin k → ℝ := fun j => if j = i then l else 2
    have hc : (∏ j, c j) = l * (2 : ℝ) ^ (k - 1) := by
      rw [← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ i)]
      have hi : c i = l := ite_eq_left rfl
      rw [hi]
      congr 1
      rw [show (∏ j ∈ Finset.univ.erase i, c j) = ∏ _j ∈ Finset.univ.erase i, (2 : ℝ) by
        apply Finset.prod_congr rfl
        intro j hj
        exact ite_eq_right (Finset.ne_of_mem_erase hj)]
      simp
    calc
      _ ≤ ∏ j, c j * ‖w j‖ := by
        refine Finset.prod_le_prod₀ (fun j _ => by split <;> positivity) fun j _ => ?_
        by_cases hj : j = i
        · simp only [c, hj]
          exact mthree_spatial_scale_map_sub hl (w i)
        · simp only [c, ite_eq_right hj]
          exact max_le
            ((L.le_opNorm (w j)).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _)))
            ((O.le_opNorm (w j)).trans (mul_le_mul_of_nonneg_right hO (norm_nonneg _)))
      _ = _ := by rw [Finset.prod_mul_distrib, hc]
  calc
    _ ≤ ‖D‖ * ∑ _i : Fin k, (l * (2 : ℝ) ^ (k - 1)) * P :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (norm_nonneg _)
    _ = ((k : ℝ) * (2 : ℝ) ^ (k - 1)) * (‖D‖ * l * P) := by simp; ring
    _ ≤ _ := by
      dsimp [P]
      calc
        _ ≤ 12 * (‖D‖ * l * ∏ j, ‖w j‖) := mul_le_mul_of_nonneg_right h12 (by positivity)
        _ = (12 * ‖D‖ * l) * ∏ j, ‖w j‖ := by ring

end RieszChaos.ProofsB
