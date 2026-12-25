module

public import ChaosF.Section7.Proofs.SignedIncrRestorePower
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace ChaosF.S7
open Set Metric

/-- A single-shell derivative translation bound with an integrable radial
envelope. The factor `min 1 (l/z)` remains valid even when the segment
passes through zero, where the derivative field need not be continuous. -/
theorem signed_incr_restore_derivative_shell
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (G : X → E)
    (σ z A B l : ℝ) (hσ : 0 ≤ σ) (hz : 0 < z) (hA : 0 ≤ A) (hB : 0 ≤ B) (hl : 0 < l)
    (hG0 : G 0=0) (hGv : ∀ w ≠ 0, ‖G w‖ ≤ B*(1+(z/‖w‖)^σ))
    (hGs : ∀ w, A*z < ‖w‖ → G w=0)
    (hGd : ∀ w ≠ 0, DifferentiableAt ℝ G w)
    (hGJ : ∀ w ≠ 0, ‖fderiv ℝ G w‖ ≤ (B/z)*(1+(z/‖w‖)^(1+σ)))
    (x y : X) (hxy : dist x y ≤ l) :
    let H (w : X) := if ‖w‖ ≤ (A+1)*z then
      (max 6 (2^(1+σ)))*B*(1+(z/‖w‖)^(1+σ)) else 0
    ‖G x-G y‖ ≤ min 1 (l/z)*(H x+H y) := by
  let T := max 6 ((2:ℝ)^(1+σ))
  let W (w : X) := 1+(z/‖w‖)^(1+σ)
  let H (w : X) := if ‖w‖ ≤ (A+1)*z then T*B*W w else 0
  change ‖G x-G y‖ ≤ min 1 (l/z)*(H x+H y)
  have hT : 0 ≤ T := le_trans (by norm_num : (0:ℝ) ≤ 6) (le_max_left _ _)
  have hW (w : X) : 0 ≤ W w := by unfold W; positivity
  have hH (w : X) : 0 ≤ H w := by unfold H; split_ifs <;> positivity
  have hGonly (w : X) : ‖G w‖ ≤ H w := by
    by_cases hw : ‖w‖ ≤ A*z
    · have hw' : ‖w‖ ≤ (A+1)*z := hw.trans (by nlinarith only [hz])
      rw [show H w=T*B*W w by exact if_pos hw']
      by_cases hw₀ : w=0
      · subst w
        rw [hG0,norm_zero]
        positivity
      let t := z/‖w‖
      have ht : 0 ≤ t := by unfold t; positivity
      have htw : 1+t^σ ≤ 2*(1+t^(1+σ)) := by
        by_cases ht₁ : t ≤ 1
        · have h₁ : t^σ ≤ 1 := Real.rpow_le_one ht ht₁ hσ
          nlinarith only [h₁,Real.rpow_nonneg ht (1+σ)]
        · have h₁ : t^σ ≤ t^(1+σ) :=
            Real.rpow_le_rpow_of_exponent_le (le_of_not_ge ht₁) (by linarith)
          nlinarith only [h₁,Real.rpow_nonneg ht (1+σ)]
      exact ((hGv w hw₀).trans (mul_le_mul_of_nonneg_left htw hB)).trans
        (show B*(2*W w) ≤ T*B*W w from
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            ((by norm_num : (2:ℝ) ≤ 6).trans (le_max_left _ _)) hB) (hW w)).trans_eq' (by ring))
    · rw [hGs w (lt_of_not_ge hw),norm_zero]
      exact hH w
  by_cases hlz : z ≤ l
  · rw [min_eq_left ((one_le_div hz).2 hlz),one_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hGonly _) (hGonly _))
  rw [min_eq_right ((div_le_one₀ hz).2 (le_of_not_ge hlz))]
  have hdist₁ : ‖x‖ ≤ l+‖y‖ := by
    have h := dist_triangle x y 0
    simp only [dist_zero_right] at h
    linarith only [h,hxy]
  have hdist₂ : ‖y‖ ≤ l+‖x‖ := by
    have h := dist_triangle y x 0
    simp only [dist_zero_right,dist_comm y x] at h
    linarith only [h,hxy]
  by_cases hsup : ‖x‖ ≤ A*z ∨ ‖y‖ ≤ A*z
  swap
  · push Not at hsup
    rw [hGs x hsup.1,hGs y hsup.2,sub_zero,norm_zero]
    positivity
  have hxH : ‖x‖ ≤ (A+1)*z := by rcases hsup with h|h <;> nlinarith only [h,hdist₁,hlz,hz]
  have hyH : ‖y‖ ≤ (A+1)*z := by rcases hsup with h|h <;> nlinarith only [h,hdist₂,hlz,hz]
  rw [show H x=T*B*W x by exact if_pos hxH, show H y=T*B*W y by exact if_pos hyH]
  by_cases hsmall : ‖x‖ ≤ 2*l ∨ ‖y‖ ≤ 2*l
  · have hsmall₁ : ‖x‖ ≤ 3*l := by rcases hsmall with h|h <;> linarith only [hl,h,hdist₁]
    have hsmall₂ : ‖y‖ ≤ 3*l := by rcases hsmall with h|h <;> linarith only [hl,h,hdist₂]
    have hsmallG (w : X) (hw : ‖w‖ ≤ 3*l) : ‖G w‖ ≤ (l/z)*(T*B*W w) := by
      by_cases hw₀ : w=0
      · subst w
        rw [hG0,norm_zero]
        positivity
      have hp := signed_incr_restore_near_power σ z l ‖w‖ hσ hz hl (norm_pos_iff.mpr hw₀) hw
      have hT' := mul_le_mul_of_nonneg_right (le_max_left (6:ℝ) ((2:ℝ)^(1+σ))) (hW w)
      refine ((hGv w hw₀).trans (mul_le_mul_of_nonneg_left hp hB)).trans ?_
      calc
        _ = (l/z)*B*(6*W w) := by ring
        _ ≤ (l/z)*B*(T*W w) := mul_le_mul_of_nonneg_left hT' (by positivity)
        _ = _ := by ring
    exact ((norm_sub_le _ _).trans (add_le_add (hsmallG x hsmall₁) (hsmallG y hsmall₂))).trans_eq
      (by ring)
  push Not at hsmall
  have hsub : segment ℝ x y ⊆ closedBall x l :=
    (convex_closedBall x l).segment_subset (mem_closedBall_self hl.le)
      (by simpa [mem_closedBall, dist_comm] using hxy)
  have hrad (w : X) (hw : w ∈ segment ℝ x y) : ‖x‖/2 ≤ ‖w‖ := by
    have h := dist_triangle x w 0
    simp only [dist_zero_right,dist_comm x w] at h
    exact (by linarith only [h,hsmall.1,mem_closedBall.mp (hsub hw)])
  have hn (w : X) (hw : w ∈ segment ℝ x y) : w ≠ 0 := by
    have hpos : 0 < ‖w‖ := lt_of_lt_of_le (by linarith only [hl,hsmall.1]) (hrad w hw)
    exact norm_pos_iff.mp hpos
  have hJ (w : X) (hw : w ∈ segment ℝ x y) :
      ‖fderiv ℝ G w‖ ≤ (B/z)*(T*W x) := by
    refine (hGJ w (hn w hw)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (signed_incr_restore_away_power σ z ‖x‖ ‖w‖ hσ hz
      (by linarith only [hl,hsmall.1]) (hrad w hw)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (hW x))
  have hd := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => hGd w (hn w hw)) hJ (convex_segment (𝕜:=ℝ) x y)
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  rw [norm_sub_rev (G y) (G x)] at hd
  have hdist : ‖y-x‖ ≤ l := by simpa [dist_eq_norm, norm_sub_rev] using hxy
  refine (hd.trans (mul_le_mul_of_nonneg_left hdist (by positivity))).trans ?_
  calc
    _ = (l/z)*(T*B*W x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

end ChaosF.S7
