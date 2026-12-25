module

public import ChaosF.Section7.Proofs.PthWorkFine

/-! # The two terms of the work difference on a single shell -/

@[expose] public section

namespace ChaosF.Proofs

lemma pth_work_shell_algebra {A B H d G r z w δ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hH : 0 ≤ H) (hd : 0 ≤ d) (hG : 1 ≤ G)
    (_hr : 0 < r) (hz : 0 < z) (hw : 0 < w) (hδ : 0 ≤ δ) (hzr : z ≤ 2*r) :
    A*d*G*(r^3)⁻¹*(H*w) + B/r^2*(H*δ) ≤
    (8*A+4*B)*H*(w/z)*(d/z^2+δ/(z*min 1 w))*G := by
  have hg := zero_le_one.trans hG
  have hm : 0 < min 1 w := by positivity
  have h₁ : A*d*G*(r^3)⁻¹*(H*w) ≤ 8*A*H*(w/z)*(d/z^2)*G := by
    calc
      _ ≤ A*d*G*((z/2)^3)⁻¹*(H*w) := by
        gcongr
        linarith
      _ = _ := by field_simp; ring
  have h₂ : B/r^2*(H*δ) ≤ 4*B*H*(w/z)*(δ/(z*min 1 w))*G := by
    calc
      _ ≤ B/(z/2)^2*(H*δ)*G := by
        refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hG)
        gcongr
        linarith
      _ = 4*B*H*(min 1 w/z)*(δ/(z*min 1 w))*G := by field_simp; ring
      _ ≤ _ := by gcongr; exact min_le_right _ _
  refine (add_le_add h₁ h₂).trans ?_
  simp only [add_mul,mul_add]
  linarith [show 0 ≤ 8*A*H*(w/z)*(δ/(z*min 1 w))*G by positivity,
    show 0 ≤ 4*B*H*(w/z)*(d/z^2)*G by positivity]

theorem pth_work_kernel (a b X Y : Pos) {A B H d G r z w δ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hH : 0 ≤ H) (hd : 0 ≤ d) (hG : 1 ≤ G)
    (hr : 0 < r) (hz : 0 < z) (hw : 0 < w) (hδ : 0 ≤ δ) (hzr : z ≤ 2*r)
    (hab : ‖a-b‖ ≤ A*d*G*(r^3)⁻¹) (ha : ‖a‖ ≤ B/r^2)
    (hY : ‖Y‖ ≤ H*w) (hXY : ‖X-Y‖ ≤ H*δ) :
    |inner ℝ a X - inner ℝ b Y| ≤
      (8*A+4*B)*H*(w/z)*(d/z^2+δ/(z*min 1 w))*G := by
  have hg := zero_le_one.trans hG
  rw [show inner ℝ a X - inner ℝ b Y =
    inner ℝ (a-b) Y + inner ℝ a (X-Y) by rw [inner_sub_left,inner_sub_right]; ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_real_inner_le_norm _ _)
    (abs_real_inner_le_norm _ _)).trans ?_)
  exact (add_le_add (mul_le_mul hab hY (norm_nonneg _) (by positivity))
    (mul_le_mul ha hXY (norm_nonneg _) (by positivity))).trans
    (pth_work_shell_algebra hA hB hH hd hG hr hz hw hδ hzr)

end ChaosF.Proofs
