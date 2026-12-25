module

public import ChaosF.Section9.Proofs.LngCSlowBump

/-! Lipschitz estimate for the derivative of the localized exponential. -/

@[expose] public section

namespace ChaosF.Proofs

open Set

lemma lngC_slow_B_diff {L w C : ℝ} (hL : 0 ≤ L) (hw : 0 < w)
    (h : ∀ x, ‖fderiv ℝ ec_theta x‖ ≤ C) (c z z' : Phase) :
    |lngC_slow_B L w c z - lngC_slow_B L w c z'| ≤ L * (C * (w⁻¹ * ‖z-z'‖)) := by
  have he (x y : ℝ) (hx : x ≤ 0) (hy : y ≤ 0) :
      |Real.exp x - Real.exp y| ≤ |x-y| := by
    have hh := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.exp)
      (C := 1) (s := Iic (0 : ℝ)) (fun t _ => Real.differentiableAt_exp)
      (fun t ht => by rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
                      exact Real.exp_le_one_iff.mpr ht) (convex_Iic _) hy hx
    simpa only [Real.norm_eq_abs,one_mul] using hh
  have hneg (x : Phase) : L * (ec_theta x - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hL (sub_nonpos.mpr (ec_theta_range _).2)
  unfold lngC_slow_B lngC_slow_bump
  rw [sub_sub_sub_cancel_right]
  refine (he _ _ (hneg _) (hneg _)).trans ?_
  rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg hL]
  apply mul_le_mul_of_nonneg_left _ hL
  have ht := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := ec_theta)
    (fun x _ => ec_theta_contDiff.differentiable (by norm_num) x) (fun x _ => h x)
    convex_univ (mem_univ (w⁻¹ • (z'-c))) (mem_univ (w⁻¹ • (z-c)))
  rw [Real.norm_eq_abs, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hw.le)] at ht
  exact ht

lemma lngC_slow_G_diff {L C D a w s : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h : ∀ x, ‖fderiv ℝ ec_theta x‖ ≤ C)
    (h' : ∀ x y, ‖fderiv ℝ ec_theta x - fderiv ℝ ec_theta y‖ ≤ D * ‖x - y‖)
    (ha : 0 < a) (hw : 0 < w) (hs : s ∈ Icc 0 a) (c z z' : Phase) (v : Pos) :
    |lngC_slow_G L a w c z s v - lngC_slow_G L a w c z' s v| ≤
      2 * (D + 2*C + C^2) * L^2 * ‖z-z'‖ / w^2 * ‖v‖ := by
  have h0 := zero_le_one.trans hL
  have h1 := ec_G_bound_one hC h c z v ha hw hs.1 (by linarith [hs.2])
  have h2 := ec_G_bound_two hC hD h h' c z z' v ha hw hs.1 (by linarith [hs.2])
  rw [Real.norm_eq_abs] at h1 h2
  have hb : 0 ≤ lngC_slow_B L w c z' := (lngC_slow_bump_range h0 _).1
  have he : lngC_slow_B L w c z' + Real.exp (-L) ≤ 1 := (lngC_slow_bump_range h0 _).2
  rw [lngC_slow_G, lngC_slow_G, show ∀ x y p q : ℝ, x*L*p - y*L*q =
      (x-y)*L*p + y*L*(p-q) from fun x y p q => by ring, add_sub_add_right_eq_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul ((lngC_slow_B L w c z' + Real.exp (-L)) * L),
      abs_of_nonneg h0, abs_of_nonneg (show 0 ≤ (lngC_slow_B L w c z' + Real.exp (-L))*L by positivity)]
  have h3 : (lngC_slow_B L w c z' + Real.exp (-L))*L ≤ L^2 := by nlinarith
  calc
    _ ≤ L * (C * (w⁻¹ * ‖z-z'‖)) * L * (2*C/w * ‖v‖) +
        L^2 * (2 * (D+2*C) * ‖z-z'‖ / w^2 * ‖v‖) := by
      apply add_le_add
      · exact mul_le_mul (mul_le_mul_of_nonneg_right (lngC_slow_B_diff h0 hw h c z z') h0)
          h1 (abs_nonneg _) (by positivity)
      · apply mul_le_mul h3 _ (abs_nonneg _) (sq_nonneg _)
        exact h2.trans (by gcongr; exact min_le_left _ _)
    _ = _ := by ring

end ChaosF.Proofs
