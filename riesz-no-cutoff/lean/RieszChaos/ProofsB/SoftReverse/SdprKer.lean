module

public import RieszChaos.ProofsB.SoftReverse.SdyDefs
public import RieszChaos.Proofs.RegKernel1

/-! # Pointwise kernel and envelope bounds for `sdpr_hR` (prefix `sdpr_`)

* `sdpr_E3_shift`: moving the point by at most `2Kd` changes the envelope `sdyE 3 d` by at most `(1+2K)^3`.
* `sdpr_ker_diff`: the regularised kernel `K_d` is Lipschitz on such balls, constant `C (1+2K)^3 E_3`. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.SoftUniform

lemma sdpr_E_nonneg (a d : ℝ) (hd : 0 < d) (x : Pos) : 0 ≤ sdyE a d x := by
  unfold sdyE
  exact Real.rpow_nonneg (le_trans hd.le (le_max_right _ _)) _

lemma sdpr_E3_eq {d : ℝ} (hd : 0 < d) (x : Pos) : sdyE 3 d x = ((max ‖x‖ d) ^ 3)⁻¹ := by
  have hm : 0 ≤ max ‖x‖ d := le_trans hd.le (le_max_right _ _)
  unfold sdyE
  rw [Real.rpow_neg hm]
  congr 1
  exact_mod_cast Real.rpow_natCast (max ‖x‖ d) 3

/-- Real inequality behind the envelope comparison. -/
lemma sdpr_max_shift {d δ a b : ℝ} (hd : 0 < d) (hδ : 0 ≤ δ)
    (hab : a ≤ b + δ) : d * max a d ≤ (d + δ) * max b d := by
  have hm : d ≤ max b d := le_max_right _ _
  rcases le_total a (d + δ) with h | h
  · have hmax : max a d ≤ d + δ := max_le h (by linarith)
    calc d * max a d ≤ d * (d + δ) := mul_le_mul_of_nonneg_left hmax hd.le
      _ = (d + δ) * d := by ring
      _ ≤ (d + δ) * max b d := mul_le_mul_of_nonneg_left hm (by linarith)
  · have ha' : max a d = a := max_eq_left (by linarith)
    have hb' : a - δ ≤ max b d := (by linarith : a - δ ≤ b).trans (le_max_left _ _)
    rw [ha']
    nlinarith [mul_le_mul_of_nonneg_left hb' (by linarith : (0:ℝ) ≤ d + δ),
      mul_nonneg hδ (by linarith : (0:ℝ) ≤ a - d - δ)]

/-- Moving the point by at most `2Kd` changes the envelope `E_3` by at most `(1+2K)^3`. -/
lemma sdpr_E3_shift {d K : ℝ} (hd : 0 < d) (hK : 0 ≤ K) (y w : Pos)
    (hyw : ‖y - w‖ ≤ 2 * K * d) : sdyE 3 d w ≤ (1 + 2 * K) ^ 3 * sdyE 3 d y := by
  rw [sdpr_E3_eq hd, sdpr_E3_eq hd]
  have hnorm : ‖y‖ ≤ ‖w‖ + 2 * K * d := by linarith [norm_sub_norm_le y w]
  have hmy0 : 0 ≤ max ‖y‖ d := le_trans hd.le (le_max_right _ _)
  have hmw0 : 0 ≤ max ‖w‖ d := le_trans hd.le (le_max_right _ _)
  have hsh := sdpr_max_shift hd (by positivity : (0:ℝ) ≤ 2 * K * d) hnorm
  have hle : max ‖y‖ d ≤ (1 + 2 * K) * max ‖w‖ d := by
    refine le_of_mul_le_mul_left ?_ hd
    calc d * max ‖y‖ d ≤ (d + 2 * K * d) * max ‖w‖ d := hsh
      _ = d * ((1 + 2 * K) * max ‖w‖ d) := by ring
  have hc : 0 < (1 + 2 * K) ^ 3 := by positivity
  have hpow : (max ‖y‖ d) ^ 3 ≤ ((1 + 2 * K) * max ‖w‖ d) ^ 3 :=
    pow_le_pow_left₀ hmy0 hle 3
  rw [mul_pow] at hpow
  have hmypos : 0 < (max ‖y‖ d) ^ 3 := pow_pos (lt_of_lt_of_le hd (le_max_right _ _)) 3
  have hmwpos : 0 < (max ‖w‖ d) ^ 3 := pow_pos (lt_of_lt_of_le hd (le_max_right _ _)) 3
  have h1 : ((max ‖w‖ d) ^ 3)⁻¹ ≤ ((max ‖y‖ d) ^ 3 / (1 + 2 * K) ^ 3)⁻¹ :=
    inv_anti₀ (div_pos hmypos hc) (by rw [div_le_iff₀ hc]; linarith [hpow])
  calc ((max ‖w‖ d) ^ 3)⁻¹ ≤ ((max ‖y‖ d) ^ 3 / (1 + 2 * K) ^ 3)⁻¹ := h1
    _ = (1 + 2 * K) ^ 3 * ((max ‖y‖ d) ^ 3)⁻¹ := by rw [inv_div, div_eq_mul_inv]

/-- Lipschitz bound of the regularised kernel on a ball of radius `2Kd` with the envelope `E_3`. -/
lemma sdpr_ker_diff {C d K : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (hd : 0 < d) (hK : 0 ≤ K)
    (hC : 0 ≤ C) (hD : ∀ x : Pos, ‖fderiv ℝ (regularisedKernel 2 χ d) x‖ ≤ C * sdyE 3 d x)
    (y y0 : Pos) (h : ‖y - y0‖ ≤ 2 * K * d) :
    ‖regularisedKernel 2 χ d y0 - regularisedKernel 2 χ d y‖ ≤
      C * (1 + 2 * K) ^ 3 * sdyE 3 d y * (2 * K * d) := by
  have hK' : ContDiff ℝ 1 (regularisedKernel 2 χ d) :=
    rk_regKernel_contDiff (by norm_num) hχ hd
  have hdiff : ∀ x ∈ Metric.closedBall y (2 * K * d),
      DifferentiableAt ℝ (regularisedKernel 2 χ d) x :=
    fun x _ => hK'.differentiable (by norm_num) x
  have hbound : ∀ x ∈ Metric.closedBall y (2 * K * d),
      ‖fderiv ℝ (regularisedKernel 2 χ d) x‖ ≤ C * (1 + 2 * K) ^ 3 * sdyE 3 d y := by
    intro x hx
    have hxy : ‖y - x‖ ≤ 2 * K * d := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      rw [norm_sub_rev]; exact hx
    calc ‖fderiv ℝ (regularisedKernel 2 χ d) x‖ ≤ C * sdyE 3 d x := hD x
      _ ≤ C * ((1 + 2 * K) ^ 3 * sdyE 3 d y) :=
        mul_le_mul_of_nonneg_left (sdpr_E3_shift hd hK y x hxy) hC
      _ = C * (1 + 2 * K) ^ 3 * sdyE 3 d y := by ring
  have hmem : y0 ∈ Metric.closedBall y (2 * K * d) := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h
  have hctr : y ∈ Metric.closedBall y (2 * K * d) := Metric.mem_closedBall_self (by positivity)
  have key := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound (convex_closedBall y _)
    hctr hmem
  have hC'0 : 0 ≤ C * (1 + 2 * K) ^ 3 * sdyE 3 d y :=
    mul_nonneg (mul_nonneg hC (by positivity)) (sdpr_E_nonneg 3 d hd y)
  have hy0 : ‖y0 - y‖ ≤ 2 * K * d := by rw [norm_sub_rev]; exact h
  calc ‖regularisedKernel 2 χ d y0 - regularisedKernel 2 χ d y‖
      ≤ C * (1 + 2 * K) ^ 3 * sdyE 3 d y * ‖y0 - y‖ := key
    _ ≤ C * (1 + 2 * K) ^ 3 * sdyE 3 d y * (2 * K * d) :=
        mul_le_mul_of_nonneg_left hy0 hC'0

end RieszChaos.ProofsB
