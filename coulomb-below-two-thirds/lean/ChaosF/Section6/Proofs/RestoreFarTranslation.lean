module
public import ChaosF.Setting.Basic
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace ChaosF.S6
open Set Metric

/-- Pointwise translation estimate when the segment avoids the
singular core at zero. A radius-independent inverse-cube
majorant is retained for integration against bounded densities. -/
theorem restore_far_translation (D : Pos → Pos) (C ε d : ℝ)
    (hC : 0 ≤ C) (hε : 0 < ε) (hd : 0 ≤ d)
    (hD : ∀ x : Pos, x ≠ 0 → DifferentiableAt ℝ D x ∧
      ‖fderiv ℝ D x‖ ≤ C*((max ε ‖x‖)^3)⁻¹*(1+ε/‖x‖))
    (x y : Pos) (hx : 2*d < ‖x‖) (hxy : ‖x-y‖ ≤ d) :
    ‖D x-D y‖ ≤ 8*C*d*((max ε ‖x‖)^3)⁻¹*(1+2*ε/‖x‖) := by
  let R := ‖x‖
  let M := max ε R
  let S := ball x (R/2)
  have hR : 0 < R := by unfold R; linarith
  have hM : 0 < M := hε.trans_le (le_max_left _ _)
  have hrad (z : Pos) (hz : z ∈ S) : R/2 < ‖z‖ := by
    have hz' : ‖z-x‖ < R/2 := by simpa [S,Metric.mem_ball,dist_eq_norm] using hz
    have hh := norm_sub_norm_le x z
    rw [norm_sub_rev] at hh
    change R-‖z‖ ≤ _ at hh
    linarith
  have hne (z : Pos) (hz : z ∈ S) : z ≠ 0 := norm_pos_iff.mp (by linarith [hrad z hz])
  have hb (z : Pos) (hz : z ∈ S) :
      ‖fderiv ℝ D z‖ ≤ 8*C*(M^3)⁻¹*(1+2*ε/R) := by
    have hz₀ := norm_pos_iff.mpr (hne z hz)
    have hsmall : M/2 ≤ max ε ‖z‖ := by
      rw [←max_div_div_right (by norm_num : (0:ℝ) ≤ 2)]
      exact max_le (by linarith [le_max_left ε ‖z‖])
        ((hrad z hz).le.trans (le_max_right _ _))
    have hp : ((max ε ‖z‖)^3)⁻¹ ≤ 8*(M^3)⁻¹ := by
      calc
        _ ≤ ((M/2)^3)⁻¹ := by
          apply inv_anti₀ (by positivity)
          exact pow_le_pow_left₀ (by positivity) hsmall 3
        _ = _ := by field_simp [hM.ne'] <;> ring
    have hdiv : ε/‖z‖ ≤ 2*ε/R := by
      rw [div_le_div_iff₀ hz₀ hR]
      have h := mul_le_mul_of_nonneg_left (hrad z hz).le hε.le
      nlinarith
    refine (hD z (hne z hz)).2.trans ?_
    calc
      _ ≤ (C*(8*(M^3)⁻¹))*(1+2*ε/R) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp hC) (add_le_add le_rfl hdiv)
          (by positivity) (by positivity)
      _ = _ := by ring
  have hxS : x ∈ S := by simp [S,show 0 < R/2 by positivity]
  have hyS : y ∈ S := by
    rw [show S = ball x (R/2) from rfl,Metric.mem_ball,dist_eq_norm,norm_sub_rev]
    exact hxy.trans_lt (by unfold R; linarith)
  have hh := (convex_ball x (R/2)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hD z (hne z hz)).1) hb hxS hyS
  rw [norm_sub_rev (D y),norm_sub_rev y] at hh
  exact (hh.trans (mul_le_mul_of_nonneg_left hxy (by positivity))).trans_eq
    (by unfold R M; ring)

end ChaosF.S6
