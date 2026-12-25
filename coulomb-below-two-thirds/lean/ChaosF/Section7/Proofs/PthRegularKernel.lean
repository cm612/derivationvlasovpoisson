module

public import ChaosF.Section6.PredDefs
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Local comparison of the truncated kernel at regular labels -/

@[expose] public section

namespace ChaosF.Proofs

open S6

lemma pth_regular_kernel_deriv {Bs : ℕ → ℝ} {R : ℝ} {KR : Pos → Pos}
    (h : IsTrunc Bs R KR) (hR : 0 < R) (X z : Pos)
    (hz : z ∈ Metric.closedBall X ((R + ‖X‖) / 2)) :
    ‖fderiv ℝ KR z‖ ≤ 8 * max 0 (Bs 1) * ((R + ‖X‖) ^ 3)⁻¹ := by
  have hz' : ‖z - X‖ ≤ (R + ‖X‖) / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have ht := norm_sub_le z (z - X)
  rw [sub_sub_cancel] at ht
  have hcomp : R + ‖X‖ ≤ 2 * (R + ‖z‖) := by linarith
  have hpow := pow_le_pow_left₀ (show 0 ≤ R + ‖X‖ by positivity) hcomp 3
  have hinv : ((R + ‖z‖) ^ 3)⁻¹ ≤ 8 * ((R + ‖X‖) ^ 3)⁻¹ := by
    rw [← one_div, ← one_div, ← mul_div_assoc, mul_one]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    norm_num [mul_pow] at hpow ⊢
    exact hpow
  have hder := h.bounds 1 z
  rw [norm_iteratedFDeriv_one] at hder
  norm_num at hder
  calc
    _ ≤ Bs 1 * ((R + ‖z‖) ^ 3)⁻¹ := hder
    _ ≤ max 0 (Bs 1) * ((R + ‖z‖) ^ 3)⁻¹ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ ≤ max 0 (Bs 1) * (8 * ((R + ‖X‖) ^ 3)⁻¹) :=
      mul_le_mul_of_nonneg_left hinv (le_max_left _ _)
    _ = _ := by ring

theorem pth_regular_kernel {Bs : ℕ → ℝ} {R : ℝ} {KR : Pos → Pos}
    (h : IsTrunc Bs R KR) (hR : 0 < R) (x y X : Pos)
    (hx : ‖x - X‖ ≤ (R + ‖X‖) / 2) (hy : ‖y - X‖ ≤ (R + ‖X‖) / 2) :
    ‖KR x - KR y‖ ≤ 8 * max 0 (Bs 1) * ‖x - y‖ * ((R + ‖X‖) ^ 3)⁻¹ := by
  let S := Metric.closedBall X ((R + ‖X‖) / 2)
  have hxS : x ∈ S := by simpa [S, Metric.mem_closedBall, dist_eq_norm] using hx
  have hyS : y ∈ S := by simpa [S, Metric.mem_closedBall, dist_eq_norm] using hy
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := KR) (s := S)
    (fun z _ => h.smooth.differentiable (by simp) z)
    (pth_regular_kernel_deriv h hR X) (convex_closedBall X _) hyS hxS
  exact hmv.trans_eq (by ring)

end ChaosF.Proofs
