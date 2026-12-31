module

public import RieszChaos.ProofsB.Cut.MarkAddRows

@[expose] public section
namespace RieszChaos.ProofsB

set_option maxHeartbeats 650000 in
/-- For r ≤ h ≤ 1, the one-mark velocity derivative suprema
h²r^{1+d}, h³r^{1+d}, h⁴r^{1+d} fit all ten M3 row scales. -/
theorem cut_mark_add_sizes_of_projection (a : MidScales) (N : ℕ)
    {W A bg bH bM : ℝ} (hW : 0 ≤ W) (hA : 0 ≤ A)
    (hr : 0 < a.r N) (hrh : a.r N ≤ a.h N) (hh1 : a.h N ≤ 1)
    (hg : bg ≤ A*(a.h N)^2*(a.r N)^(1+a.d))
    (hH : bH ≤ A*(a.h N)^3*(a.r N)^(1+a.d))
    (hM : bM ≤ A*(a.h N)^4*(a.r N)^(1+a.d)) :
    cut_mark_add_sizes a N W (A*(1+W)) bg bH bM := by
  let h := a.h N
  let r := a.r N
  let d := a.d
  let t := h/r
  let D := midD a N
  let G := midG a N
  let C := A*(1+W)
  have hh : 0 < h := hr.trans_le hrh
  have hr₁ : r ≤ 1 := hrh.trans hh1
  have hD : 0 ≤ D := by unfold D midD; positivity
  have hG : 0 ≤ G := by unfold G midG; positivity
  have ht : 0 ≤ t := by unfold t; positivity
  have hhr : h ≤ t := by
    unfold t
    rw [le_div_iff₀ hr]
    exact mul_le_of_le_one_right hh.le hr₁
  have hrw : r^(1+d) = r*r^d := by rw [Real.rpow_add hr,Real.rpow_one]
  have hDr : D ≤ r^d := by
    change h^2*r^d ≤ r^d
    exact mul_le_of_le_one_left (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left hh1 hh.le])
  have htD : t*D ≤ h*r^(-1+d) := by
    refine (mul_le_mul_of_nonneg_left hDr ht).trans_eq ?_
    unfold t
    rw [Real.rpow_add hr,Real.rpow_neg hr.le,Real.rpow_one,div_eq_mul_inv,mul_assoc]
  have hDG : D ≤ G := by
    have hpow : h^(1/2:ℝ) ≤ 1 :=
      Real.rpow_le_one (by positivity) hh1 (by norm_num)
    have hinv : 1 ≤ r⁻¹ := by simpa only [one_div] using (one_le_div hr).2 hr₁
    have heq : h^2 = h^(3/2:ℝ)*h^(1/2:ℝ) := by
      rw [← Real.rpow_add hh,show (3/2:ℝ)+1/2 = 2 by norm_num,Real.rpow_two]
    have hG' : G = h^(3/2:ℝ)*r⁻¹*r^d := by
      unfold G midG
      change h^(3/2:ℝ)*r^(-1+d) = _
      rw [Real.rpow_add hr,Real.rpow_neg hr.le,Real.rpow_one,mul_assoc]
    change h^2*r^d ≤ G
    rw [heq,hG']
    gcongr
    exact hpow.trans hinv
  have hAC : A ≤ C := by unfold C; nlinarith [mul_nonneg hA hW]
  have hAW : A*W ≤ C := by unfold C; linarith
  have hgD : bg ≤ A*D := by
    calc
      _ ≤ A*h^2*r^(1+d) := hg
      _ = A*D*r := by unfold D midD; rw [hrw]; ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hr₁
  have hHD : bH ≤ A*t*D := by
    calc
      _ ≤ A*h^3*r^(1+d) := hH
      _ = A*h*D*r := by unfold D midD; rw [hrw]; ring
      _ ≤ A*h*D := mul_le_of_le_one_right (by positivity) hr₁
      _ ≤ _ := by gcongr
  have hMD : bM ≤ A*t^2*D := by
    calc
      _ ≤ A*h^4*r^(1+d) := hM
      _ = A*h^2*D*r := by unfold D midD; rw [hrw]; ring
      _ ≤ A*h^2*D := mul_le_of_le_one_right (by positivity) hr₁
      _ ≤ _ := by gcongr
  refine ⟨hgD.trans (mul_le_mul_of_nonneg_right hAC hD),
    hgD.trans (mul_le_mul hAC hDG hD (by positivity)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      _ ≤ A*D*W := mul_le_mul_of_nonneg_right hgD hW
      _ = A*W*D := by ring
      _ ≤ C*r^d := mul_le_mul hAW hDr hD (by positivity)
  · change bH ≤ C*(t*D)
    exact hHD.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hAC (mul_nonneg ht hD))
  · change bH ≤ C*(t*G)
    calc
      _ ≤ A*t*D := hHD
      _ ≤ C*t*G := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ (A*t*D)*W := mul_le_mul_of_nonneg_right hHD hW
      _ = (A*W)*(t*D) := by ring
      _ ≤ C*(h*r^(-1+d)) := mul_le_mul hAW htD (mul_nonneg ht hD) (by positivity)
      _ = _ := by ring
  · change bM ≤ C*t*(t*D)
    calc
      _ ≤ A*t^2*D := hMD
      _ ≤ C*t^2*D := by gcongr
      _ = _ := by ring
  · change bM ≤ C*t*(t*G)
    calc
      _ ≤ A*t^2*D := hMD
      _ ≤ C*t^2*G := by gcongr
      _ = _ := by ring

end RieszChaos.ProofsB
