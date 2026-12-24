module

public import RepulsiveChaos.Setting.Basic

/-! TS3: second-order remainder of a `C²` function on the phase space, from the mean value
inequality applied to `G x = H x - DH(p) (x - p)` on the segment `[p, p']`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology

/-- (TS3) `‖H p' - H p - DH(p) d‖ ≤ A (‖p' - p - d‖ + ‖p' - p‖²)` when `‖DH‖, ‖D²H‖ ≤ A`. -/
theorem taylor_along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (H : Phase → F)
    (hH : ContDiff ℝ 2 H) {A : ℝ}
    (h1 : ∀ z, ‖iteratedFDeriv ℝ 1 H z‖ ≤ A) (h2 : ∀ z, ‖iteratedFDeriv ℝ 2 H z‖ ≤ A)
    (p p' d : Phase) :
    ‖H p' - H p - fderiv ℝ H p d‖ ≤ A*(‖p'-p-d‖+‖p'-p‖^2) := by
  have hd : Differentiable ℝ H := hH.differentiable (by norm_num)
  have hH1 : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right (m := 1) (by norm_num)
  have hdd : Differentiable ℝ (fderiv ℝ H) := hH1.differentiable (by norm_num)
  -- Lipschitz bound for the derivative
  have hLip : ∀ x y : Phase, ‖fderiv ℝ H y - fderiv ℝ H x‖ ≤ A*‖y-x‖ := by
    intro x y
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ H) (s := univ)
      (fun x _ => hdd x) ?_ convex_univ (mem_univ x) (mem_univ y)
    intro x _
    have e1 : ‖fderiv ℝ (fderiv ℝ H) x‖ = ‖iteratedFDeriv ℝ (1+1) H x‖ := by
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (f := fderiv ℝ H), norm_iteratedFDeriv_fderiv]
    rw [e1]
    exact h2 x
  set L := fderiv ℝ H p with hLdef
  have hL : ‖L‖ ≤ A := by
    have := h1 p
    rwa [norm_iteratedFDeriv_one] at this
  have hA : 0 ≤ A := le_trans (norm_nonneg _) hL
  -- the auxiliary function `G x = H x - L (x - p)`
  have hGd : ∀ x : Phase, HasFDerivAt (fun y => H y - L (y - p)) (fderiv ℝ H x - L) x := by
    intro x
    have h2' : HasFDerivAt (fun y : Phase => L (y - p)) L x := by
      have := (L.hasFDerivAt).comp x ((hasFDerivAt_id x).sub_const p)
      rw [ContinuousLinearMap.comp_id] at this
      exact this
    exact (hd x).hasFDerivAt.sub h2'
  have hbound : ∀ x ∈ segment ℝ p p', ‖fderiv ℝ (fun y => H y - L (y - p)) x‖ ≤ A*‖p'-p‖ := by
    intro x hx
    rw [(hGd x).fderiv]
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
    have hxp : a • p + b • p' - p = b • (p' - p) := by
      rw [show a = 1 - b by linarith]
      module
    have hnorm : ‖a • p + b • p' - p‖ ≤ ‖p'-p‖ := by
      rw [hxp, norm_smul, Real.norm_of_nonneg hb]
      nlinarith [norm_nonneg (p'-p)]
    calc ‖fderiv ℝ H (a • p + b • p') - L‖
        = ‖fderiv ℝ H (a • p + b • p') - fderiv ℝ H p‖ := rfl
      _ ≤ A*‖a • p + b • p' - p‖ := hLip p _
      _ ≤ A*‖p'-p‖ := mul_le_mul_of_nonneg_left hnorm hA
  have hmv : ‖(H p' - L (p' - p)) - H p‖ ≤ (A*‖p'-p‖)*‖p'-p‖ := by
    have := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := fun y => H y - L (y - p)) (s := segment ℝ p p')
      (fun x _ => (hGd x).differentiableAt) hbound (convex_segment p p')
      (left_mem_segment ℝ p p') (right_mem_segment ℝ p p')
    simpa using this
  have hsplit : H p' - H p - L d = ((H p' - L (p' - p)) - H p) + L ((p'-p) - d) := by
    have hm : L ((p'-p) - d) = L (p'-p) - L d := map_sub L _ _
    rw [hm]; abel
  rw [hsplit]
  have hLd : ‖L ((p'-p) - d)‖ ≤ A*‖p'-p-d‖ := by
    calc ‖L ((p'-p) - d)‖ ≤ ‖L‖*‖(p'-p) - d‖ := L.le_opNorm _
      _ ≤ A*‖p'-p-d‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
  calc ‖((H p' - L (p' - p)) - H p) + L ((p'-p) - d)‖
      ≤ ‖(H p' - L (p' - p)) - H p‖ + ‖L ((p'-p) - d)‖ := norm_add_le _ _
    _ ≤ (A*‖p'-p‖)*‖p'-p‖ + A*‖p'-p-d‖ := add_le_add hmv hLd
    _ ≤ A*(‖p'-p-d‖+‖p'-p‖^2) := by nlinarith [norm_nonneg (p'-p)]

end RepulsiveChaos
