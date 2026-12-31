module

public import RieszChaos.ProofsB.VarSup.ProcessGrad

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory

theorem cut_outer_mix_grad_cap {α C r h : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (hh : 0 < h)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (x y : Phase) :
    (∫ u in (0:ℝ)..h, varSupGradBound α C r Φ s x y u) ≤
      C*(r+h)*(r^(-1-α)+r^(2-α))*h := by
  let L := C*(r+h)*(r^(-1-α)+r^(2-α))
  have hb (u : ℝ) (hu : u ∈ uIoc (0:ℝ) h) : ‖varSupGradBound α C r Φ s x y u‖ ≤ L := by
    rw [uIoc_of_le hh.le] at hu
    rw [Real.norm_of_nonneg (varSup_grad_nonneg hC hr Φ s x y hu.1.le)]
    unfold varSupGradBound L
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (add_le_add (le_refl r) hu.2) hC
    · refine add_le_add (mul_le_of_le_one_right (Real.rpow_nonneg hr.le _) ?_) (le_refl _)
      unfold Set.indicator
      split <;> norm_num
    · have J : 0 ≤ ({z : Phase | ‖position (Φ (s+u) s x) - position (Φ (s+u) s z)‖ ≤ 2*r} :
          Set Phase).indicator (fun _ => (1:ℝ)) y :=
        indicator_nonneg (fun _ _ => zero_le_one) _
      positivity
    · positivity
  exact (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]
    have H := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := h) hb
    simpa only [sub_zero,abs_of_pos hh] using H)

end RieszChaos.ProofsB
