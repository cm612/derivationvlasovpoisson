module
public import RepulsiveChaos.Restart.Variations

@[expose] public section
namespace RepulsiveChaos

/-- (RS2) Clipping never increases the norm (`‖(0,ell)‖ = ell < ‖A‖` in the discarded case). -/
theorem clip_norm_le (ell bound : ℝ) (hell : 0 ≤ ell) (hb : 0 ≤ bound) (A : Phase) :
    ‖clipImpulse ell bound A‖ ≤ ‖A‖ := by
  unfold clipImpulse
  split_ifs with h
  · rw [Prod.norm_def]
    simp only [norm_zero]
    exact max_le (le_refl _) (norm_nonneg A)
  · rw [Prod.norm_def]
    apply max_le
    · simp only [norm_zero]; exact norm_nonneg _
    · simp only
      rw [Real.norm_eq_abs, abs_of_nonneg hell]
      push_neg at h
      linarith

end RepulsiveChaos
