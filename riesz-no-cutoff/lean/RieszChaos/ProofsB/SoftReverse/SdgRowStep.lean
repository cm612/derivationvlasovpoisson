module

public import RieszChaos.ProofsB.SoftReverse.SdgPic

/-! # One Picard step with the Volterra kernel evaluated at `t - u`

Used by the row induction of item (1). The integral `∫_s^t A(t-u) du` is rewritten as
`∫_0^{t-s} A σ dσ`, then `sdg_pic_step` applies. -/

@[expose] public section

open MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

namespace RieszChaos.ProofsB

/-- The reflection `∫_s^t g(t-u) du = ∫_0^{t-s} g σ dσ`. -/
lemma sdg_reflect (g : ℝ → ℝ) (s t : ℝ) :
    (∫ u in s..t, g (t - u)) = ∫ σ in (0 : ℝ)..(t - s), g σ := by
  have := intervalIntegral.integral_comp_sub_left g (a := s) (b := t) t
  simpa using this

/-- One abstract induction step of the row bound. -/
lemma sdg_step_abs {K C₀ M : ℝ} {q n : ℕ} (hK : 0 ≤ K) (hC₀ : 0 ≤ C₀) (hM : 0 ≤ M)
    {s t F : ℝ} (h0 : 0 ≤ t - s)
    (hF : F ≤ C₀ * (t - s) ^ q + K * (t - s) *
      ∫ u in s..t, (C₀ * (t - u) ^ q * sdgTh K n (t - u) + M * sdgEp K n (t - u))) :
    F ≤ C₀ * (t - s) ^ q * sdgTh K (n + 1) (t - s) + M * sdgEp K (n + 1) (t - s) := by
  have hsub := sdg_reflect (fun σ : ℝ => C₀ * σ ^ q * sdgTh K n σ + M * sdgEp K n σ) s t
  have hp := sdg_pic_step K C₀ M q n hK hC₀ hM h0
  rw [hsub] at hF
  linarith [hp, hF]

end RieszChaos.ProofsB
