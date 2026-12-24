module
public import RepulsiveChaos.Step.Rest.ForceSecant

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- A bootstrap-close physical separation has force bounded at the
clamped reference radius, including when either separation is sub-core. -/
theorem core_force_close (ε σ : ℝ) (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1)
    (x y : Pos) (hxy : ‖x-y‖ ≤ max ε ‖y‖/2) :
    ‖coreForce ε σ x‖ ≤ 4/(max ε ‖y‖)^2 := by
  by_cases hy : ‖y‖ ≤ 2*ε
  · have hρ : max ε ‖y‖ ≤ 2*ε := max_le (by linarith) hy
    have hρp : 0 < max ε ‖y‖ := hε.trans_le (le_max_left _ _)
    have hh := (coreForce_bound_proof hε hσ hσ').2 x
    rw [Real.rpow_neg hε.le,Real.rpow_ofNat] at hh
    refine hh.trans ?_
    rw [← one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hp := pow_le_pow_left₀ hρp.le hρ 2
    nlinarith
  · have hεy : ε ≤ ‖y‖ := by linarith
    have hpy : 0 < ‖y‖ := hε.trans_le hεy
    rw [max_eq_right hεy] at hxy ⊢
    have hx : ‖y‖/2 ≤ ‖x‖ := by
      have hh := norm_sub_norm_le y x
      rw [norm_sub_rev] at hh
      linarith
    have hxp := (half_pos hpy).trans_le hx
    have hh : ‖coreForce ε σ x‖ ≤ ‖x‖^(-2:ℝ) := by
      rw [coreForce_eq_softCoeff ε σ hε hσ' x (norm_pos_iff.mp hxp),norm_smul,
        Real.norm_of_nonneg (softCoeff_nonneg ε σ _ hε hxp)]
      calc
        _ ≤ ‖x‖^(-3:ℝ)*‖x‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) hxp.le
        _ = _ := by nth_rw 2 [← Real.rpow_one ‖x‖]; rw [← Real.rpow_add hxp]; norm_num
    refine hh.trans ?_
    have hh' := Real.rpow_le_rpow_of_nonpos (half_pos hpy) hx (show (-2:ℝ)≤0 by norm_num)
    rw [Real.rpow_neg (half_pos hpy).le,Real.rpow_ofNat] at hh'
    refine hh'.trans_eq ?_
    field_simp [hpy.ne'] <;> norm_num

end RepulsiveChaos.StepRest
