module

public import ChaosF.Section6.Proofs.RestoreCoreRegular

@[expose] public section
namespace ChaosF.S7
open Filter CoulombCutoff
open scoped Topology

/-- On the punctured unit-scale domain the transition multiplies the
difference of the two fixed homogeneous fields. -/
theorem signed_incr_restore_core_unit_formula (ζ : ℝ → ℝ) (x : Pos) (hx : x ≠ 0) :
    coreForce ζ 1 x = ‖x‖^(-(3:ℝ)) • x+
      ζ ‖x‖ • (‖x‖^(-sigmaStar) • x-‖x‖^(-(3:ℝ)) • x) := by
  have hn := norm_pos_iff.mpr hx
  unfold coreForce coreProfile
  simp only [if_neg hx,Real.one_rpow,one_mul,div_one,smul_sub,smul_smul,add_mul,mul_assoc]
  rw [show ‖x‖^(1-sigmaStar)*‖x‖⁻¹=‖x‖^(-sigmaStar) by
    rw [←Real.rpow_neg_one,←Real.rpow_add hn]; congr 1; ring]
  rw [show ‖x‖^(-(2:ℝ))*‖x‖⁻¹=‖x‖^(-(3:ℝ)) by
    rw [←Real.rpow_neg_one,←Real.rpow_add hn]; norm_num]
  module

theorem signed_incr_restore_core_unit_near (ζ : ℝ → ℝ) (hζ : Cutoff ζ)
    (x : Pos) (hx : x ≠ 0) (hr : ‖x‖ < 3/4) :
    coreForce ζ 1 =ᶠ[𝓝 x] fun y : Pos => ‖y‖^(-sigmaStar) • y := by
  filter_upwards [eventually_ne_nhds hx,continuous_norm.continuousAt.eventually (gt_mem_nhds hr)]
    with y hy hnear
  rw [signed_incr_restore_core_unit_formula ζ y hy,hζ.one_of_le ‖y‖ (norm_nonneg _) hnear.le,one_smul]
  abel

theorem signed_incr_restore_core_unit_far (ζ : ℝ → ℝ) (hζ : Cutoff ζ)
    (x : Pos) (hr : 1 < ‖x‖) :
    coreForce ζ 1 =ᶠ[𝓝 x] fun y : Pos => ‖y‖^(-(3:ℝ)) • y := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hr)] with y hy
  have hy₀ : y ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hy)
  rw [signed_incr_restore_core_unit_formula ζ y hy₀,hζ.zero_of_ge ‖y‖ hy.le,zero_smul,add_zero]

end ChaosF.S7
