module
public import CoulombCutoff.Infra.Potential.LocalIntegrability
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section
namespace ChaosF.S6
open Set Metric MeasureTheory
open CoulombCutoff (Pos)

/-- A three-dimensional inverse-square force supported inside the
fine ball has integrable norm with mass proportional to its radius. -/
theorem frozen_supported_force_mass (D : Pos → Pos) (hD : Continuous D) (ρ C : ℝ)
    (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hzero : ∀ x, ρ ≤ ‖x‖ → D x = 0)
    (hbound : ∀ x, ‖D x‖ ≤ C*(‖x‖^2)⁻¹) :
    HasCompactSupport D ∧ Integrable D ∧ (∫ x, ‖D x‖) ≤ 4*Real.pi*C*ρ := by
  have hc : HasCompactSupport D := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Pos) ρ)
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    by_contra! hh
    exact hx (hzero x hh.le)
  have hi : Integrable D := hD.integrable_of_hasCompactSupport hc
  refine ⟨hc,hi,?_⟩
  have heq : (∫ x, ‖D x‖) = ∫ x in ball (0:Pos) ρ, ‖D x‖ := by
    rw [←integral_indicator measurableSet_ball]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ ball (0:Pos) ρ
    · rw [indicator_of_mem hx]
    · have hxn : ρ ≤ ‖x‖ := by
        rwa [mem_ball,dist_zero_right,not_lt] at hx
      rw [indicator_of_notMem hx]
      change ‖D x‖ = 0
      rw [hzero x hxn,norm_zero]
  rw [heq]
  have hi' := (CoulombCutoff.integrableOn_rpow_norm_ball (s:=2) (r:=ρ) (by norm_num) hρ).const_mul C
  have hh : (∫ x in ball (0:Pos) ρ, ‖D x‖) ≤ ∫ x in ball (0:Pos) ρ, C*‖x‖^(-(2:ℝ)) := by
    apply setIntegral_mono_on hi.norm.integrableOn hi' measurableSet_ball
    intro x _
    rw [Real.rpow_neg (norm_nonneg x),Real.rpow_two]
    exact hbound x
  refine hh.trans_eq ?_
  rw [integral_const_mul,CoulombCutoff.integral_rpow_norm_ball (by norm_num) hρ]
  norm_num
  ring

end ChaosF.S6
