module

public import RieszChaos.ProofsB.IndFTail1
public import RieszChaos.ProofsB.ZeroSub.ZsbCentre
public import RieszChaos.ProofsB.ZeroSub.ZsbWeight

/-! # Weighted mass of the force removed by a cutoff -/
@[expose] public section

open MeasureTheory Set Filter RieszChaos.Proofs
open scoped ENNReal

namespace RieszChaos.ProofsB

variable {α T d R : ℝ} {χ : ℝ → ℝ}

noncomputable def zsbDiff (α : ℝ) (χ : ℝ → ℝ) (R : ℝ) (u : Pos) : Pos :=
  rieszKernel α u - regularisedKernel α χ R u

theorem zsb_diff_meas (α : ℝ) (hχ : SmoothCutoff χ) (hR : 0 < R) :
    Measurable (zsbDiff α χ R) :=
  (pr_rieszKernel_measurable α).sub (pr_regKernel_measurable hχ hR)

theorem zsb_tail_pos (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hd : d ≤ 2-α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → R ≤ 1 → ∀ x : Pos,
      Integrable (fun y => ‖zsbDiff α χ R (x-y)‖) ∧
      (∫ y, ‖zsbDiff α χ R (x-y)‖) ≤ C * R^(1+d) := by
  obtain ⟨A,hA,ha⟩ := indf_ball_bound hα.lt_three
  refine ⟨A * 2^(3-α), by positivity, fun R hR hu x => ?_⟩
  have hb : (∫⁻ y : Pos, ENNReal.ofReal ‖zsbDiff α χ R (x-y)‖) ≤
      ENNReal.ofReal (A * 2^(3-α) * R^(1+d)) := by
    rw [lintegral_sub_left_eq_self (fun u : Pos => ENNReal.ofReal ‖zsbDiff α χ R u‖) x]
    refine le_trans ?_ ((ha R hR).trans (ENNReal.ofReal_le_ofReal ?_))
    · refine lintegral_mono fun u => ENNReal.ofReal_le_ofReal ?_
      unfold zsbDiff
      rw [norm_sub_rev]
      exact indf_kernel_split (by linarith [hα.one_lt]) hχ hR u
    · rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hR.le, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hR hu
        (by linarith)) (by positivity)
  have hn : ∀ᵐ y : Pos ∂volume, 0 ≤ ‖zsbDiff α χ R (x-y)‖ :=
    Eventually.of_forall fun _ => norm_nonneg _
  have hi : Integrable (fun y : Pos => ‖zsbDiff α χ R (x-y)‖) :=
    ⟨((zsb_diff_meas α hχ hR).comp (measurable_const.sub measurable_id)).norm.aestronglyMeasurable,
     (hasFiniteIntegral_iff_ofReal hn).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at hb
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb⟩

#print axioms zsb_diff_meas
#print axioms zsb_tail_pos

end RieszChaos.ProofsB
