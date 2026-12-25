module
public import RepulsiveChaos.Stress.Chord.Weights
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressRest
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal

/-- B0: the compactly supported transition derivative has total mass one. -/
theorem theta_facts :
    ∃ Cθ : ℝ, 0 < Cθ ∧ ContDiff ℝ (⊤ : ℕ∞) stressTheta ∧ (∀ r, 0 ≤ deriv stressTheta r ∧ deriv stressTheta r ≤ Cθ) ∧
      (∀ r, r ∉ Ioo (1 / 2 : ℝ) 1 → deriv stressTheta r = 0) ∧
      ∫ r in Icc (1 / 2 : ℝ) 1, deriv stressTheta r = 1 := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) stressTheta := by
    unfold stressTheta
    exact StressChord.smoothSwitch_contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hd (r : ℝ) : HasDerivAt stressTheta (deriv smoothSwitch (2*r-1)*2) r := by
    have h : HasDerivAt (fun x : ℝ => 2*x-1) 2 r := by
      simpa using ((hasDerivAt_id' r).const_mul (2:ℝ)).sub_const 1
    exact (StressChord.smoothSwitch_hasDerivAt (2*r-1)).comp r h
  have hsign (r : ℝ) : 0 ≤ deriv stressTheta r := by
    rw [(hd r).deriv]
    apply mul_nonneg _ (by norm_num)
    have hm : Monotone smoothSwitch := by
      rw [funext smoothSwitch_eq_smoothTransition]
      exact Real.smoothTransition.monotone
    exact hm.deriv_nonneg
  have hsupp (r : ℝ) (hr : r ∉ Ioo (1/2:ℝ) 1) : deriv stressTheta r = 0 := by
    rw [(hd r).deriv,StressChord.smoothSwitch_deriv_zero (show 2*r-1 ∉ Ioo (0:ℝ) 1 from by
      intro hh
      exact hr ⟨by linarith [hh.1],by linarith [hh.2]⟩),zero_mul]
  have hdc := (contDiff_infty_iff_deriv.mp hf).2.continuous
  obtain ⟨B,hB,hbound⟩ := StressChord.bdd_of_zero_off hdc hsupp
  refine ⟨B+1,by positivity,hf,fun r => ⟨hsign r, (le_abs_self _).trans ((hbound r).trans (by linarith))⟩,hsupp,?_⟩
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => (hf.differentiable (by simp) r).hasDerivAt) (hdc.intervalIntegrable (1/2:ℝ) 1)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ) ≤ 1),hFTC]
  unfold stressTheta
  rw [StressChord.smoothSwitch_one (by norm_num),StressChord.smoothSwitch_zero (by norm_num)]
  norm_num

end RepulsiveChaos.StressRest
