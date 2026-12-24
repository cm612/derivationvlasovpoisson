module
public import CoulombCutoff.Infra.Potential.LocalIntegrability

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory Metric CoulombCutoff
open scoped ENNReal

theorem restore_subcritical_ball (r S p C : ℝ) (hS : 0 < S) (hrS : r < S)
    (hp : p < 3) (hC : 0 ≤ C) :
    (∫⁻ x : Pos, ENNReal.ofReal ((closedBall (0:Pos) r).indicator
      (fun y => C*‖y‖^(-p)) x)) ≤
      ENNReal.ofReal (C*(4*Real.pi*S^(3-p)/(3-p))) := by
  classical
  let G : Pos → ℝ := (ball (0:Pos) S).indicator (fun y => C*‖y‖^(-p))
  have hG₀ (x : Pos) : 0 ≤ G x := by
    unfold G
    rw [indicator_apply]
    split_ifs <;> positivity
  have hG : Integrable G volume :=
    (integrable_indicator_iff measurableSet_ball).mpr
      ((CoulombCutoff.integrableOn_rpow_norm_ball hp hS).const_mul C)
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (G x) := by
      apply lintegral_mono
      intro x
      apply ENNReal.ofReal_le_ofReal
      by_cases hx : x ∈ closedBall (0:Pos) r
      · have hx' : x ∈ ball (0:Pos) S := by
          rw [Metric.mem_ball]
          exact (Metric.mem_closedBall.mp hx).trans_lt hrS
        rw [indicator_of_mem hx,show G x = _ from indicator_of_mem hx' _]
      · rw [indicator_of_notMem hx]
        exact hG₀ x
    _ = _ := by
      rw [←ofReal_integral_eq_lintegral_ofReal hG (Filter.Eventually.of_forall hG₀)]
      unfold G
      rw [integral_indicator measurableSet_ball,integral_const_mul,
        CoulombCutoff.integral_rpow_norm_ball hp hS]

end ChaosF.S6
