module
public import RieszChaos.ProofsB.Mid.MidShiftedTripleFacts
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1200000
/-- A bounded measurable shifted derivative and force give a
square-integrable normalized impulse sum. -/
theorem mid_shifted_U_fixed {N : ℕ} {μ : Measure (Config N)} [IsFiniteMeasure μ]
    (g : Phase→Phase→(Pos→L[ℝ]ℝ)) (A U : Phase→Phase→Pos)
    (hgm : Measurable (Function.uncurry g)) (hAm : Measurable (Function.uncurry A)) (hUm : Measurable (Function.uncurry U))
    {G R : ℝ} (hG : 0 ≤ G) (hR : 0 ≤ R)
    (hg : ∀ i j,‖g i j‖ ≤ G) (hU : ∀ i k,‖U i k‖ ≤ R) :
    let V := fun X : Config N=>((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>midShiftedEval N A g (fun i _ k=>U i k) false (X i) (X j) (X k))
    Measurable V ∧ Integrable V μ ∧ Integrable (fun X=>V X^2) μ := by
  intro V
  let W (i j k : Phase) := midShiftedEval N A g (fun i _ k=>U i k) false i j k
  have hWm := mid_shifted_eval_measurable (N:=N) A g (fun i _ k=>U i k) false hAm hgm (hUm.comp (measurable_fst.prodMk measurable_snd.snd))
  have hb (i j k : Phase) : |W i j k| ≤ G*R := by
    unfold W midShiftedEval
    simp only [Bool.false_eq_true,if_false,sub_zero]
    exact ((g (i.1,i.2+(N:ℝ)⁻¹•A i k) j).le_opNorm _).trans (mul_le_mul (hg _ _) (hU _ _) (norm_nonneg _) hG)
  exact ⟨mid_shifted_sum_measurable W hWm,(mid_shifted_sum_integrable (μ:=μ) W hWm (mul_nonneg hG hR) hb).1,(mid_shifted_sum_integrable (μ:=μ) W hWm (mul_nonneg hG hR) hb).2⟩

end RieszChaos.ProofsB
