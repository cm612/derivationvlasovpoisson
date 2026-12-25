module
public import RieszChaos.ProofsB.Mid.MidMutualOuterFacts
public import RieszChaos.Proofs.RegKernel1
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
/-- The actual soft outer cut K^B. Its transition region remains
part of the outer force, and the common velocity shift leaves it
exactly invariant. -/
theorem mid_mutual_soft_outer_facts {α B d : ℝ} {χ : ℝ→ℝ} (hχ : SmoothCutoff χ)
    (hα : 1<α) (hB : 0<B) (hB1 : B≤1) (hdα : α≤2-d) :
    let U (i k : Phase) := regularisedKernel α χ B (position i-position k)
    Measurable (Function.uncurry U) ∧
    (∀ i k,‖U i k‖≤B^(-2+d)) ∧
    (∀ i k,‖U i k‖≤‖rieszKernel α (position i-position k)‖) ∧
    (∀ i k,‖U i k‖=‖U k i‖) ∧
    (∀ (i k : Phase) (a b : Pos), U (i.1,i.2+a) (k.1,k.2+b)=U i k) := by
  intro U
  have hUm : Measurable (Function.uncurry U) := (rk_regKernel_contDiff hα hχ hB).continuous.measurable.comp
    (measurable_fst.fst.sub measurable_snd.fst)
  have hdom (x : Pos) : ‖regularisedKernel α χ B x‖≤‖rieszKernel α x‖ := by
    rw [regularisedKernel_of_pos hB,norm_smul,Real.norm_eq_abs]
    have hv := hχ.mem_Icc (show 0≤‖x‖/B by positivity)
    rw [abs_of_nonneg (by linarith [hv.2])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hv.1])
  refine ⟨hUm,?_,fun i k=>hdom _,?_,fun _ _ _ _=>rfl⟩
  · intro i k
    unfold U
    let x := position i-position k
    change ‖regularisedKernel α χ B x‖≤_
    by_cases hx : ‖x‖≤B
    · rw [rk_regKernel_eq_zero_of_norm_le hχ hB hx,norm_zero]
      positivity
    · have hxB : B<‖x‖ := lt_of_not_ge hx
      refine (hdom x).trans ?_
      rw [norm_rieszKernel α (norm_pos_iff.mp (hB.trans hxB))]
      exact (Real.rpow_le_rpow_of_nonpos hB hxB.le (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_ge hB hB1 (by linarith))
  · intro i k
    unfold U
    rw [show position i-position k=-(position k-position i) by abel]
    rw [regularisedKernel_of_pos hB,regularisedKernel_of_pos hB,norm_smul,norm_smul,norm_neg,rieszKernel_neg,norm_neg]
end RieszChaos.ProofsB
