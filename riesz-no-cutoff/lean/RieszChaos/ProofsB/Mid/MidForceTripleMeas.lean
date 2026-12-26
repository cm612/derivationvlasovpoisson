module
public import RieszChaos.ProofsB.Mid.MidTripleBounded
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
/-- Normalized scalar evaluation of a two-mark derivative and
two-mark force in the three-label sum is measurable. -/
theorem mid_force_triple_measurable {N : ℕ} (g : Phase→Phase→(Pos→L[ℝ]ℝ)) (U : Phase→Phase→Pos)
    (hgm : Measurable (Function.uncurry g)) (hUm : Measurable (Function.uncurry U)) :
    Measurable (fun X : Config N=>((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>g (X i) (X j) (U (X i) (X k)))) := by
  have hV (i j k : Fin N) : Measurable (fun X : Config N=>g (X i) (X j) (U (X i) (X k))) := by
    have h1 : Measurable (fun X : Config N=>g (X i) (X j)) := by
      change Measurable (Function.uncurry g ∘ (fun X : Config N=>(X i,X j)))
      exact hgm.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    have h2 : Measurable (fun X : Config N=>U (X i) (X k)) := by
      change Measurable (Function.uncurry U ∘ (fun X : Config N=>(X i,X k)))
      exact hUm.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k))
    exact (continuous_fst.clm_apply continuous_snd).measurable.comp (h1.prodMk h2)
  unfold midTripleSum
  exact measurable_const.mul (Finset.measurable_sum _ (fun i _=>Finset.measurable_sum _ (fun j _=>Finset.measurable_sum _ (fun k _=>by split_ifs; exact hV i j k; exact measurable_const))))
/-- Square integrability for a bounded two-mark derivative and
bounded two-mark force. This bound is only for legitimacy. -/
theorem mid_force_triple_integrable {N : ℕ} {μ : Measure (Config N)} [IsFiniteMeasure μ]
    (g : Phase→Phase→(Pos→L[ℝ]ℝ)) (U : Phase→Phase→Pos)
    (hgm : Measurable (Function.uncurry g)) (hUm : Measurable (Function.uncurry U))
    {G R : ℝ} (hG : 0 ≤ G) (hR : 0 ≤ R) (hg : ∀ i j,‖g i j‖ ≤ G) (hU : ∀ i k,‖U i k‖ ≤ R) :
    let V := fun X : Config N=>((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>g (X i) (X j) (U (X i) (X k)))
    Integrable V μ ∧ Integrable (fun X=>V X^2) μ := by
  intro V
  have hVm (i j k : Fin N) : Measurable (fun X : Config N=>g (X i) (X j) (U (X i) (X k))) := by
    have h1 : Measurable (fun X : Config N=>g (X i) (X j)) := by
      change Measurable (Function.uncurry g ∘ (fun X : Config N=>(X i,X j)))
      exact hgm.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    have h2 : Measurable (fun X : Config N=>U (X i) (X k)) := by
      change Measurable (Function.uncurry U ∘ (fun X : Config N=>(X i,X k)))
      exact hUm.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k))
    exact (continuous_fst.clm_apply continuous_snd).measurable.comp (h1.prodMk h2)
  have hVb (i j k : Fin N) (X : Config N) : |g (X i) (X j) (U (X i) (X k))| ≤ G*R := by
    exact ((g (X i) (X j)).le_opNorm _).trans (mul_le_mul (hg _ _) (hU _ _) (norm_nonneg _) hG)
  exact (mid_triple_bounded (μ:=μ) (fun i j k X=>g (X i) (X j) (U (X i) (X k))) hVm (mul_nonneg hG hR) hVb _).2.2
end RieszChaos.ProofsB
