module
public import RieszChaos.ProofsB.InfoData.VariantFlowPush

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff
open scoped NNReal

/-- Actual characteristic maps have measurable inverses and a uniform
short-strip Lipschitz constant in both directions. -/
theorem w1_variant_flow_embedding {E : ℝ→Pos→Pos} {Φ : ℝ→ℝ→Phase→Phase}
    {K : NNReal} (hEc : Continuous (fun p : ℝ×Pos=>E p.1 p.2))
    (hLip : ∀ t,LipschitzWith K (E t))
    (hΦ : IsTimeDepFlow (CoulombCutoff.vlasovField E) Φ) :
    (∀ t,MeasurableEmbedding (Φ t 0)) ∧
    ∀ T : ℝ,0≤T→∀ t∈fixedTimeInterval T,∀ z w,
      dist (Φ t 0 z) (Φ t 0 w)≤Real.exp ((1+(K:ℝ))*T)*dist z w := by
  have hFc : Continuous (Function.uncurry (CoulombCutoff.vlasovField E)) := by
    unfold Function.uncurry CoulombCutoff.vlasovField
    exact continuous_snd.snd.prodMk (hEc.comp (continuous_fst.prodMk continuous_snd.fst))
  have hLF := lipschitzWith_vlasovField hLip
  have H (s t : ℝ) : LipschitzWith (Real.exp ((1+(K:ℝ))*|s-t|)).toNNReal (Φ s t) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    rw [Real.coe_toNNReal _ (Real.exp_nonneg _),dist_eq_norm,dist_eq_norm]
    have H' := timedepFlow_lipschitz_in_initial hLF hΦ s t z w
    apply H'.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    push_cast
    exact max_le (le_add_of_nonneg_right (show (0:ℝ)≤K from K.2)) (le_add_of_nonneg_left (by norm_num))
  refine ⟨?_,?_⟩
  · intro t
    have hl (z : Phase) : Φ 0 t (Φ t 0 z)=z := by
      rw [←timedepFlow_comp hFc hLF hΦ 0 t 0 z,hΦ.self]
    have hr (z : Phase) : Φ t 0 (Φ 0 t z)=z := by
      rw [←timedepFlow_comp hFc hLF hΦ t 0 t z,hΦ.self]
    have hrange : Set.range (Φ t 0)=Set.univ := Set.eq_univ_of_forall fun z=>⟨Φ 0 t z,hr z⟩
    exact MeasurableEmbedding.of_measurable_inverse (H t 0).continuous.measurable
      (by rw [hrange]; exact MeasurableSet.univ) (H 0 t).continuous.measurable hl
  · intro T hT t ht z w
    have hh := (H t 0).dist_le_mul z w
    rw [Real.coe_toNNReal _ (Real.exp_nonneg _),sub_zero,abs_of_nonneg ht.1] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))) dist_nonneg)

end RieszChaos.ProofsB
