module

public import RieszChaos.ProofsB.Cut.OuterMixTailPair

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory RieszChaos.Proofs

set_option maxHeartbeats 520000 in
theorem cut_outer_tail_pair_average {f : ℝ → Phase → ℝ} {s C B r : ℝ} (N : ℕ)
    [IsProbabilityMeasure (vlasovMeasure f s)] (hC : 0 ≤ C) (hp : 0 < r)
    (K : ℝ → Phase → Phase → ℝ) (J : Phase → Pos)
    (hKm : Measurable (Function.uncurry (K s)))
    (hKc : IsSeparatelyCentredKernel (vlasovMeasure f s) (K s))
    (hB : ∀ z w, |K s z w| ≤ B) (hK : ∀ z w, |K s z w| ≤ ‖J z‖ * (16/r^2))
    (hi : Integrable (fun z => ‖J z‖^2) (vlasovMeasure f s))
    (he : (∫ z, ‖J z‖^2 ∂vlasovMeasure f s) ≤ C*r^10) :
    let Q := pairKernelAverage (N:=N) (bKernel K s)
    Integrable Q (productLaw f s N) ∧ configL1Norm f s Q ≤ 32*Real.sqrt C*r^3 := by
  intro Q
  let μ := vlasovMeasure f s
  let V := fun z w => K s w z
  have hv : Measurable (Function.uncurry V) := hKm.comp (show Measurable (Prod.swap : Phase × Phase → Phase × Phase) from measurable_swap)
  have hc : IsSeparatelyCentredKernel μ V := ⟨hKc.2,hKc.1⟩
  have hrow (z : Phase) : (∫ w, V z w^2 ∂μ) ≤ (32*Real.sqrt C*r^3)^2/4 := by
    have hm' : Measurable (fun w => V z w) := hv.comp (show Measurable (fun w : Phase => (z,w)) from measurable_const.prodMk measurable_id)
    have hz : ∀ w, ‖V z w^2‖ ≤ ‖J w‖^2*(16/r^2)^2 := by
      intro w
      rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs,← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg (V z w)) (hK w z) _
    have hi' := hi.mul_const ((16/r^2)^2)
    refine (integral_mono ((hi').mono' (hm'.pow_const 2).aestronglyMeasurable (ae_of_all _ hz))
      hi' (fun w => (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact hz w))).trans ?_
    rw [integral_mul_const]
    refine (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq ?_
    rw [mul_pow,mul_pow,Real.sq_sqrt hC]
    field_simp
    <;> ring
  have hq := cut_coul_slice_second_to_first (N:=N) (f:=f) (s:=s)
    hv hc (fun z w => hB w z) (by positivity : 0 ≤ 32*Real.sqrt C*r^3) hrow
  have hvk : bKernel (K) s = fun z w => V z w + V w z := by
    funext z w
    exact add_comm _ _
  unfold Q
  rw [hvk]
  exact hq

set_option maxHeartbeats 680000 in
/-- Swap the two marks before applying the centered-pair bound so that
the discarded score is integrated in the row. -/
theorem cut_outer_tail_error (D : CutTrial) (hα : D.α ≤ 2)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (ha' : ∀ N, D.a N = velocityScore (D.F N)) :
    ∃ C ≥ 0, ∀ N, 1 ≤ N → ∀ s ∈ Icc 0 D.T, ∀ a r : ℝ,
      0 < a → a ≤ r → r ≤ 2*a → r ≤ 1 →
      let Q := pairKernelAverage (N:=N) (bKernel (cut_outer_tail_pair D N a r) s)
      Integrable Q (productLaw (D.F N) s N) ∧ configL1Norm (D.F N) s Q ≤ C*r^3 := by
  obtain ⟨C,hC,H⟩ := cut_outer_tail_square D hm ha'
  refine ⟨32*Real.sqrt C,by positivity,?_⟩
  intro N hn s hs a r ha har hra hr Q
  have ht := profileTimeInterval_subset hs
  have hp := ha.trans_le har
  let μ := vlasovMeasure (D.F N) s
  haveI : IsProbabilityMeasure μ := D.prob N hn s ht
  let K := cut_outer_tail_pair D N a r s
  let J := cut_outer_tail_score (r^40) (D.F N) s
  obtain ⟨hKm,hKc,⟨B,hB⟩,hK⟩ := cut_outer_tail_pair_center D hα hm ha' hn ht ha har hra hr
  obtain ⟨hi,he⟩ := H N hn s ht r hp
  exact cut_outer_tail_pair_average N hC hp (cut_outer_tail_pair D N a r) J hKm hKc hB hK hi he

end RieszChaos.ProofsB
