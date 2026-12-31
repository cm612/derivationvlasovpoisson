module
public import RieszChaos.ProofsB.Mid.MidN8ConditionalComplement
public import RieszChaos.ProofsB.Cut.MixDAForce
public import RieszChaos.ProofsB.Cut.SwcMixField
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory Set Finset
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000 in
/-- Conditional N8 bound for the actual centered Riesz discrepancy
at any measurable center depending on the frozen marks, including
the source i or k in D'A. -/
theorem cut_DA_conditional_force (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {d : ℝ} (hd : 0 ≤ d) (hdhalf : d < 1/2) (hαd : D.α ≤ 2-d) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈Icc 0 D.T,∀ N : ℕ,0<N→∀ S : Finset (Fin N),
    ∀ x : (↥S→Phase)→Pos,Measurable x→∀ F : (↥S→Phase)→ℝ≥0∞,Measurable F→
    let μ := vlasovMeasure (D.F N) s
    let A (y : ↥S→Phase) (z : Phase) := rieszKernel D.α (x y-position z)-∫ w,rieszKernel D.α (x y-position w) ∂μ
    (∫⁻ Z : Config N,F (fun i : ↥S=>Z i)*ENNReal.ofReal ‖(N:ℝ)⁻¹•∑ k∈Finset.univ \ S,A (fun i : ↥S=>Z i) (Z k)‖
      ∂(Measure.pi fun _ : Fin N=>μ)) ≤
      ENNReal.ofReal (C*(N:ℝ)^(-(1+d)/3))*(∫⁻ y,F y ∂(Measure.pi fun _ : ↥S=>μ)) := by
  obtain ⟨C,hC,H⟩ := cut_DA_force_centered D hm hd hdhalf hαd
  obtain ⟨K,hK,HK⟩ := cut_swc_mix_kernel_row D hm
  refine ⟨C,hC,?_⟩
  intro s hs N hN S x hxm F hFm μ A
  haveI : IsProbabilityMeasure μ := D.prob N hN s (profileTimeInterval_subset hs)
  let J (q : (↥S→Phase)×Phase) := rieszKernel D.α (x q.1-position q.2)
  have hJm : Measurable J := (pr_rieszKernel_measurable D.α).comp ((hxm.comp measurable_fst).sub measurable_snd.fst)
  have hmean : Measurable (fun y=>∫ z,J (y,z) ∂μ) := hJm.stronglyMeasurable.integral_prod_right'.measurable
  have hAm : Measurable (Function.uncurry A) := hJm.sub (hmean.comp measurable_fst)
  have hAi (y : ↥S→Phase) : Integrable (A y) μ := by
    have hm : Measurable (fun z=>J (y,z)) := hJm.comp (measurable_const.prodMk measurable_id)
    have hi : Integrable (fun z=>J (y,z)) μ := by
      refine ⟨hm.aestronglyMeasurable,?_⟩
      unfold HasFiniteIntegral
      simp_rw [←ofReal_norm]
      exact (HK N hN s hs (x y)).trans_lt ENNReal.ofReal_lt_top
    exact hi.sub (integrable_const _)
  exact mid_N8_conditional_complement S A F hAm hFm (by positivity) hAi (fun y=>H N hN s hs (x y) (Finset.univ \ S))
end RieszChaos.ProofsB
