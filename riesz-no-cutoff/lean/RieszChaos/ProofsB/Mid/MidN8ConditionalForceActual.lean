module
public import RieszChaos.ProofsB.Mid.MidN8ConditionalComplement
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory Set Finset
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
/-- Conditional N8 bound for the actual centered Riesz discrepancy
at any measurable center depending on the frozen marks, including
the source i or k in D'A. -/
theorem mid_N8_conditional_force_actual {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : 1<α) (hd : 0≤d) (hdhalf : d<1/2) (hαd : α≤2-d)
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈profileTimeInterval T,∀ N : ℕ,0<N→∀ S : Finset (Fin N),
    ∀ x : (↥S→Phase)→Pos,Measurable x→∀ F : (↥S→Phase)→ℝ≥0∞,Measurable F→
    let μ := vlasovMeasure f s
    let A (y : ↥S→Phase) (z : Phase) := rieszKernel α (x y-position z)-∫ w,rieszKernel α (x y-position w) ∂μ
    (∫⁻ Z : Config N,F (fun i : ↥S=>Z i)*ENNReal.ofReal ‖(N:ℝ)⁻¹•∑ k∈Finset.univ \ S,A (fun i : ↥S=>Z i) (Z k)‖
      ∂(Measure.pi fun _ : Fin N=>μ)) ≤
      ENNReal.ofReal (C*(N:ℝ)^(-(1+d)/3))*(∫⁻ y,F y ∂(Measure.pi fun _ : ↥S=>μ)) := by
  obtain ⟨C,hC,H⟩ := mid_N8_force_actual hα hd hdhalf hαd hb hframe
  obtain ⟨K,hK,HK⟩ := inddb_mu_kernel_unif (show IsRieszExponent α from ⟨hα,by linarith⟩) hb hframe
  refine ⟨C,hC,?_⟩
  intro s hs N hN S x hxm F hFm μ A
  haveI : IsProbabilityMeasure μ := hb.isProbabilityMeasure_vlasovMeasure hframe hs
  let J (q : (↥S→Phase)×Phase) := rieszKernel α (x q.1-position q.2)
  have hJm : Measurable J := (pr_rieszKernel_measurable α).comp ((hxm.comp measurable_fst).sub measurable_snd.fst)
  have hmean : Measurable (fun y=>∫ z,J (y,z) ∂μ) := hJm.stronglyMeasurable.integral_prod_right'.measurable
  have hAm : Measurable (Function.uncurry A) := hJm.sub (hmean.comp measurable_fst)
  have hAi (y : ↥S→Phase) : Integrable (A y) μ := by
    have hm : Measurable (fun z=>J (y,z)) := hJm.comp (measurable_const.prodMk measurable_id)
    have hi : Integrable (fun z=>J (y,z)) μ := by
      refine ⟨hm.aestronglyMeasurable,?_⟩
      unfold HasFiniteIntegral
      simp_rw [←ofReal_norm]
      exact (HK s hs (x y)).trans_lt ENNReal.ofReal_lt_top
    exact hi.sub (integrable_const _)
  exact mid_N8_conditional_complement S A F hAm hFm (by positivity) hAi (fun y=>H s hs (x y) N hN (Finset.univ \ S))
end RieszChaos.ProofsB
