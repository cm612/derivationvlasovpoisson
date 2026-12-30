module
public import RieszChaos.ProofsB.Mid.MidMarkedTripleLaw
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Finset
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
/-- Integrate the shifted g row in j first, with i,k frozen, then
the impulse derivative (with or without the mutual force) in k.
For the j-force use the weighted g row in the same place. -/
theorem mid_N8_marked_coefficient {X I : Type} [MeasurableSpace X] [Fintype I]
    {μ : Measure X} [IsProbabilityMeasure μ] (i j k : I)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (G : X→X→X→ℝ≥0∞) (Q : X→X→ℝ≥0∞)
    (hGm : Measurable (fun q : X×X×X=>G q.1 q.2.1 q.2.2))
    (hQm : Measurable (Function.uncurry Q))
    (D R : ℝ≥0∞)
    (hG : ∀ i k,∫⁻ j,G i j k ∂μ≤D)
    (hQ : ∀ i,∫⁻ k,Q i k ∂μ≤R) :
    (∫⁻ y : I→X,G (y i) (y j) (y k)*Q (y i) (y k) ∂(Measure.pi fun _ : I=>μ))≤D*R := by
  let F (q : X×X×X) := G q.1 q.2.2 q.2.1*Q q.1 q.2.1
  have hmap : Measurable (fun q : X×X×X=>(q.1,q.2.2,q.2.1)) := measurable_fst.prodMk (measurable_snd.snd.prodMk measurable_snd.fst)
  have hFm : Measurable F := (hGm.comp hmap).mul (hQm.comp (measurable_fst.prodMk measurable_snd.fst))
  have he := mid_marked_triple_law (μ:=μ) i k j hik hij hjk.symm F hFm
  change (∫⁻ y : I→X,G (y i) (y j) (y k)*Q (y i) (y k) ∂(Measure.pi fun _ : I=>μ))=∫⁻ q,F q ∂(μ.prod (μ.prod μ)) at he
  rw [he,lintegral_prod _ hFm.aemeasurable]
  have hp (a : X) : ∫⁻ q : X×X,F (a,q) ∂(μ.prod μ)≤D*R := by
    have hm : Measurable (fun q : X×X=>F (a,q)) := hFm.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hm.aemeasurable]
    have hj' (b : X) : ∫⁻ z,F (a,b,z) ∂μ≤D*Q a b := by
      change (∫⁻ z,G a z b*Q a b ∂μ)≤_
      have hm' : Measurable (fun z=>G a z b) := hGm.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
      rw [lintegral_mul_const _ hm']
      exact mul_le_mul_of_nonneg_right (hG a b) bot_le
    refine (lintegral_mono hj').trans ?_
    have hq : Measurable (Q a) := hQm.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_const_mul _ hq]
    exact mul_le_mul_of_nonneg_left (hQ a) bot_le
  exact (lintegral_mono hp).trans_eq (by simp)
end RieszChaos.ProofsB
