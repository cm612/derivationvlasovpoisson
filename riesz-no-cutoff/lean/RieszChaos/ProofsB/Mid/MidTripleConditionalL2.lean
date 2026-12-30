module
public import RieszChaos.ProofsB.Mid.MidFiniteTupleLaw
public import RieszChaos.Proofs.BeTriple
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos.Proofs MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
/-- Conditional second norm at one frozen mark implies the same
second norm in the whole finite iid law, for any three distinct
labels. -/
theorem mid_triple_conditional_l2 {X I : Type} [MeasurableSpace X] [Fintype I]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (p : Fin 3→I) (hp : Function.Injective p)
    (G : X×X×X→ℝ) (hG : Measurable G) {B R : ℝ}
    (hB : 0≤B) (hGb : ∀ q,|G q|≤B)
    (hrow : ∀ x,∫ q : X×X,G (x,q.1,q.2)^2 ∂(μ.prod μ)≤R^2) :
    (∫ z : I→X,G (z (p 0),z (p 1),z (p 2))^2 ∂(Measure.pi fun _ : I=>μ))≤R^2 := by
  let G₂ (q : X×X×X) := G q^2
  have hG₂ : Measurable G₂ := hG.pow_const 2
  have hm : Measurable (fun z : I→X=>fun a : Fin 3=>z (p a)) := measurable_pi_iff.mpr (fun a=>measurable_pi_apply (p a))
  have ht : Measurable (fun y : Fin 3→X=>(y 0,y 1,y 2)) :=
    (measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
  have hG3 : Measurable (fun a : Fin 3→X=>G₂ (a 0,a 1,a 2)) := hG₂.comp ht
  have hEq : (∫ z : I→X,G (z (p 0),z (p 1),z (p 2))^2 ∂(Measure.pi fun _ : I=>μ))=
      ∫ q,G₂ q ∂(μ.prod (μ.prod μ)) := by
    rw [←be_map_triple (μ:=μ),integral_map ht.aemeasurable hG₂.aestronglyMeasurable,
      ←mid_map_finite_tuple (μ:=μ) hp,integral_map hm.aemeasurable hG3.aestronglyMeasurable]
  rw [hEq]
  have hI : Integrable G₂ (μ.prod (μ.prod μ)) := (integrable_const (B^2)).mono' hG₂.aestronglyMeasurable
    (ae_of_all _ fun q=>by unfold G₂; rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hGb q) 2)
  rw [integral_prod _ hI]
  exact (integral_mono hI.integral_prod_left (integrable_const _) hrow).trans_eq (by simp)
end RieszChaos.ProofsB
