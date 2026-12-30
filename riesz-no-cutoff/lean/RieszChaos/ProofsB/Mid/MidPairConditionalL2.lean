module
public import RieszChaos.ProofsB.Mid.MidFiniteTupleLaw
public import RieszChaos.Proofs.BeMomentsPair
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos.Proofs MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
/-- One frozen mark and one remaining mark in the actual finite
product law. -/
theorem mid_pair_conditional_l2 {X I : Type} [MeasurableSpace X] [Fintype I]
    {μ : Measure X} [IsProbabilityMeasure μ]
    (p : Fin 2→I) (hp : Function.Injective p)
    (G : X×X→ℝ) (hG : Measurable G) {B R : ℝ}
    (hB : 0≤B) (hGb : ∀ q,|G q|≤B)
    (hrow : ∀ x,∫ y,G (x,y)^2 ∂μ≤R^2) :
    (∫ z : I→X,G (z (p 0),z (p 1))^2 ∂(Measure.pi fun _ : I=>μ))≤R^2 := by
  let G₂ (q : X×X) := G q^2
  have hG₂ : Measurable G₂ := hG.pow_const 2
  have hm : Measurable (fun z : I→X=>fun a : Fin 2=>z (p a)) := measurable_pi_iff.mpr (fun a=>measurable_pi_apply (p a))
  have ht : Measurable (fun y : Fin 2→X=>(y 0,y 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hG2 : Measurable (fun a : Fin 2→X=>G₂ (a 0,a 1)) := hG₂.comp ht
  have hmap : Measure.map (fun y : Fin 2→X=>(y 0,y 1)) (Measure.pi fun _ : Fin 2=>μ)=μ.prod μ :=
    (measurePreserving_piFinTwo (fun _ : Fin 2=>μ)).map_eq
  have hEq : (∫ z : I→X,G (z (p 0),z (p 1))^2 ∂(Measure.pi fun _ : I=>μ))=
      ∫ q,G₂ q ∂(μ.prod μ) := by
    rw [←hmap,integral_map ht.aemeasurable hG₂.aestronglyMeasurable,
      ←mid_map_finite_tuple (μ:=μ) hp,integral_map hm.aemeasurable hG2.aestronglyMeasurable]
  rw [hEq]
  have hI : Integrable G₂ (μ.prod μ) := (integrable_const (B^2)).mono' hG₂.aestronglyMeasurable
    (ae_of_all _ fun q=>by unfold G₂; rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hGb q) 2)
  rw [integral_prod _ hI]
  exact (integral_mono hI.integral_prod_left (integrable_const _) hrow).trans_eq (by simp)
end RieszChaos.ProofsB
