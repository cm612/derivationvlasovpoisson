module

public import RieszChaos.ProofsB.Dense.DiagonalTransport
public import Mathlib.MeasureTheory.Group.Prod

/-! # Lebesgue coordinates based at one physical state in the pair -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

/-- The displacement variables are obtained by a measure-preserving shear.
The first position and velocity are kept, the second position is free,
and only the relative velocity is restricted. -/
theorem dense_diagonal_relative {X V W : Set Pos}
    (hX : MeasurableSet X) (hV : MeasurableSet V) (hW : MeasurableSet W)
    {G : Phase × Phase → ℝ≥0∞} (hG : Measurable G) :
    let S : Set (Phase×Phase) := {p | p.1.1∈X ∧ p.1.2∈V ∧ p.2.2-p.1.2∈W}
    (∫⁻ p in S,G p ∂(volume : Measure (Phase×Phase))) =
      ∫⁻ y in X,∫⁻ v in V,∫⁻ w in W,∫⁻ z : Pos,G ((y,v),(y+z,v+w)) := by
  let S : Set (Phase×Phase) := {p | p.1.1∈X ∧ p.1.2∈V ∧ p.2.2-p.1.2∈W}
  have hS : MeasurableSet S := (hX.preimage (measurable_fst.comp measurable_fst)).inter
    ((hV.preimage (measurable_snd.comp measurable_fst)).inter
    (hW.preimage ((measurable_snd.comp measurable_snd).sub (measurable_snd.comp measurable_fst))))
  let shear (p : Phase × Phase) : Phase × Phase := (p.1,p.1+p.2)
  have hmp : MeasurePreserving shear (volume : Measure (Phase×Phase)) volume := by
    rw [Measure.volume_eq_prod]
    exact measurePreserving_prod_add _ _
  have he : shear ⁻¹' S = (X×ˢV)×ˢ(univ×ˢW) := by
    ext p
    change (_∈X ∧ _∈V ∧ p.1.2+p.2.2-p.1.2∈W) ↔ _
    simp [shear,add_sub_cancel_left,and_assoc]
  have hg : Measurable (fun a=>G (shear a)) := hG.comp hmp.measurable
  have hw (p : Phase) :
      Measurable (fun q : Pos×Pos => G (shear (p,(q.2,q.1)))) :=
    hg.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))
  change (∫⁻ p in S,G p) = _
  rw [← hmp.setLIntegral_comp_preimage hS hG,he,Measure.volume_eq_prod,← Measure.prod_restrict,
    lintegral_prod _ hg.aemeasurable,Measure.volume_eq_prod,← Measure.prod_restrict]
  rw [lintegral_prod _ hg.lintegral_prod_right.aemeasurable]
  apply lintegral_congr
  intro y
  apply lintegral_congr
  intro v
  rw [← Measure.prod_restrict,Measure.restrict_univ]
  have hslice : Measurable (fun q : Phase=>G (shear ((y,v),q))) :=
    hg.comp (measurable_const.prodMk measurable_id)
  rw [← (Measure.measurePreserving_swap (μ := (volume : Measure Pos).restrict W)
    (ν := (volume : Measure Pos))).lintegral_comp hslice]
  change (∫⁻ q : Pos×Pos,G (shear ((y,v),(q.2,q.1))) ∂
    (((volume : Measure Pos).restrict W).prod volume)) =
    ∫⁻ w in W,∫⁻ z : Pos,G (shear ((y,v),(z,w)))
  exact lintegral_prod _ (hw (y,v)).aemeasurable

end RieszChaos.ProofsB
