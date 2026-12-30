module

public import RieszChaos.ProofsB.ECM1SoftOps
public import RieszChaos.ProofsB.M3SoftCentring

/-! # Push forward the exact short-time phase density to its spatial marginal -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory
open scoped ENNReal

/-- Nonnegative test integrals in position are exactly the integrals
against the true spatial density, with no moment or cutoff hypothesis. -/
theorem infoGram_short_spatial_lintegral {T t : ℝ} {f : ℝ→Phase→ℝ}
    (hf : SoftProfileCoulomb T f) (ht : t∈softTimeInterval T)
    (G : Pos→ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ p : Phase,G p.1 ∂(vlasovMeasure f t)) =
      ∫⁻ x : Pos,G x*ENNReal.ofReal (spatialDensity f t x) := by
  have hm := ecm1_density_measurable hf ht
  have hG' : Measurable (fun p : Phase=>G p.1) := hG.comp measurable_fst
  unfold vlasovMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hG']
  have hprod : Measurable (fun p : Phase => G p.1 * ENNReal.ofReal (f t p)) :=
    (hG.comp measurable_fst).mul hm
  have he : (fun p : Phase=>ENNReal.ofReal (f t p)*G p.1) =
      fun p : Phase=>G p.1*ENNReal.ofReal (f t p) := funext fun p=>mul_comm _ _
  change (∫⁻ p : Phase,ENNReal.ofReal (f t p)*G p.1) = _
  rw [he,Measure.volume_eq_prod,lintegral_prod _ hprod.aemeasurable]
  apply lintegral_congr
  intro x
  have hs : Measurable (fun v : Pos=>ENNReal.ofReal (f t (x,v))) :=
    hm.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ v : Pos,G x*ENNReal.ofReal (f t (x,v))) = _
  rw [lintegral_const_mul _ hs,spatialDensity,
    ofReal_integral_eq_lintegral_ofReal (hf.classical.spatialDensity_integrable t ht x)]
  exact Filter.Eventually.of_forall fun v=>(SoftProfileCoulomb.positive_at hf ht (x,v)).le

end RieszChaos.ProofsB
