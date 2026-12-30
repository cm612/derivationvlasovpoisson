module

public import RieszChaos.Loss.PathLossGaussianSupport
public import RieszChaos.Information.FixedDefs

/-! # The actual likelihood event is measurable in the initial parameter -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 1200000 in
theorem infoGram_joint_fixed_event {Ω : Type*} [MeasurableSpace Ω] {α : ℝ} {N : ℕ}
    {S : ℝ→Config N→Config N} (hS : IsRieszParticleFlow α S) (choice : FixedQChoice)
    (f : Ω→ℝ→Phase→ℝ) (t b : ℝ)
    (h0 : Measurable (fun q : Ω×Phase=>f q.1 0 q.2))
    (ht : Measurable (fun q : Ω×Phase=>f q.1 t q.2))
    (hpos0 : ∀ p z,0≤f p 0 z) (hpost : ∀ p z,0<f p t z) :
    Measurable (fun p=>fixedEventProbability N choice S (f p) t b) := by
  let F (p : Ω×Config N) := jointDensity S (f p.1 0) t p.2
  let Q (p : Ω×Config N) := productDensity (fixedQ choice (f p.1) N t) p.2
  let L (p : Ω×Config N) := Real.log (F p/Q p)
  let lam := (volume : Measure (Config N))
  letI : SigmaFinite lam := sigmaFinite_volume_config N
  have hq : Measurable (fun q : Ω×Phase=>fixedQ choice (f q.1) N t q.2) := by
    cases choice
    · exact ht
    · exact (ht.const_mul _).add ((fixedW_measurable.comp measurable_snd).const_mul _)
  have hqp (p : Ω) (z : Phase) : 0<fixedQ choice (f p) N t z := by
    cases choice with
    | pure => exact hpost p z
    | mixture =>
      by_cases hn : N=0
      · subst N
        simpa only [fixedQ_mixture_zero] using hpost p z
      · have hNp : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero hn
        rw [fixedQ_mixture]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (one_sub_inv_nat_nonneg N) (hpost p z).le)
          (mul_pos (inv_pos.mpr hNp) (fixedW_pos z))
  have hF : Measurable F := by
    unfold F jointDensity
    exact Finset.measurable_prod _ fun j _=>h0.comp (measurable_fst.prodMk
      ((measurable_pi_apply j).comp ((hS.measurable (-t)).comp measurable_snd)))
  have hQ : Measurable Q := by
    unfold Q productDensity
    exact Finset.measurable_prod _ fun j _=>hq.comp
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have hL : Measurable L := (hF.div hQ).log
  let B := {p : Ω×Config N | L p≤b}
  have hB : MeasurableSet B := measurableSet_le hL measurable_const
  let D := B.indicator (fun p=>ENNReal.ofReal (F p))
  have hD : Measurable D := hF.ennreal_ofReal.indicator hB
  suffices he : (fun p=>fixedEventProbability N choice S (f p) t b) =
      fun p=>(∫⁻ z,D (p,z) ∂lam).toReal by
    rw [he]
    exact hD.lintegral_prod_right'.ennreal_toReal
  funext p
  have hF₀ : Measurable (f p 0) := h0.comp (measurable_const.prodMk measurable_id)
  have hQ₀ : Measurable (fixedQ choice (f p) N t) := hq.comp (measurable_const.prodMk measurable_id)
  have hFm : Measurable (fun Z=>F (p,Z)) := hF.comp (measurable_const.prodMk measurable_id)
  have hQm : Measurable (fun Z=>Q (p,Z)) := hQ.comp (measurable_const.prodMk measurable_id)
  have hQr : ∀ Z,0<Q (p,Z) := fun Z=>Finset.prod_pos (fun j _=>hqp p (Z j))
  have hFr : ∀ Z,0≤F (p,Z) := fun Z=>Finset.prod_nonneg (fun j _=>hpos0 p _)
  let μ := particleLaw S (f p 0) t
  let ν := fixedReferenceLaw choice (f p) N t
  have hμ : μ=lam.withDensity (fun Z=>ENNReal.ofReal (F (p,Z))) :=
    particleLaw_eq_withDensity_jointDensity_of_flow hS hF₀ (hpos0 p) t
  have hν : ν=lam.withDensity (fun Z=>ENNReal.ofReal (Q (p,Z))) :=
    initialProductLaw_eq_withDensity_productDensity hQ₀ (fun z=>(hqp p z).le)
  have hac : μ ≪ ν := by
    rw [hμ,hν]
    exact (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous'
      hQm.ennreal_ofReal.aemeasurable (ae_of_all _ fun Z=>(ENNReal.ofReal_pos.mpr (hQr Z)).ne'))
  have hA := fixedLogLikelihood_ae_eq_densityRatioLog N choice S (f p) t hμ hν hFm hQm hFr (ae_of_all _ hQr)
  have hAE : {Z | fixedLogLikelihood N choice S (f p) t Z≤b} =ᵐ[μ] {Z | L (p,Z)≤b} := by
    filter_upwards [hac.ae_eq hA] with z hz
    change fixedLogLikelihood N choice S (f p) t z≤b ↔ L (p,z)≤b
    rw [hz]
    rfl
  have hs : MeasurableSet {Z | L (p,Z)≤b} :=
    measurableSet_le (hL.comp (measurable_const.prodMk measurable_id)) measurable_const
  unfold fixedEventProbability
  change (μ {Z | fixedLogLikelihood N choice S (f p) t Z≤b}).toReal=_
  rw [measure_congr hAE,hμ,withDensity_apply _ hs,←lintegral_indicator hs]
  congr 2

end RieszChaos.ProofsB
