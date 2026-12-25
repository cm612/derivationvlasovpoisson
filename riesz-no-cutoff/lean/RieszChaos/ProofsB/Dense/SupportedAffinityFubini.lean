module

public import RieszChaos.ProofsB.Dense.LocalAffinitySelection

/-! # Fubini only on the actual supported perturbations and times -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter
open scoped ENNReal Topology

/-- Joint measurability is needed only on the support on which the two
variables are tested. Extend the restriction by a measurable zero
representative before applying the existing summability argument. -/
theorem dense_fubini_on_support {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsProbabilityMeasure ν] {V : Set Ω} {T : ℝ} (hV : MeasurableSet V) (hs : ∀ᵐ v ∂ν,v∈V)
    (g : ℕ→Ω×ℝ→ℝ≥0∞)
    (hm : ∀ j,Measurable (fun p : V×Ioc (0:ℝ) T=>g j (p.1,p.2)))
    (h : ∀ t∈Ioc (0:ℝ) T,(∑' j,∫⁻ v,g j (v,t) ∂ν)≠⊤) :
    (∀ t∈Ioc (0:ℝ) T,∀ᵐ v ∂ν,Tendsto (fun j=>g j (v,t)) atTop (𝓝 0)) ∧
      ∀ᵐ v ∂ν,∀ᵐ t ∂(volume.restrict (Ioc (0:ℝ) T)),
        Tendsto (fun j=>g j (v,t)) atTop (𝓝 0) := by
  classical
  let e (p : V×Ioc (0:ℝ) T) : Ω×ℝ := (p.1,p.2)
  have he : MeasurableEmbedding e :=
    (MeasurableEmbedding.subtypeVal hV).prodMap
      (MeasurableEmbedding.subtypeVal measurableSet_Ioc)
  have H j := he.exists_measurable_extend (hm j) (fun _=>⟨0⟩)
  choose q hq hqe using H
  have hx (j : ℕ) (v : Ω) (hv : v∈V) (t : ℝ) (ht : t∈Ioc (0:ℝ) T) :
      q j (v,t)=g j (v,t) := congrFun (hqe j) ((⟨v,hv⟩,⟨t,ht⟩) : V×Ioc (0:ℝ) T)
  have hqsum (t : ℝ) (ht : t∈Ioc (0:ℝ) T) :
      (∑' j,∫⁻ v,q j (v,t) ∂ν)≠⊤ := by
    have hqeq (j : ℕ) : (∫⁻ v,q j (v,t) ∂ν) = ∫⁻ v,g j (v,t) ∂ν :=
      lintegral_congr_ae (hs.mono fun v hv=>hx j v hv t ht)
    simp_rw [hqeq]
    exact h t ht
  constructor
  · intro t ht
    have hT := dense_ae_tendsto_of_lintegral_series ν (fun j v=>q j (v,t))
      (fun j=>(hq j).comp (measurable_id.prodMk measurable_const)) (hqsum t ht)
    filter_upwards [hs,hT] with v hv hlim
    simpa only [hx _ v hv t ht] using hlim
  · have hT := dense_fubini_fixed_time_summability ν T q hq hqsum
    filter_upwards [hs,hT] with v hv hlim
    filter_upwards [ae_restrict_mem measurableSet_Ioc,hlim] with t ht hh
    simpa only [hx _ v hv t ht] using hh

end RieszChaos.ProofsB
