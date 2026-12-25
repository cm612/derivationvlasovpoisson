module

public import RieszChaos.ProofsB.Dense.SupportedPositiveBlocks

/-! # Extract almost-sure affinity decay from the supported parameter law -/

@[expose] public section
namespace RieszChaos.ProofsB
open Filter Set MeasureTheory
open scoped ENNReal Topology

set_option maxHeartbeats 650000 in
/-- The measured use of the local posterior blocks is exact. No
measurability of the supplied family beyond its supported observation
domain, or likelihood-event measurability, is presumed. -/
theorem dense_supported_block_selection {A T : ℝ} {k : ℕ→ℕ} {r : ℕ→ℝ} {D : Set ℝ}
    {X : CbSmoothProfile→FixedDatumRaw} {c C : ℝ} (hc : 0<c) (hC : 0<C)
    (hA : 0≤A) (hT : 0≤T) (hD : D⊆Ioc (0:ℝ) T) (hDc : D.Countable)
    (hx : ∀ u∈profileOA (A+1),IsSmoothFixedDatum T (X u))
    (hi : ∀ u∈profileOA (A+1),fixedDatumInitial (X u)=normalizedExpDensity u)
    (U : DenseCommonFrameBounds (A+1) T X)
    (h : ∀ u∈profileOA A,∀ V₀,IsOpen V₀ → (0:CbSmoothProfile)∈V₀ →
      Nonempty (DenseSupportedPositiveBlocks A T k r D X u V₀ c C)) :
    DenseLocalScaledDecay A T k r D (denseCanonicalDatum ∘ X) := by
  intro u hu V₀ hO h0
  obtain ⟨B⟩ := h u hu V₀ hO h0
  letI (l : ℕ) : IsProbabilityMeasure (uniformParameterMeasure (B.a l) (B.ell l)) :=
    isProbabilityMeasure_uniformParameterMeasure (B.ha l)
  let μ := Measure.infinitePi fun l=>uniformParameterMeasure (B.a l) (B.ell l)
  let ν := μ.map B.perturb
  letI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (μ:=μ) B.hPerturb.measurable.aemeasurable).2 inferInstance
  have hP : MeasurePreserving B.perturb μ ν := ⟨B.hPerturb.measurable,rfl⟩
  have hν : ∀ᵐ v ∂ν,v∈B.V :=
    (ae_map_iff B.hPerturb.measurable.aemeasurable B.hVopen.measurableSet).2
      (Filter.Eventually.of_forall B.support)
  let Y := denseCanonicalDatum ∘ X
  let J (choice : FixedQChoice) (j : ℕ) (p : CbSmoothProfile×ℝ) :=
    ENNReal.ofReal (Real.exp ((j:ℝ)*r (B.s j))*denseProfileAffinity k Y (u+p.1) (B.s j) choice p.2)
  let I := Ioc (0:ℝ) T
  have hmeas (choice : FixedQChoice) (j : ℕ) :
      Measurable (fun p : B.V×I=>J choice j (p.1,p.2)) := by
    let L (v : B.V) : profileOA (A+1) := ⟨u+v,B.huV v v.2⟩
    have hL : Continuous L := (continuous_const.add continuous_subtype_val).subtype_mk _
    let i (t : I) : fixedTimeInterval T := ⟨t,Ioc_subset_Icc_self t.2⟩
    have hi' : Continuous i := continuous_subtype_val.subtype_mk _
    have HA := dense_joint_profile_affinity (show 0≤A+1 by linarith) hT hx hi U
      (B.s j) (k (B.s j)) choice
    exact ((HA.comp ((hL.measurable.comp measurable_fst).prodMk
      (hi'.measurable.comp measurable_snd))).const_mul _).ennreal_ofReal
  have hsum (t : ℝ) (ht : t∈I) (choice : FixedQChoice) :
      (∑' j,∫⁻ v,J choice j (v,t) ∂ν)≠⊤ := by
    have hmap (j : ℕ) :
        (∫⁻ v,J choice j (v,t) ∂ν) = ∫⁻ p,J choice j (B.perturb p,t) ∂μ := by
      let t' : I := ⟨t,ht⟩
      have hv : Measurable (fun v : B.V=>J choice j (v,t)) := by
        change Measurable ((fun p : B.V×I=>J choice j (p.1,p.2)) ∘
          (fun v : B.V=>(v,t')))
        exact (hmeas choice j).comp (measurable_id.prodMk measurable_const)
      have ha : AEMeasurable (fun v=>J choice j (v,t)) (ν.restrict B.V) :=
        aemeasurable_restrict_of_measurable_subtype B.hVopen.measurableSet hv
      have he : ν.restrict B.V=ν := Measure.restrict_eq_self_of_ae_mem hν
      rw [he] at ha
      exact (hP.lintegral_comp' (f:=fun v=>J choice j (v,t)) ha).symm
    simp_rw [hmap]
    exact dense_supported_positive_summable hc hC hA hT hD hx hi U B (Or.inr ht) choice
  have HD (choice : FixedQChoice) := dense_fubini_on_support ν B.hVopen.measurableSet hν
    (J choice) (hmeas choice) (fun t ht=>hsum t ht choice)
  have hD₀ : ∀ᵐ v ∂ν,∀ t : D,∀ choice : FixedQChoice,
      Tendsto (fun j=>J choice j (v,t.1)) atTop (𝓝 0) := by
    letI : Countable D := hDc.to_subtype
    exact ae_all_iff.mpr fun t=>ae_all_iff.mpr fun c=>(HD c).1 t (hD t.2)
  have hTime := ae_all_iff.mpr (fun c=>(HD c).2)
  have realify (v : CbSmoothProfile) (t : ℝ) (c : FixedQChoice)
      (H : Tendsto (fun j=>J c j (v,t)) atTop (𝓝 0)) :
      Tendsto (fun j : ℕ=>Real.exp ((j:ℝ)*r (B.s j))*
        denseProfileAffinity k Y (u+v) (B.s j) c t) atTop (𝓝 0) := by
    have H' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp H
    simpa [Function.comp_def,J,ENNReal.toReal_ofReal,
      mul_nonneg (Real.exp_nonneg _) (dense_profile_affinity_nonneg _ _ _ _ _ _)] using H'
  refine ⟨B.V,ν,B.s,B.hVopen,B.hVzero,B.hVsub,B.huV,inferInstance,hν,B.hs,?_⟩
  filter_upwards [hD₀,hTime] with v hv htv
  refine ⟨fun t ht c=>realify v t c (hv ⟨t,ht⟩ c),?_⟩
  filter_upwards [ae_all_iff.mpr htv] with t ht c
  exact realify v t c (ht c)

end RieszChaos.ProofsB
