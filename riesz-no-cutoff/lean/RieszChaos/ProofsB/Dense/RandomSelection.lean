module

public import RieszChaos.ProofsB.Dense.CategoryClosure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Fubini selects a single random perturbation for almost every time -/

@[expose] public section
namespace RieszChaos
open Set Filter MeasureTheory
open scoped ENNReal Topology

/-- Fixed-time summability is enough: Fubini is applied to the measurable
convergence set, not to a possibly nonsummable series of time integrals. -/
theorem dense_fubini_fixed_time_summability {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (T : ℝ)
    (f : ℕ → Ω × ℝ → ℝ≥0∞) (hm : ∀ j, Measurable (f j))
    (h : ∀ t ∈ Ioc (0:ℝ) T, (∑' j, ∫⁻ ω, f j (ω,t) ∂ν) ≠ ⊤) :
    ∀ᵐ ω ∂ν, ∀ᵐ t ∂(volume.restrict (Ioc (0:ℝ) T)),
      Tendsto (fun j=>f j (ω,t)) atTop (𝓝 0) := by
  have hmeas : MeasurableSet {p : Ω × ℝ | Tendsto (fun j=>f j (p.1,p.2)) atTop (𝓝 0)} :=
    measurableSet_tendsto_fun hm measurable_const
  apply (Measure.ae_ae_comm hmeas).2
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact dense_ae_tendsto_of_lintegral_series ν (fun j ω=> f j (ω,t))
    (fun j=>(hm j).comp (measurable_id.prodMk measurable_const)) (h t ht)

/-- The random perturbation half of cor:dense follows from genuine
fixed-time summability for each reference. This uses a single perturbation
measure and a single sequence of counts for the two references. -/
theorem dense_random_from_marginal_bounds
    (T A : ℝ) (k : ℕ → ℕ) (r : ℕ → ℝ) (D : Set ℝ)
    (X : CbSmoothProfile → FixedDatumRaw) (hD : D.Countable) (hk : ∀ N, k N≤N)
    (hData : ∀ w ∈ profileOA (A+1), IsSmoothFixedDatum T (X w))
    (hCert : ∀ u ∈ profileOA A, ∀ V₀ : Set CbSmoothProfile,
      IsOpen V₀ → (0:CbSmoothProfile)∈V₀ →
      ∃ (V : Set CbSmoothProfile) (ν : Measure CbSmoothProfile) (s : ℕ → ℕ),
        IsOpen V ∧ (0:CbSmoothProfile)∈V ∧ V⊆V₀ ∧
        (∀ v ∈ V, u+v∈profileOA (A+1)) ∧
        IsProbabilityMeasure ν ∧ (∀ᵐ v ∂ν, v∈V) ∧ StrictMono s ∧
        (∀ j choice, Measurable (fun p : CbSmoothProfile × ℝ=>
          ENNReal.ofReal (dense_selected_bad k r X (u+p.1) choice (s j) j p.2))) ∧
        (∀ t ∈ D ∪ Ioc (0:ℝ) T, ∀ choice : FixedQChoice,
          (∑' j, ∫⁻ v, ENNReal.ofReal (dense_selected_bad k r X (u+v) choice (s j) j t) ∂ν) ≠ ⊤)) :
    CorDenseRandomPerturbation T k r D X A := by
  intro u hu V₀ ho hV
  obtain ⟨V,ν,s,hVO,hV0,hVS,hU,hν,hνV,hs,hm,hB⟩ := hCert u hu V₀ ho hV
  letI : IsProbabilityMeasure ν := hν
  letI : Countable D := hD.to_subtype
  let g (choice : FixedQChoice) (j : ℕ) (p : CbSmoothProfile × ℝ) :=
    ENNReal.ofReal (dense_selected_bad k r X (u+p.1) choice (s j) j p.2)
  have hPoint (t : D) (choice : FixedQChoice) :
      ∀ᵐ v ∂ν, Tendsto (fun j=>g choice j (v,t.1)) atTop (𝓝 0) :=
    dense_ae_tendsto_of_lintegral_series ν (fun j v=>g choice j (v,t.1))
      (fun j=>(hm j choice).comp (measurable_id.prodMk measurable_const))
      (hB t.1 (Or.inl t.2) choice)
  have hAE (choice : FixedQChoice) :
      ∀ᵐ v ∂ν, ∀ᵐ t ∂(volume.restrict (Ioc (0:ℝ) T)),
        Tendsto (fun j=>g choice j (v,t)) atTop (𝓝 0) :=
    dense_fubini_fixed_time_summability ν T (g choice) (fun j=>hm j choice)
      (fun t ht=>hB t (Or.inr ht) choice)
  refine ⟨V,hVO,hV0,hVS,hU,ν,hν,hνV,?_⟩
  have hPoint' (t : D) := ae_all_iff.mpr (hPoint t)
  filter_upwards [hνV,ae_all_iff.mpr hPoint',ae_all_iff.mpr hAE] with v hv hPts hAe
  have hdatum := (hData (u+v) (hU v hv)).toFixedDatumCore
  have run (t : ℝ) (choice : FixedQChoice) (b : ℝ)
      (H : Tendsto (fun j=>g choice j (v,t)) atTop (𝓝 0)) :
      Tendsto (fun j=>denseMarginalRatioEventProbability choice (s j) (k (s j))
        (fixedDatumFlows (X (u+v)) (s j)) (fixedDatumProfile (X (u+v)))
        (r (s j)) t b) atTop (𝓝 0) := by
    have H' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp H
    have hreal (j : ℕ) : (g choice j (v,t)).toReal = dense_selected_bad k r X (u+v) choice (s j) j t :=
      ENNReal.toReal_ofReal (denseMarginalRatioEventProbability_nonneg choice _ _ _ _ _ _ _)
    have H'' : Tendsto (fun j=>dense_selected_bad k r X (u+v) choice (s j) j t) atTop (𝓝 0) := by
      simpa only [Function.comp_def,hreal,ENNReal.toReal_zero] using H'
    refine squeeze_zero' (Eventually.of_forall (fun j=>denseMarginalRatioEventProbability_nonneg
      choice _ _ _ _ _ _ _)) ?_ H''
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop b] with j hj
    letI := hdatum.particleLaw_isProbability_profile (s j) t
    letI := isProbabilityMeasure_marginalLaw (hk (s j)) (fixedDatumFlows (X (u+v)) (s j))
      ((fixedDatumProfile (X (u+v))) 0) t
    exact dense_ratio_threshold_mono (hk (s j)) choice _ _ _ _ _ _ hj
  refine ⟨s,hs,fun t ht choice b=>run t choice b (hPts ⟨t,ht⟩ choice),?_⟩
  filter_upwards [ae_all_iff.mpr hAe] with t ht choice b
  exact run t choice b (ht choice)

end RieszChaos
