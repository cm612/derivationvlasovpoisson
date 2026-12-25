module

public import RieszChaos.ProofsB.E3Grad.SG5

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma bSource_clamped_continuous (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {d : ℝ} (hd : 0 < d)
    {a0 b0 : ℝ} (ha0 : 0 ≤ a0) (hab : a0 ≤ b0) (hbT : b0 ≤ T0) :
    Continuous (fun q : ℝ × (Phase × Phase) =>
      SoftGrad.bSourceKernel χ d f Φ (kpProj a0 b0 q.1) q.2.1 q.2.2) := by
  have hK := regPulled_clamped_continuous hb hΦ hd ha0 hab hbT
  let sw : ℝ × (Phase × Phase) → ℝ × (Phase × Phase) :=
    fun q => (q.1, (q.2.2, q.2.1))
  have hsw : Continuous sw := by
    have h1 : Continuous (fun q : ℝ × (Phase × Phase) => q.1) := continuous_fst
    have h2 : Continuous (fun q : ℝ × (Phase × Phase) => q.2.2) :=
      continuous_snd.comp continuous_snd
    have h3 : Continuous (fun q : ℝ × (Phase × Phase) => q.2.1) :=
      continuous_fst.comp continuous_snd
    exact h1.prodMk (h2.prodMk h3)
  have hK2 : Continuous (fun q : ℝ × (Phase × Phase) =>
      regularisedPulledBackKernel 2 χ d f Φ (kpProj a0 b0 q.1) q.2.2 q.2.1) := by
    have hc : Continuous (fun q : ℝ × (Phase × Phase) =>
        regularisedPulledBackKernel 2 χ d f Φ (kpProj a0 b0 (sw q).1) (sw q).2.1 (sw q).2.2) :=
      hK.comp hsw
    convert hc using 1
  have hsum := hK.add hK2
  refine hsum.congr ?_
  intro q
  rfl

set_option maxHeartbeats 790000 in
lemma bSource_timeIntegral_hasFDerivAt (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    {a0 b0 : ℝ} (ha0 : 0 ≤ a0) (hbT : b0 ≤ T0) (hab : a0 ≤ b0) (z z' : Phase) :
    HasFDerivAt (fun x : Phase =>
      ∫ v in a0..b0, SoftGrad.bSourceKernel χ d f Φ v x z')
      (∫ v in a0..b0,
        fderiv ℝ (fun x : Phase => SoftGrad.bSourceKernel χ d f Φ v x z') z) z := by
  obtain ⟨D, hD0, hD⟩ := bSource_fderiv_snd_fixed_norm_le hb hΦ
  let F : Phase → ℝ → ℝ := fun x t => SoftGrad.bSourceKernel χ d f Φ t x z'
  let F' : Phase → ℝ → Phase →L[ℝ] ℝ := fun x t =>
    fderiv ℝ (fun y : Phase => SoftGrad.bSourceKernel χ d f Φ t y z') x
  have hF_meas : ∀ᶠ x : Phase in 𝓝 z,
      AEStronglyMeasurable (F x) (volume.restrict (Set.uIoc a0 b0)) := by
    filter_upwards with x
    exact bSource_aeStronglyMeasurable_time_snd_fixed hb hΦ hd0 ha0 hab hbT x z'
  have hF_int : IntervalIntegrable (F z) volume a0 b0 := by
    have hjoint := bSource_continuousOn_joint_snd_fixed hb hΦ hd0 z'
    have hsub : Set.Icc a0 b0 ⊆ softTimeInterval T0 := fun t ht =>
      ⟨le_trans ha0 ht.1, le_trans ht.2 hbT⟩
    have hmap : Set.MapsTo (fun t : ℝ => ((t, z) : ℝ × Phase)) (Set.Icc a0 b0)
        (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) :=
      fun t ht => ⟨hsub ht, mem_univ _⟩
    have hg : ContinuousOn (fun t : ℝ => ((t, z) : ℝ × Phase)) (Set.Icc a0 b0) :=
      (continuous_id.prodMk continuous_const).continuousOn
    have hc0 : ContinuousOn
        ((fun q : ℝ × Phase => SoftGrad.bSourceKernel χ d f Φ q.1 q.2 z') ∘
          fun t : ℝ => ((t, z) : ℝ × Phase)) (Set.Icc a0 b0) :=
      hjoint.comp hg hmap
    have hc : ContinuousOn (fun t : ℝ => SoftGrad.bSourceKernel χ d f Φ t z z')
        (Set.Icc a0 b0) := by
      convert hc0 using 1
      ext t; rfl
    have hc' : ContinuousOn (F z) (Set.uIcc a0 b0) := by
      rw [Set.uIcc_of_le hab]
      exact hc
    exact hc'.intervalIntegrable
  have hF'_meas : AEStronglyMeasurable (F' z) (volume.restrict (Set.uIoc a0 b0)) :=
    bSource_fderiv_time_aeStronglyMeasurable hb hΦ hd0 ha0 hab hbT z z'
  have hbound_all : ∀ t ∈ softTimeInterval T0, ∀ x : Phase,
      ‖F' x t‖ ≤ D / d ^ 3 := fun t ht x => hD d hd0 hd1 t ht x z'
  have hbound_ae : ∀ᵐ t : ℝ ∂(volume.restrict (Set.uIoc a0 b0)),
      ∀ x ∈ (Set.univ : Set Phase), ‖F' x t‖ ≤ (D / d ^ 3 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hab] at ht
    have htS : t ∈ softTimeInterval T0 :=
      ⟨le_trans ha0 (le_of_lt ht.1), le_trans ht.2 hbT⟩
    intro x _
    exact hbound_all t htS x
  have hdiff_ae : ∀ᵐ t : ℝ ∂(volume.restrict (Set.uIoc a0 b0)),
      ∀ x ∈ (Set.univ : Set Phase), HasFDerivAt (fun y : Phase => F y t) (F' x t) x := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hab] at ht
    have htS : t ∈ softTimeInterval T0 :=
      ⟨le_trans ha0 (le_of_lt ht.1), le_trans ht.2 hbT⟩
    intro x _
    exact bSource_hasFDerivAt_snd_fixed hb hΦ hd0 htS x z'
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (μ := volume) (H := Phase) (E := ℝ)
    (F := F) (F' := F') (a := a0) (b := b0)
    (bound := fun _ : ℝ => (D / d ^ 3 : ℝ))
    (x₀ := z) (s := Set.univ) Filter.univ_mem hF_meas hF_int hF'_meas
    hbound_ae intervalIntegrable_const hdiff_ae
  exact hmain

set_option maxHeartbeats 790000 in
lemma bSource_fderiv_joint_aeStronglyMeasurable (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {d : ℝ} (hd : 0 < d)
    {a0 b0 : ℝ} (ha0 : 0 ≤ a0) (hab : a0 ≤ b0) (hbT : b0 ≤ T0) :
    AEStronglyMeasurable (fun q : ℝ × (Phase × Phase) =>
      fderiv ℝ (fun x : Phase => SoftGrad.bSourceKernel χ d f Φ q.1 x q.2.2) q.2.1)
      ((volume.restrict (Set.uIoc a0 b0)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
  set μ : Measure Phase := vlasovMeasure f 0 with hμ
  set ρ : Measure (Phase × Phase) := μ.prod μ with hρ
  set ν : Measure ℝ := volume.restrict (Set.uIoc a0 b0) with hν
  have hcl := bSource_clamped_continuous hb hΦ hd ha0 hab hbT
  let F : (ℝ × (Phase × Phase)) → Phase → ℝ := fun r x =>
    SoftGrad.bSourceKernel χ d f Φ (kpProj a0 b0 r.1) x r.2.2
  have hFcont : Continuous (Function.uncurry F) := by
    have hmap : Continuous (fun q : (ℝ × (Phase × Phase)) × Phase =>
        ((q.1.1, (q.2, q.1.2.2)) : ℝ × (Phase × Phase))) := by fun_prop
    have h := hcl.comp hmap
    change Continuous (fun q : (ℝ × (Phase × Phase)) × Phase =>
      SoftGrad.bSourceKernel χ d f Φ (kpProj a0 b0 q.1.1) q.2 q.1.2.2)
    exact h
  have hmeas0 := measurable_fderiv_with_param (𝕜 := ℝ) hFcont
  -- hmeas0 : Measurable fun p : ((ℝ × (Phase × Phase)) × Phase) =>
  --   fderiv (F p.1) p.2
  let ψ : ℝ × (Phase × Phase) → ((ℝ × (Phase × Phase)) × Phase) :=
    fun q => ((q.1, q.2), q.2.1)
  have hψ : Measurable ψ := by
    have h1 : Measurable (fun q : ℝ × (Phase × Phase) =>
        ((q.1, q.2) : ℝ × (Phase × Phase))) := measurable_id
    exact h1.prodMk (measurable_fst.comp measurable_snd)
  have hmeas1 : Measurable (fun q : ℝ × (Phase × Phase) =>
      fderiv ℝ (fun x : Phase =>
        SoftGrad.bSourceKernel χ d f Φ (kpProj a0 b0 q.1) x q.2.2) q.2.1) := by
    have hcomp := hmeas0.comp hψ
    simpa [ψ, F, Function.comp_def] using hcomp
  have hAE := hmeas1.aestronglyMeasurable (μ := ν.prod ρ)
  have hae_time : ∀ᵐ q : ℝ × (Phase × Phase) ∂(ν.prod ρ),
      kpProj a0 b0 q.1 = q.1 := by
    have hsm : MeasurableSet {q : ℝ × (Phase × Phase) | q.1 ∈ Set.Icc a0 b0} :=
      measurableSet_Icc.preimage measurable_fst
    have hmem : ∀ᵐ q : ℝ × (Phase × Phase) ∂(ν.prod ρ), q.1 ∈ Set.Icc a0 b0 := by
      refine (Measure.ae_prod_mem_iff_ae_ae_mem hsm).2 ?_
      filter_upwards [ae_restrict_mem (μ := volume) (s := Set.uIoc a0 b0)
        measurableSet_uIoc] with s hs
      rw [Set.uIoc_of_le hab] at hs
      exact ae_of_all _ fun _ => ⟨le_of_lt hs.1, hs.2⟩
    filter_upwards [hmem] with q hq
    exact kpProj_of_mem hq
  refine hAE.congr ?_
  filter_upwards [hae_time] with q hq
  rw [hq]

lemma gradNorm_bSource_timeIntegral_aemeasurable (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    {a0 b0 : ℝ} (ha0 : 0 ≤ a0) (hbT : b0 ≤ T0) (hab : a0 ≤ b0) :
    AEMeasurable (fun p : Phase × Phase =>
      (gradNormKernel (fun z z' =>
        ∫ v in a0..b0, SoftGrad.bSourceKernel χ d f Φ v z z') p.1 p.2) ^ 2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  set μ : Measure Phase := vlasovMeasure f 0 with hμ
  set ρ : Measure (Phase × Phase) := μ.prod μ with hρ
  set ν : Measure ℝ := volume.restrict (Set.uIoc a0 b0) with hν
  have hG := bSource_fderiv_joint_aeStronglyMeasurable hb hΦ hd0 ha0 hab hbT
  -- swap product measure
  have hGswap : AEStronglyMeasurable (fun pv : (Phase × Phase) × ℝ =>
      fderiv ℝ (fun x : Phase => SoftGrad.bSourceKernel χ d f Φ pv.2 x pv.1.2) pv.1.1)
      (ρ.prod ν) := by
    have hcomp := hG.comp_measurePreserving
      (Measure.measurePreserving_swap (μ := ρ) (ν := ν))
    -- swap maps (p,t) -> (t,p); hG on (t,p) should match
    have hfun : (fun q : ℝ × (Phase × Phase) =>
        fderiv ℝ (fun x : Phase => SoftGrad.bSourceKernel χ d f Φ q.1 x q.2.2) q.2.1) ∘
        Prod.swap = fun pv : (Phase × Phase) × ℝ =>
          fderiv ℝ (fun x : Phase => SoftGrad.bSourceKernel χ d f Φ pv.2 x pv.1.2) pv.1.1 := by
      funext pv
      rfl
    rw [hfun] at hcomp
    exact hcomp
  have hint_meas := hGswap.integral_prod_right'
  have hνI : ν = volume.restrict (Set.Ioc a0 b0) := by
    rw [hν, Set.uIoc_of_le hab]
  have hint_meas' : AEStronglyMeasurable (fun p : Phase × Phase =>
      ∫ v in a0..b0,
        fderiv ℝ (fun x : Phase => SoftGrad.bSourceKernel χ d f Φ v x p.2) p.1 ∂volume) ρ := by
    refine hint_meas.congr (Filter.Eventually.of_forall fun p => ?_)
    change (∫ y : ℝ, fderiv ℝ (fun x : Phase =>
      SoftGrad.bSourceKernel χ d f Φ y x p.2) p.1 ∂ν) =
      ∫ v in a0..b0, fderiv ℝ (fun x : Phase =>
        SoftGrad.bSourceKernel χ d f Φ v x p.2) p.1
    rw [intervalIntegral.integral_of_le hab, ← hνI]
  have hgradEq : ∀ p : Phase × Phase,
      gradNormKernel (fun z z' =>
        ∫ v in a0..b0, SoftGrad.bSourceKernel χ d f Φ v z z') p.1 p.2 =
      ‖∫ v in a0..b0,
        fderiv ℝ (fun x : Phase => SoftGrad.bSourceKernel χ d f Φ v x p.2) p.1‖ := by
    intro p
    unfold gradNormKernel
    rw [(bSource_timeIntegral_hasFDerivAt hb hΦ hd0 hd1 ha0 hbT hab p.1 p.2).fderiv]
  have hsqfun : (fun p : Phase × Phase =>
      (gradNormKernel (fun z z' =>
        ∫ v in a0..b0, SoftGrad.bSourceKernel χ d f Φ v z z') p.1 p.2) ^ 2) =
      fun p : Phase × Phase =>
        (‖∫ v in a0..b0,
          fderiv ℝ (fun x : Phase => SoftGrad.bSourceKernel χ d f Φ v x p.2) p.1‖) ^ 2 := by
    funext p
    rw [hgradEq p]
  rw [hsqfun]
  have hnorm_meas : AEMeasurable (fun p : Phase × Phase =>
      ‖∫ v in a0..b0,
        fderiv ℝ (fun x : Phase => SoftGrad.bSourceKernel χ d f Φ v x p.2) p.1‖) ρ :=
    hint_meas'.aemeasurable.norm
  have hmul := hnorm_meas.mul hnorm_meas
  have hfun2 : ((fun p : Phase × Phase => ‖∫ v in a0..b0,
        fderiv ℝ (fun x : Phase => SoftGrad.bSourceKernel χ d f Φ v x p.2) p.1‖) *
      fun p : Phase × Phase => ‖∫ v in a0..b0,
        fderiv ℝ (fun x : Phase => SoftGrad.bSourceKernel χ d f Φ v x p.2) p.1‖) =
      fun p : Phase × Phase => (‖∫ v in a0..b0,
        fderiv ℝ (fun x : Phase => SoftGrad.bSourceKernel χ d f Φ v x p.2) p.1‖) ^ 2 := by
    funext p
    rw [Pi.mul_apply, pow_two]
  rwa [hfun2] at hmul
