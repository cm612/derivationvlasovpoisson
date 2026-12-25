module

public import RieszChaos.ProofsB.E3Grad.SG2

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

set_option maxHeartbeats 790000 in
lemma bSource_fderiv_snd_fixed_norm_le (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (d : ℝ), 0 < d → d < 1 →
      ∀ t ∈ softTimeInterval T0, ∀ x z' : Phase,
        ‖fderiv ℝ (fun y : Phase => SoftGrad.bSourceKernel χ d f Φ t y z') x‖ ≤
          D / d ^ 3 := by
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hframe : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  obtain ⟨Df, hDf0, hDf⟩ := m4_family_fderiv_bound_exp hf hframe hT0 hχ
  refine ⟨2 * Df, by positivity, fun d hd0 hd1 t ht x z' => ?_⟩
  have hd1' : d ≤ 1 := le_of_lt hd1
  let K : Phase → Phase → ℝ := fun a b => regularisedPulledBackKernel 2 χ d f Φ t a b
  have hKdiff : ContDiff ℝ 1 (fun q : Phase × Phase => K q.1 q.2) :=
    m6_family_contDiff_fixed hf hframe hT0 hχ hd0 ht
  have hK1 : HasFDerivAt (fun y : Phase => K y z') (M6.m2_secF K z' x) x :=
    M6.m2_hasFDerivAt_fst_slot hKdiff z' x
  have hK2 : HasFDerivAt (fun y : Phase => K z' y) (M6.m2_secL K z' x) x :=
    M6.m2_hasFDerivAt_snd_slot hKdiff z' x
  have hsum := hK1.add hK2
  have hfun : ((fun y : Phase => K y z') + fun y => K z' y) =
      fun y : Phase => SoftGrad.bSourceKernel χ d f Φ t y z' := by
    funext y
    rfl
  rw [hfun] at hsum
  have hF'eq : fderiv ℝ (fun y : Phase =>
      SoftGrad.bSourceKernel χ d f Φ t y z') x = M6.m2_secF K z' x + M6.m2_secL K z' x :=
    hsum.fderiv
  have hKpair : ∀ q : Phase × Phase,
      ‖fderiv ℝ (fun q' : Phase × Phase => K q'.1 q'.2) q‖ ≤ Df / d ^ 3 := by
    intro q
    exact hDf d hd0 hd1' t ht q
  have hnormF : ‖M6.m2_secF K z' x‖ ≤ Df / d ^ 3 :=
    M6.m2_secF_norm_le hKpair z' x
  have hnormL : ‖M6.m2_secL K z' x‖ ≤ Df / d ^ 3 :=
    M6.m2_secL_norm_le hKpair z' x
  rw [hF'eq]
  calc ‖M6.m2_secF K z' x + M6.m2_secL K z' x‖
      ≤ ‖M6.m2_secF K z' x‖ + ‖M6.m2_secL K z' x‖ := norm_add_le _ _
    _ ≤ Df / d ^ 3 + Df / d ^ 3 := add_le_add hnormF hnormL
    _ = 2 * Df / d ^ 3 := by ring

set_option maxHeartbeats 790000 in
lemma gradNorm_bSource_timeIntegral_le (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ (d : ℝ), 0 < d → d < 1 →
      ∀ (a0 b0 : ℝ), 0 ≤ a0 → b0 ≤ T0 → a0 ≤ b0 → ∀ z z' : Phase,
        gradNormKernel (fun z z' =>
            ∫ v in a0..b0, SoftGrad.bSourceKernel χ d f Φ v z z') z z' ≤
          (∫ v in a0..b0, rawGradKernel χ d f Φ v z z') +
            Cc * (1 + Real.log (1 / d)) * (b0 - a0) := by
  obtain ⟨Cc, hCc0, hCc⟩ := fderiv_bSource_fst_norm_le hb hΦ
  obtain ⟨D, hD0, hD⟩ := bSource_fderiv_snd_fixed_norm_le hb hΦ
  refine ⟨Cc, hCc0, fun d hd0 hd1 a0 b0 ha0 hbT hab z z' => ?_⟩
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
      ‖F' x t‖ ≤ D / d ^ 3 := fun t ht x =>
    hD d hd0 hd1 t ht x z'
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
  have hBderiv : HasFDerivAt (fun x : Phase =>
      ∫ t in a0..b0, SoftGrad.bSourceKernel χ d f Φ t x z')
      (∫ t in a0..b0, F' z t) z := by
    change HasFDerivAt (fun x : Phase => ∫ t in a0..b0, F x t)
      (∫ t in a0..b0, F' z t) z
    exact hmain
  have hF'int : IntervalIntegrable (F' z) volume a0 b0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hmeasIoc : AEStronglyMeasurable (F' z) (volume.restrict (Set.Ioc a0 b0)) := by
      rw [← Set.uIoc_of_le hab]
      exact hF'_meas
    refine Integrable.of_bound hmeasIoc (D / d ^ 3) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htS : t ∈ softTimeInterval T0 :=
      ⟨le_trans ha0 (le_of_lt ht.1), le_trans ht.2 hbT⟩
    exact hbound_all t htS z
  have hF'norm : ∀ t ∈ Set.Icc a0 b0,
      ‖F' z t‖ ≤ rawGradKernel χ d f Φ t z z' + Cc * (1 + Real.log (1 / d)) := by
    intro t ht
    have htS : t ∈ softTimeInterval T0 :=
      ⟨le_trans ha0 ht.1, le_trans ht.2 hbT⟩
    exact hCc d hd0 hd1 t htS z z'
  have hrawInt : IntervalIntegrable (fun t => rawGradKernel χ d f Φ t z z') volume a0 b0 :=
    rawGradKernel_intervalIntegrable hb hΦ hd0 hd1 ha0 hbT hab z z'
  have hconstInt : IntervalIntegrable
      (fun t : ℝ => rawGradKernel χ d f Φ t z z' + Cc * (1 + Real.log (1 / d)))
      volume a0 b0 :=
    hrawInt.add intervalIntegrable_const
  have hF'normInt : IntervalIntegrable (fun t => ‖F' z t‖) volume a0 b0 := hF'int.norm
  have hnorm_le : (∫ t in a0..b0, ‖F' z t‖) ≤
      ∫ t in a0..b0, (rawGradKernel χ d f Φ t z z' + Cc * (1 + Real.log (1 / d))) :=
    intervalIntegral.integral_mono_on hab hF'normInt hconstInt hF'norm
  have hgrad : gradNormKernel (fun z z' =>
      ∫ v in a0..b0, SoftGrad.bSourceKernel χ d f Φ v z z') z z' =
      ‖∫ t in a0..b0, F' z t‖ := by
    unfold gradNormKernel
    rw [hBderiv.fderiv]
  rw [hgrad]
  calc ‖∫ t in a0..b0, F' z t‖
      ≤ ∫ t in a0..b0, ‖F' z t‖ := intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ t in a0..b0, (rawGradKernel χ d f Φ t z z' +
          Cc * (1 + Real.log (1 / d))) := hnorm_le
    _ = (∫ t in a0..b0, rawGradKernel χ d f Φ t z z') +
          Cc * (1 + Real.log (1 / d)) * (b0 - a0) := by
        rw [intervalIntegral.integral_add hrawInt intervalIntegrable_const,
          intervalIntegral.integral_const]
        simp only [smul_eq_mul]
        ring
