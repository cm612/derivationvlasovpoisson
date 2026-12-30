module

public import RieszChaos.ProofsB.E3Grad.SG1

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

lemma bSource_aeStronglyMeasurable_time_snd_fixed (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {d : ℝ} (hd : 0 < d)
    {a0 b0 : ℝ} (ha0 : 0 ≤ a0) (hab : a0 ≤ b0) (hbT : b0 ≤ T0) (x z' : Phase) :
    AEStronglyMeasurable (fun t : ℝ =>
      SoftGrad.bSourceKernel χ d f Φ t x z') (volume.restrict (Set.uIoc a0 b0)) := by
  have hjoint := bSource_continuousOn_joint_snd_fixed hb hΦ hd z'
  have hsub : Set.Icc a0 b0 ⊆ softTimeInterval T0 := fun t ht =>
    ⟨le_trans ha0 ht.1, le_trans ht.2 hbT⟩
  have hmap : Set.MapsTo (fun t : ℝ => ((t, x) : ℝ × Phase)) (Set.Icc a0 b0)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) :=
    fun t ht => ⟨hsub ht, mem_univ _⟩
  have hg : ContinuousOn (fun t : ℝ => ((t, x) : ℝ × Phase)) (Set.Icc a0 b0) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hc0 : ContinuousOn ((fun q : ℝ × Phase => SoftGrad.bSourceKernel χ d f Φ q.1 q.2 z') ∘
      fun t : ℝ => ((t, x) : ℝ × Phase)) (Set.Icc a0 b0) :=
    hjoint.comp hg hmap
  have hc : ContinuousOn (fun t : ℝ => SoftGrad.bSourceKernel χ d f Φ t x z')
      (Set.Icc a0 b0) := by
    convert hc0 using 1
    ext t; rfl
  have hsubIoc : Set.uIoc a0 b0 ⊆ Set.Icc a0 b0 := by
    rw [Set.uIoc_of_le hab]
    intro t ht
    exact ⟨le_of_lt ht.1, ht.2⟩
  exact hc.aestronglyMeasurable_of_subset_isCompact isCompact_Icc measurableSet_uIoc hsubIoc

lemma bSource_fderiv_time_aeStronglyMeasurable (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {d : ℝ} (hd : 0 < d)
    {a0 b0 : ℝ} (ha0 : 0 ≤ a0) (hab : a0 ≤ b0) (hbT : b0 ≤ T0) (z z' : Phase) :
    AEStronglyMeasurable (fun t : ℝ =>
      fderiv ℝ (fun x : Phase => SoftGrad.bSourceKernel χ d f Φ t x z') z)
      (volume.restrict (Set.uIoc a0 b0)) := by
  have hcl := bSource_clamped_continuous_snd_fixed hb hΦ hd ha0 hab hbT z'
  have hcl' : Continuous (Function.uncurry (fun t : ℝ => fun x : Phase =>
      SoftGrad.bSourceKernel χ d f Φ (kpProj a0 b0 t) x z')) := by
    convert hcl using 1
    funext q
    rfl
  have hmeas := measurable_fderiv_with_param (𝕜 := ℝ) hcl'
  let pair : ℝ → ℝ × Phase := fun t => (t, z)
  have hpair : Measurable pair := measurable_id.prodMk (measurable_const (a := z))
  have hm1 : Measurable (fun t : ℝ =>
      fderiv ℝ (fun x : Phase =>
        SoftGrad.bSourceKernel χ d f Φ (kpProj a0 b0 t) x z') z) := by
    have hcomp := hmeas.comp hpair
    simpa [pair, Function.comp_def] using hcomp
  have hae : ∀ᵐ t : ℝ ∂(volume.restrict (Set.uIoc a0 b0)),
      kpProj a0 b0 t = t := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hab] at ht
    exact kpProj_of_mem ⟨le_of_lt ht.1, ht.2⟩
  refine hm1.aestronglyMeasurable.congr ?_
  filter_upwards [hae] with t ht
  rw [ht]

lemma bSource_hasFDerivAt_snd_fixed (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {d : ℝ} (hd : 0 < d)
    {t : ℝ} (ht : t ∈ softTimeInterval T0) (x z' : Phase) :
    HasFDerivAt (fun y : Phase => SoftGrad.bSourceKernel χ d f Φ t y z')
      (fderiv ℝ (fun y : Phase => SoftGrad.bSourceKernel χ d f Φ t y z') x) x := by
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hframe : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  let K : Phase → Phase → ℝ := fun a b => regularisedPulledBackKernel 2 χ d f Φ t a b
  have hKdiff : ContDiff ℝ 1 (fun q : Phase × Phase => K q.1 q.2) :=
    m6_family_contDiff_fixed hf hframe hT0 hχ hd ht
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
  have hfd : fderiv ℝ (fun y : Phase => SoftGrad.bSourceKernel χ d f Φ t y z') x =
      M6.m2_secF K z' x + M6.m2_secL K z' x := hsum.fderiv
  rw [hfd]
  exact hsum
