module

public import RieszChaos.ProofsB.ECTelescoping
public import RieszChaos.ProofsB.ExactCoulombCutoffL1
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- Joint a.e. strong measurability of the exact pulled-back linearised kernel
along a soft Vlasov frame.  Soft analogue of
`aeStronglyMeasurable_pulledBackKernel_joint`. -/
theorem aeStronglyMeasurable_pulledBackKernel_soft_joint
    {T0 : ℝ} {f : ℝ → Phase → ℝ} (hf : SoftProfileCoulomb T0 f)
    (hT0 : 0 < T0) {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {a b : ℝ} (ha : a ∈ softTimeInterval T0) (hb : b ∈ softTimeInterval T0) :
    AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => pulledBackKernel 2 f Φ q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc a b)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
  let ρ : Measure (Phase × Phase) := (vlasovMeasure f 0).prod (vlasovMeasure f 0)
  let μ3 : Measure (ℝ × (Phase × Phase)) := volume.prod ρ
  let S2 : Set (ℝ × Phase) := softTimeInterval T0 ×ˢ (univ : Set Phase)
  let S3 : Set (ℝ × (Phase × Phase)) := softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))
  have hS3meas : MeasurableSet S3 := measurableSet_Icc.prod MeasurableSet.univ
  have hΦC2 : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2) S2 :=
    hΦ.contDiffOn.continuousOn
  have hproj1 : ContinuousOn (fun q : ℝ × (Phase × Phase) => (q.1, q.2.1)) S3 :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
  have hproj1_map : MapsTo (fun q : ℝ × (Phase × Phase) => (q.1, q.2.1)) S3 S2 := by
    intro q hq
    exact ⟨hq.1, mem_univ _⟩
  have hΦzC : ContinuousOn (fun q : ℝ × (Phase × Phase) => Φ q.1 0 q.2.1) S3 :=
    hΦC2.comp hproj1 hproj1_map
  have hproj2 : ContinuousOn (fun q : ℝ × (Phase × Phase) => (q.1, q.2.2)) S3 :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
  have hproj2_map : MapsTo (fun q : ℝ × (Phase × Phase) => (q.1, q.2.2)) S3 S2 := by
    intro q hq
    exact ⟨hq.1, mem_univ _⟩
  have hΦz'C : ContinuousOn (fun q : ℝ × (Phase × Phase) => Φ q.1 0 q.2.2) S3 :=
    hΦC2.comp hproj2 hproj2_map
  have hmapVel : ContinuousOn
      (fun q : ℝ × (Phase × Phase) => (q.1, Φ q.1 0 q.2.1)) S3 :=
    continuousOn_fst.prodMk hΦzC
  have hmapVel_map : MapsTo
      (fun q : ℝ × (Phase × Phase) => (q.1, Φ q.1 0 q.2.1)) S3 S2 := by
    intro q hq
    exact ⟨hq.1, mem_univ _⟩
  have hvelC : ContinuousOn
      (fun q : ℝ × (Phase × Phase) => velocityScore f q.1 (Φ q.1 0 q.2.1)) S3 :=
    (soft_velocityScore_continuousOn hf hT0).comp hmapVel hmapVel_map
  have hvelAE : AEMeasurable
      (fun q : ℝ × (Phase × Phase) => velocityScore f q.1 (Φ q.1 0 q.2.1))
      (μ3.restrict S3) :=
    hvelC.aemeasurable hS3meas
  have hmapField : ContinuousOn
      (fun q : ℝ × (Phase × Phase) =>
        (q.1, position (Φ q.1 0 q.2.1))) S3 :=
    continuousOn_fst.prodMk (continuous_fst.comp_continuousOn hΦzC)
  have hmapField_map : MapsTo
      (fun q : ℝ × (Phase × Phase) =>
        (q.1, position (Φ q.1 0 q.2.1))) S3
      (softTimeInterval T0 ×ˢ (univ : Set Pos)) := by
    intro q hq
    exact ⟨hq.1, mem_univ _⟩
  have hfieldC : ContinuousOn
      (fun q : ℝ × (Phase × Phase) =>
        rieszField 2 f q.1 (position (Φ q.1 0 q.2.1))) S3 :=
    (soft_rieszField_continuousOn hf).comp hmapField hmapField_map
  have hfieldAE : AEMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        rieszField 2 f q.1 (position (Φ q.1 0 q.2.1)))
      (μ3.restrict S3) :=
    hfieldC.aemeasurable hS3meas
  have hargC : ContinuousOn
      (fun q : ℝ × (Phase × Phase) =>
        position (Φ q.1 0 q.2.1) - position (Φ q.1 0 q.2.2)) S3 :=
    (continuous_fst.comp_continuousOn hΦzC).sub
      (continuous_fst.comp_continuousOn hΦz'C)
  have hargAE : AEMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        position (Φ q.1 0 q.2.1) - position (Φ q.1 0 q.2.2))
      (μ3.restrict S3) :=
    hargC.aemeasurable hS3meas
  have hkerAE : AEMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        rieszKernel 2 (position (Φ q.1 0 q.2.1) - position (Φ q.1 0 q.2.2)))
      (μ3.restrict S3) :=
    (pr_rieszKernel_measurable 2).comp_aemeasurable hargAE
  have hforceAE : AEMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        rieszKernel 2 (position (Φ q.1 0 q.2.1) - position (Φ q.1 0 q.2.2)) -
          rieszField 2 f q.1 (position (Φ q.1 0 q.2.1)))
      (μ3.restrict S3) :=
    hkerAE.sub hfieldAE
  have hinnerAE : AEMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        inner ℝ (velocityScore f q.1 (Φ q.1 0 q.2.1))
          (rieszKernel 2 (position (Φ q.1 0 q.2.1) - position (Φ q.1 0 q.2.2)) -
            rieszField 2 f q.1 (position (Φ q.1 0 q.2.1))))
      (μ3.restrict S3) :=
    hvelAE.inner hforceAE
  have hfun : (fun q : ℝ × (Phase × Phase) =>
        pulledBackKernel 2 f Φ q.1 q.2.1 q.2.2) =
      (fun q : ℝ × (Phase × Phase) =>
        inner ℝ (velocityScore f q.1 (Φ q.1 0 q.2.1))
          (rieszKernel 2 (position (Φ q.1 0 q.2.1) - position (Φ q.1 0 q.2.2)) -
            rieszField 2 f q.1 (position (Φ q.1 0 q.2.1)))) := by
    funext q
    rfl
  have htarget : (volume.restrict (Set.uIoc a b)).prod ρ =
      μ3.restrict ((Set.uIoc a b) ×ˢ (univ : Set (Phase × Phase))) := by
    simpa only [μ3, ρ] using
      (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := ρ) (Set.uIoc a b))
  have hsub : ((Set.uIoc a b) ×ˢ (univ : Set (Phase × Phase))) ⊆ S3 := by
    intro q hq
    refine ⟨?_, mem_univ _⟩
    rcases Set.mem_uIoc.mp hq.1 with hq' | hq'
    · exact ⟨ha.1.trans hq'.1.le, hq'.2.trans hb.2⟩
    · exact ⟨hb.1.trans hq'.1.le, hq'.2.trans ha.2⟩
  have hinnerAE' : AEMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        inner ℝ (velocityScore f q.1 (Φ q.1 0 q.2.1))
          (rieszKernel 2 (position (Φ q.1 0 q.2.1) - position (Φ q.1 0 q.2.2)) -
            rieszField 2 f q.1 (position (Φ q.1 0 q.2.1))))
      ((volume.restrict (Set.uIoc a b)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
    rw [show (vlasovMeasure f 0).prod (vlasovMeasure f 0) = ρ from rfl, htarget]
    exact hinnerAE.mono_measure (Measure.restrict_mono_set μ3 hsub)
  rw [hfun]
  exact hinnerAE'.aestronglyMeasurable

/-- Joint continuity of the regularised pulled-back linearised kernel along a
soft Vlasov frame. -/
lemma continuousOn_regularisedPulledBackKernel_soft_joint
    {T0 : ℝ} {f : ℝ → Phase → ℝ} (hf : SoftProfileCoulomb T0 f)
    (hT0 : 0 < T0) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {d : ℝ} (hd : 0 < d)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ContinuousOn (fun q : ℝ × Phase × Phase =>
      regularisedPulledBackKernel 2 χ d f Φ q.1 q.2.1 q.2.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) := by
  let S2 : Set (ℝ × Phase) := softTimeInterval T0 ×ˢ (univ : Set Phase)
  let S3 : Set (ℝ × Phase × Phase) := softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))
  have hΦC2 : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2) S2 :=
    hΦ.contDiffOn.continuousOn
  have hproj1 : ContinuousOn (fun q : ℝ × Phase × Phase => (q.1, q.2.1)) S3 :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
  have hproj1_map : MapsTo (fun q : ℝ × Phase × Phase => (q.1, q.2.1)) S3 S2 := by
    intro q hq
    exact ⟨hq.1, mem_univ _⟩
  have hΦzC : ContinuousOn (fun q : ℝ × Phase × Phase => Φ q.1 0 q.2.1) S3 :=
    hΦC2.comp hproj1 hproj1_map
  have hproj2 : ContinuousOn (fun q : ℝ × Phase × Phase => (q.1, q.2.2)) S3 :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
  have hproj2_map : MapsTo (fun q : ℝ × Phase × Phase => (q.1, q.2.2)) S3 S2 := by
    intro q hq
    exact ⟨hq.1, mem_univ _⟩
  have hΦz'C : ContinuousOn (fun q : ℝ × Phase × Phase => Φ q.1 0 q.2.2) S3 :=
    hΦC2.comp hproj2 hproj2_map
  have hmapVel : ContinuousOn
      (fun q : ℝ × Phase × Phase => (q.1, Φ q.1 0 q.2.1)) S3 :=
    continuousOn_fst.prodMk hΦzC
  have hmapVel_map : MapsTo
      (fun q : ℝ × Phase × Phase => (q.1, Φ q.1 0 q.2.1)) S3 S2 := by
    intro q hq
    exact ⟨hq.1, mem_univ _⟩
  have hψ : ContinuousOn
      (fun q : ℝ × Phase × Phase => velocityScore f q.1 (Φ q.1 0 q.2.1)) S3 :=
    (soft_velocityScore_continuousOn hf hT0).comp hmapVel hmapVel_map
  have hp1 : ContinuousOn (fun q : ℝ × Phase × Phase =>
      position (Φ q.1 0 q.2.1)) S3 :=
    continuous_fst.comp_continuousOn hΦzC
  have hp2 : ContinuousOn (fun q : ℝ × Phase × Phase =>
      position (Φ q.1 0 q.2.2)) S3 :=
    continuous_fst.comp_continuousOn hΦz'C
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hK : ContinuousOn (fun q : ℝ × Phase × Phase =>
      regularisedKernel 2 χ d (position (Φ q.1 0 q.2.1) -
        position (Φ q.1 0 q.2.2))) S3 :=
    (pr_regKernel_continuous hα hχ hd).comp_continuousOn (hp1.sub hp2)
  have hmapField : ContinuousOn
      (fun q : ℝ × Phase × Phase => (q.1, position (Φ q.1 0 q.2.1))) S3 :=
    continuousOn_fst.prodMk hp1
  have hmapField_map : MapsTo
      (fun q : ℝ × Phase × Phase => (q.1, position (Φ q.1 0 q.2.1))) S3
      (softTimeInterval T0 ×ˢ (univ : Set Pos)) := by
    intro q hq
    exact ⟨hq.1, mem_univ _⟩
  have hE : ContinuousOn (fun q : ℝ × Phase × Phase =>
      regularisedRieszField 2 χ d f q.1 (position (Φ q.1 0 q.2.1))) S3 :=
    (m14_regField_continuousOn hf hT0 hχ hd).comp hmapField hmapField_map
  unfold regularisedPulledBackKernel regularisedLinearisedKernel regularisedForceKernel
  exact hψ.inner (hK.sub hE)

end RieszChaos.ProofsB
