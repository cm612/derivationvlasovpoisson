module

public import RieszChaos.Proofs.PulledBackContinuity2

/-!
# Joint measurable/AE-measurable dependence of the pulled-back kernel in time

This proves that `(s,z,z') ↦ pulledBackKernel α f Φ s z z'` is almost everywhere
strongly measurable for the product of the time-restricted Lebesgue measure and
`μ₀ × μ₀`. It is the remaining measurability input needed to apply
`UniformSchurIntegrable.integrable_time_schur_mul` to `pulledBackKernel`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos
open RieszChaos.Proofs

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- `(s,z,z') ↦ pulledBackKernel α f Φ s z z'` is a.e. strongly measurable
w.r.t. `(volume.restrict (uIoc a b)) × (μ₀ × μ₀)` whenever `[a,b]` lies in the
profile interval. -/
theorem aeStronglyMeasurable_pulledBackKernel_joint (hbase : BaseProfile α T f)
    (hα : IsRieszExponent α) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {a b : ℝ}
    (ha : a ∈ profileTimeInterval T) (hb : b ∈ profileTimeInterval T) :
    AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        pulledBackKernel α f Φ q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc a b)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
  let ρ : Measure (Phase × Phase) := (vlasovMeasure f 0).prod (vlasovMeasure f 0)
  let μ3 : Measure (ℝ × (Phase × Phase)) := volume.prod ρ
  let S2 : Set (ℝ × Phase) := profileTimeInterval T ×ˢ (univ : Set Phase)
  let S3 : Set (ℝ × (Phase × Phase)) := profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))
  have hS2meas : MeasurableSet S2 := measurableSet_Icc.prod MeasurableSet.univ
  have hS3meas : MeasurableSet S3 := measurableSet_Icc.prod MeasurableSet.univ
  -- forward characteristic `(s,z) ↦ Φ_{s,0} z` is continuous on `S2`
  have hΦC2 : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2) S2 :=
    hframe.characteristics.contDiffOn.continuousOn
  -- projection (s,z,z') ↦ (s,z)
  have hproj1 : ContinuousOn (fun q : ℝ × (Phase × Phase) => (q.1, q.2.1)) S3 :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
  have hproj1_map : MapsTo (fun q : ℝ × (Phase × Phase) => (q.1, q.2.1)) S3 S2 := by
    intro q hq
    exact ⟨hq.1, mem_univ _⟩
  have hΦzC : ContinuousOn (fun q : ℝ × (Phase × Phase) => Φ q.1 0 q.2.1) S3 :=
    hΦC2.comp hproj1 hproj1_map
  -- projection (s,z,z') ↦ (s,z')
  have hproj2 : ContinuousOn (fun q : ℝ × (Phase × Phase) => (q.1, q.2.2)) S3 :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
  have hproj2_map : MapsTo (fun q : ℝ × (Phase × Phase) => (q.1, q.2.2)) S3 S2 := by
    intro q hq
    exact ⟨hq.1, mem_univ _⟩
  have hΦz'C : ContinuousOn (fun q : ℝ × (Phase × Phase) => Φ q.1 0 q.2.2) S3 :=
    hΦC2.comp hproj2 hproj2_map
  -- velocity score component
  have hmapVel : ContinuousOn
      (fun q : ℝ × (Phase × Phase) => (q.1, Φ q.1 0 q.2.1)) S3 :=
    continuousOn_fst.prodMk hΦzC
  have hmapVel_map : MapsTo
      (fun q : ℝ × (Phase × Phase) => (q.1, Φ q.1 0 q.2.1)) S3 S2 := by
    intro q hq
    exact ⟨hq.1, mem_univ _⟩
  have hvelC : ContinuousOn
      (fun q : ℝ × (Phase × Phase) => velocityScore f q.1 (Φ q.1 0 q.2.1)) S3 :=
    (pr_score_continuousOn hbase.toC2).comp hmapVel hmapVel_map
  have hvelAE : AEMeasurable
      (fun q : ℝ × (Phase × Phase) => velocityScore f q.1 (Φ q.1 0 q.2.1))
      (μ3.restrict S3) :=
    hvelC.aemeasurable hS3meas
  -- field component
  have hmapField : ContinuousOn
      (fun q : ℝ × (Phase × Phase) =>
        (q.1, position (Φ q.1 0 q.2.1))) S3 :=
    continuousOn_fst.prodMk (continuous_fst.comp_continuousOn hΦzC)
  have hmapField_map : MapsTo
      (fun q : ℝ × (Phase × Phase) =>
        (q.1, position (Φ q.1 0 q.2.1))) S3
      (profileTimeInterval T ×ˢ (univ : Set Pos)) := by
    intro q hq
    exact ⟨hq.1, mem_univ _⟩
  have hfieldC : ContinuousOn
      (fun q : ℝ × (Phase × Phase) =>
        rieszField α f q.1 (position (Φ q.1 0 q.2.1))) S3 :=
    (rieszField_continuousOn hα hbase).comp hmapField hmapField_map
  have hfieldAE : AEMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        rieszField α f q.1 (position (Φ q.1 0 q.2.1)))
      (μ3.restrict S3) :=
    hfieldC.aemeasurable hS3meas
  -- Riesz kernel component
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
        rieszKernel α (position (Φ q.1 0 q.2.1) - position (Φ q.1 0 q.2.2)))
      (μ3.restrict S3) :=
    (pr_rieszKernel_measurable α).comp_aemeasurable hargAE
  -- assemble the pulled-back kernel as an inner product of AE-measurable functions
  have hforceAE : AEMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        rieszKernel α (position (Φ q.1 0 q.2.1) - position (Φ q.1 0 q.2.2)) -
          rieszField α f q.1 (position (Φ q.1 0 q.2.1)))
      (μ3.restrict S3) :=
    hkerAE.sub hfieldAE
  have hinnerAE : AEMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        inner ℝ (velocityScore f q.1 (Φ q.1 0 q.2.1))
          (rieszKernel α (position (Φ q.1 0 q.2.1) - position (Φ q.1 0 q.2.2)) -
            rieszField α f q.1 (position (Φ q.1 0 q.2.1))))
      (μ3.restrict S3) :=
    hvelAE.inner hforceAE
  -- identify with `pulledBackKernel`
  have hfun : (fun q : ℝ × (Phase × Phase) =>
        pulledBackKernel α f Φ q.1 q.2.1 q.2.2) =
      (fun q : ℝ × (Phase × Phase) =>
        inner ℝ (velocityScore f q.1 (Φ q.1 0 q.2.1))
          (rieszKernel α (position (Φ q.1 0 q.2.1) - position (Φ q.1 0 q.2.2)) -
            rieszField α f q.1 (position (Φ q.1 0 q.2.1)))) := by
    funext q
    rfl
  -- transfer from `μ3.restrict S3` to the target restricted product measure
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
          (rieszKernel α (position (Φ q.1 0 q.2.1) - position (Φ q.1 0 q.2.2)) -
            rieszField α f q.1 (position (Φ q.1 0 q.2.1))))
      ((volume.restrict (Set.uIoc a b)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
    rw [show (vlasovMeasure f 0).prod (vlasovMeasure f 0) = ρ from rfl, htarget]
    exact hinnerAE.mono_measure (Measure.restrict_mono_set μ3 hsub)
  rw [hfun]
  exact hinnerAE'.aestronglyMeasurable

end RieszChaos.ProofsB
