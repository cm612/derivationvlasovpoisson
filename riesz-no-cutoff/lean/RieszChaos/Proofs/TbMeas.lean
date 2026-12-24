module

public import RieszChaos.Proofs.TbVel
public import RieszChaos.Proofs.Centring
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Measurability of the time-integrated pulled-back kernel under `PathLossProfile`
(brief File 1, `tb_hJm`)

The measurability hypothesis `hJm` of `tb_frob` is proved here from the finite-order
profile `PathLossProfile` alone (no all-order `BaseProfile` input):

* `tbFam T f`: the density extended by zero outside `profileTimeInterval T`; it is
  jointly measurable in `(s, z)` (it is continuous on the closed strip, `classical.contDiffOn`).
* `tb_field_stronglyMeasurable`: `(s,x) ↦ rieszField 2 (tbFam T f) s x` is strongly measurable
  (two applications of `StronglyMeasurable.integral_prod_right'`).
* `tb_pulled_aesm`: the joint a.e.-measurability of `(s,z,z') ↦ pulledBackKernel 2 f Φ s z z'`
  (the proof of `aeStronglyMeasurable_pulledBackKernel_joint` with the score taken from
  `tb_score_continuousOn` and the field replaced by the measurable `tbFam` version, which agrees
  with `rieszField 2 f` for `s ∈ profileTimeInterval T`).
* `tb_J_aesm_pathloss`, `tb_hJm`: the time integral, by `integral_prod_right'`.

Sign convention: as in `tb_J_aesm` (TbGrid3), `J_kernel K t z z' = ∫₀ᵗ bKernel K s z z'` with
`bKernel K s z z' = K s z z' + K s z' z`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace RealInnerProductSpace ENNReal
open scoped Classical

namespace RieszChaos

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- The density extended by zero outside the profile time interval. -/
noncomputable def tbFam (T : ℝ) (f : ℝ → Phase → ℝ) : ℝ → Phase → ℝ :=
  fun s z => if s ∈ profileTimeInterval T then f s z else 0

lemma tbFam_eq {s : ℝ} (hs : s ∈ profileTimeInterval T) (z : Phase) :
    tbFam T f s z = f s z := by
  simp [tbFam, hs]

/-- Joint measurability of the zero-extended density in `(s, z)`. -/
lemma tbFam_measurable (h : PathLossProfile T f) :
    Measurable (fun p : ℝ × Phase => tbFam T f p.1 p.2) := by
  classical
  have hc : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    h.classical.contDiffOn.continuousOn
  have hg : ContinuousOn (fun _ : ℝ × Phase => (0 : ℝ))
      (profileTimeInterval T ×ˢ (univ : Set Phase))ᶜ :=
    continuousOn_const
  have hs : MeasurableSet (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    measurableSet_Icc.prod MeasurableSet.univ
  have hm := ContinuousOn.measurable_piecewise hc hg hs
  convert hm using 1
  funext p
  by_cases hp : p.1 ∈ profileTimeInterval T
  · simp [tbFam, Set.piecewise, hp]
  · simp [tbFam, Set.piecewise, hp]

/-- The density `(s, y) ↦ ∫ tbFam s (y, v) dv` is strongly measurable. -/
lemma tb_density_stronglyMeasurable (h : PathLossProfile T f) :
    StronglyMeasurable (fun p : ℝ × Pos => ∫ v : Pos, tbFam T f p.1 (p.2, v)) := by
  have hmap : Measurable (fun q : (ℝ × Pos) × Pos => ((q.1.1, (q.1.2, q.2)) : ℝ × Phase)) :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hF : Measurable (fun q : (ℝ × Pos) × Pos => tbFam T f q.1.1 (q.1.2, q.2)) :=
    (tbFam_measurable h).comp hmap
  exact hF.stronglyMeasurable.integral_prod_right'

/-- The field `(s, x) ↦ rieszField 2 (tbFam T f) s x` is strongly measurable. -/
lemma tb_field_stronglyMeasurable (h : PathLossProfile T f) (α : ℝ) :
    StronglyMeasurable (fun p : ℝ × Pos => rieszField α (tbFam T f) p.1 p.2) := by
  have hmap : Measurable (fun q : (ℝ × Pos) × Pos => ((q.1.1, q.2) : ℝ × Pos)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hρq : StronglyMeasurable
      (fun q : (ℝ × Pos) × Pos => ∫ v : Pos, tbFam T f q.1.1 (q.2, v)) :=
    (tb_density_stronglyMeasurable h).comp_measurable hmap
  have hK : Measurable (fun q : (ℝ × Pos) × Pos => rieszKernel α (q.1.2 - q.2)) :=
    (RieszChaos.Proofs.pr_rieszKernel_measurable α).comp
      ((measurable_snd.comp measurable_fst).sub measurable_snd)
  have hG : StronglyMeasurable (fun q : (ℝ × Pos) × Pos =>
      (∫ v : Pos, tbFam T f q.1.1 (q.2, v)) • rieszKernel α (q.1.2 - q.2)) :=
    hρq.smul hK.stronglyMeasurable
  exact hG.integral_prod_right'

/-- On the profile interval the zero-extended field is the field of `f`. -/
lemma tb_rieszField_eq {α s : ℝ} (hs : s ∈ profileTimeInterval T) (x : Pos) :
    rieszField α (tbFam T f) s x = rieszField α f s x := by
  simp only [rieszField, spatialDensity, tbFam_eq hs]

set_option maxHeartbeats 400000 in
/-- Joint a.e. strong measurability of the pulled-back kernel under `PathLossProfile`
(analogue of `aeStronglyMeasurable_pulledBackKernel_joint`). -/
theorem tb_pulled_aesm (h : PathLossProfile T f) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame 2 T f Φ) {a b : ℝ}
    (ha : a ∈ profileTimeInterval T) (hb : b ∈ profileTimeInterval T) :
    AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => pulledBackKernel 2 f Φ q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc a b)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
  let ρ : Measure (Phase × Phase) := (vlasovMeasure f 0).prod (vlasovMeasure f 0)
  let μ3 : Measure (ℝ × (Phase × Phase)) := volume.prod ρ
  let S2 : Set (ℝ × Phase) := profileTimeInterval T ×ˢ (univ : Set Phase)
  let S3 : Set (ℝ × (Phase × Phase)) := profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))
  have hS3meas : MeasurableSet S3 := measurableSet_Icc.prod MeasurableSet.univ
  -- forward characteristic `(s,z) ↦ Φ_{s,0} z` is continuous on `S2`
  have hΦC2 : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2) S2 :=
    hframe.characteristics.contDiffOn.continuousOn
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
  -- velocity score component (jointly continuous under `PathLossProfile`)
  have hmapVel : ContinuousOn
      (fun q : ℝ × (Phase × Phase) => (q.1, Φ q.1 0 q.2.1)) S3 :=
    continuousOn_fst.prodMk hΦzC
  have hmapVel_map : MapsTo
      (fun q : ℝ × (Phase × Phase) => (q.1, Φ q.1 0 q.2.1)) S3 S2 := by
    intro q hq
    exact ⟨hq.1, mem_univ _⟩
  have hvelC : ContinuousOn
      (fun q : ℝ × (Phase × Phase) => velocityScore f q.1 (Φ q.1 0 q.2.1)) S3 :=
    (tb_score_continuousOn h).comp hmapVel hmapVel_map
  have hvelAE : AEMeasurable
      (fun q : ℝ × (Phase × Phase) => velocityScore f q.1 (Φ q.1 0 q.2.1))
      (μ3.restrict S3) :=
    hvelC.aemeasurable hS3meas
  -- field component: measurable `tbFam` version, equal to the true field on `S3`
  have hmapField : ContinuousOn
      (fun q : ℝ × (Phase × Phase) =>
        (q.1, position (Φ q.1 0 q.2.1))) S3 :=
    continuousOn_fst.prodMk (continuous_fst.comp_continuousOn hΦzC)
  have hfieldM : AEMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        rieszField 2 (tbFam T f) q.1 (position (Φ q.1 0 q.2.1)))
      (μ3.restrict S3) :=
    (tb_field_stronglyMeasurable h 2).measurable.comp_aemeasurable
      (hmapField.aemeasurable hS3meas)
  have hfield_ae : ∀ᵐ q ∂(μ3.restrict S3),
      rieszField 2 (tbFam T f) q.1 (position (Φ q.1 0 q.2.1)) =
        rieszField 2 f q.1 (position (Φ q.1 0 q.2.1)) :=
    ae_restrict_of_forall_mem hS3meas (fun q hq => tb_rieszField_eq hq.1 _)
  have hfieldAE : AEMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        rieszField 2 f q.1 (position (Φ q.1 0 q.2.1)))
      (μ3.restrict S3) :=
    hfieldM.congr hfield_ae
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
        rieszKernel 2 (position (Φ q.1 0 q.2.1) - position (Φ q.1 0 q.2.2)))
      (μ3.restrict S3) :=
    (RieszChaos.Proofs.pr_rieszKernel_measurable 2).comp_aemeasurable hargAE
  -- assemble the pulled-back kernel as an inner product of AE-measurable functions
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
  -- identify with `pulledBackKernel`
  have hfun : (fun q : ℝ × (Phase × Phase) =>
        pulledBackKernel 2 f Φ q.1 q.2.1 q.2.2) =
      (fun q : ℝ × (Phase × Phase) =>
        inner ℝ (velocityScore f q.1 (Φ q.1 0 q.2.1))
          (rieszKernel 2 (position (Φ q.1 0 q.2.1) - position (Φ q.1 0 q.2.2)) -
            rieszField 2 f q.1 (position (Φ q.1 0 q.2.1)))) := by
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
          (rieszKernel 2 (position (Φ q.1 0 q.2.1) - position (Φ q.1 0 q.2.2)) -
            rieszField 2 f q.1 (position (Φ q.1 0 q.2.1))))
      ((volume.restrict (Set.uIoc a b)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
    rw [show (vlasovMeasure f 0).prod (vlasovMeasure f 0) = ρ from rfl, htarget]
    exact hinnerAE.mono_measure (Measure.restrict_mono_set μ3 hsub)
  rw [hfun]
  exact hinnerAE'.aestronglyMeasurable

/-- The time-integrated pulled-back kernel is a.e. strongly measurable under `PathLossProfile`
(analogue of `tb_J_aesm`, with `BaseProfile` replaced by `PathLossProfile`). -/
lemma tb_J_aesm_pathloss (h : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (ht0 : 0 ≤ t) :
    AEStronglyMeasurable (fun p : Phase × Phase => J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := tb_zero_mem_profile h
  have hjoint : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => pulledBackKernel 2 f D.Φ q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) :=
    tb_pulled_aesm h D.frame h0 ht
  have hswap : MeasurePreserving (Prod.map id Prod.swap)
      ((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
      ((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) :=
    (MeasurePreserving.id _).prod (Measure.measurePreserving_swap (μ := vlasovMeasure f 0)
      (ν := vlasovMeasure f 0))
  have hjswap := hjoint.comp_measurePreserving hswap
  have hbK : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => bKernel (pulledBackKernel 2 f D.Φ) q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) :=
    hjoint.add hjswap
  have hEq : (fun p : Phase × Phase => J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2) =
      fun p : Phase × Phase => ∫ s, bKernel (pulledBackKernel 2 f D.Φ) s p.1 p.2
        ∂(volume.restrict (Set.uIoc 0 t)) := by
    funext p
    unfold J_kernel
    rw [intervalIntegral.integral_of_le ht0, Set.uIoc_of_le ht0]
  rw [hEq]
  have hswap3 : AEStronglyMeasurable
      (fun q : (Phase × Phase) × ℝ => bKernel (pulledBackKernel 2 f D.Φ) q.2 q.1.1 q.1.2)
      (((vlasovMeasure f 0).prod (vlasovMeasure f 0)).prod (volume.restrict (Set.uIoc 0 t))) :=
    hbK.prod_swap
  exact hswap3.integral_prod_right'

/-- **`tb_hJm`**: the measurability hypothesis of `tb_frob`, proved from `PathLossProfile`
and the Vlasov linearised propagator data alone. -/
theorem tb_hJm (h : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f) :
    ∀ t ∈ Ioc 0 T, AEStronglyMeasurable
      (fun p : Phase × Phase => J_kernel (pulledBackKernel 2 f D.Φ) t p.1 p.2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  intro t ht
  exact tb_J_aesm_pathloss h D ⟨ht.1.le, by linarith [ht.2, h.hT]⟩ ht.1.le

end RieszChaos
