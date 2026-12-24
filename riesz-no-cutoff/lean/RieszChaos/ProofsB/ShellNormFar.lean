module

public import RieszChaos.ProofsB.JointMeasurable
public import RieszChaos.ProofsB.TimeIntegralKernel
public import RieszChaos.Proofs.SchurOperator
public import RieszChaos.Proofs.Centring
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# `ShellNormFar`: centring term and far-field (`|x| ≥ 1`) part of `ShellNorm`

This module supplies the two bounded-kernel pieces of the `ShellNorm` step of
TeX 383--455:

* the centring term `-⟪ψ_t(Φ_{t,0} z), E_t(x_t(z))⟫`, which is bounded by
  `B * E` (bounded score and bounded field) and is independent of `z'`;
* the far-field piece of the raw attraction kernel on `1 < |x_t(z) - x_t(z')|`,
  where `|K(x-x')| ≤ |x-x'|^{-α} ≤ 1`, hence also bounded by `B`.

Both time integrals over `[0,s]` therefore have `L²(μ₀ ⊗ μ₀)` norm at most
`C s`.  The definitions `rawPulledBackKernel`, `centringPulledBackKernel`,
`relPosition`, `relDistance`, `ballCutKernel` match those of the
`ShellNorm` file (m7); they are repeated here so that this module compiles on
its own.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal

set_option linter.style.haveILetI false

namespace RieszChaos.ProofsB

open RieszChaos
open RieszChaos.Proofs

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-! ## Decomposition of the pulled-back kernel (shared with `ShellNorm`) -/

/-- The attraction part `⟪ψ_t(Φ_{t,0} z), K(x_t(z) - x_t(z'))⟫` of the
pulled-back linearised kernel. -/
noncomputable def rawPulledBackKernel (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase) : ℝ :=
  ⟪velocityScore f t (Φ t 0 z),
    rieszKernel α (position (Φ t 0 z) - position (Φ t 0 z'))⟫_ℝ

/-- The centring part `-⟪ψ_t(Φ_{t,0} z), E_t(x_t(z))⟫` of the pulled-back
linearised kernel. -/
noncomputable def centringPulledBackKernel (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z _z' : Phase) : ℝ :=
  -⟪velocityScore f t (Φ t 0 z), rieszField α f t (position (Φ t 0 z))⟫_ℝ

/-- Pointwise decomposition of the pulled-back kernel into the attraction
part and the centring part. -/
lemma pulledBackKernel_eq_raw_add_centring (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase) :
    pulledBackKernel α f Φ t z z' =
      rawPulledBackKernel α f Φ t z z' + centringPulledBackKernel α f Φ t z z' := by
  rw [pulledBackKernel, linearisedKernel, linearisedForceKernel,
    rawPulledBackKernel, centringPulledBackKernel, inner_sub_right]
  rfl

/-- Relative position of the two characteristics at time `t`. -/
noncomputable def relPosition (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
    (p : Phase × Phase) : Pos :=
  position (Φ t 0 p.1) - position (Φ t 0 p.2)

/-- Relative distance `|x_t(z) - x_t(z')|`. -/
noncomputable def relDistance (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ)
    (p : Phase × Phase) : ℝ :=
  ‖relPosition Φ t p‖

/-- The raw attraction kernel cut to the unit ball `|x_t(z) - x_t(z')| ≤ 1`. -/
noncomputable def ballCutKernel (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase) : ℝ :=
  rawPulledBackKernel α f Φ t z z' *
    Set.indicator {p : Phase × Phase | relDistance Φ t p ≤ 1} (fun _ => (1 : ℝ)) (z, z')

/-- The far-field piece `|x_t(z) - x_t(z')| > 1` of the raw attraction
kernel.  This is the complement of `ballCutKernel`. -/
noncomputable def farCutKernel (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase) : ℝ :=
  rawPulledBackKernel α f Φ t z z' *
    Set.indicator {p : Phase × Phase | 1 < relDistance Φ t p} (fun _ => (1 : ℝ)) (z, z')

/-- Pointwise partition of the raw attraction kernel into the unit ball and
the far-field part. -/
lemma rawPulledBackKernel_eq_ball_add_far (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (z z' : Phase) :
    rawPulledBackKernel α f Φ t z z' =
      ballCutKernel α f Φ t z z' + farCutKernel α f Φ t z z' := by
  unfold ballCutKernel farCutKernel
  by_cases h : relDistance Φ t (z, z') ≤ 1
  · have hfar : ¬ (1 < relDistance Φ t (z, z')) := by linarith
    have hmem : (z, z') ∈ {p : Phase × Phase | relDistance Φ t p ≤ 1} := h
    have hmem' : (z, z') ∉ {p : Phase × Phase | 1 < relDistance Φ t p} := hfar
    rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hmem']
    ring
  · have hfar : 1 < relDistance Φ t (z, z') := lt_of_not_ge h
    have hmem : (z, z') ∉ {p : Phase × Phase | relDistance Φ t p ≤ 1} := h
    have hmem' : (z, z') ∈ {p : Phase × Phase | 1 < relDistance Φ t p} := hfar
    rw [Set.indicator_of_notMem hmem, Set.indicator_of_mem hmem']
    ring

/-! ## Time-integrated kernels -/

/-- Time integral of the centring term over `[0,s]`. -/
noncomputable def timeIntegratedCentring (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) : Phase → Phase → ℝ :=
  fun z z' => ∫ r in (0 : ℝ)..s, centringPulledBackKernel α f Φ r z z'

/-- Time integral of the far-field piece over `[0,s]`. -/
noncomputable def timeIntegratedFar (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) : Phase → Phase → ℝ :=
  fun z z' => ∫ r in (0 : ℝ)..s, farCutKernel α f Φ r z z'

/-! ## Bounded-kernel helpers -/

/-- A uniformly bounded kernel on a probability space is Hilbert--Schmidt. -/
lemma isHilbertSchmidtKernel_of_ae_abs_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {K : X → X → ℝ} {M : ℝ}
    (hmeas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ))
    (hbound : ∀ z z', |K z z'| ≤ M) :
    IsHilbertSchmidtKernel μ K := by
  haveI : IsProbabilityMeasure (μ.prod μ) :=
    Measure.prod.instIsProbabilityMeasure μ μ
  refine MemLp.of_bound hmeas M ?_
  filter_upwards with p
  simpa [Function.uncurry, Real.norm_eq_abs] using hbound p.1 p.2

/-- The `L²` Hilbert--Schmidt kernel norm of a uniformly bounded kernel on a
probability space is at most the bound. -/
lemma kernelHSNorm_le_of_abs_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {K : X → X → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hK : IsHilbertSchmidtKernel μ K)
    (hbound : ∀ z z', |K z z'| ≤ M) :
    kernelHSNorm μ K ≤ M := by
  haveI : IsProbabilityMeasure (μ.prod μ) :=
    Measure.prod.instIsProbabilityMeasure μ μ
  have hint : Integrable (fun p : X × X => K p.1 p.2 ^ 2) (μ.prod μ) := by
    simpa [Function.uncurry] using hK.integrable_sq
  have hconst : Integrable (fun _ : X × X => M ^ 2) (μ.prod μ) := integrable_const _
  have hle : ∫ p : X × X, K p.1 p.2 ^ 2 ∂(μ.prod μ) ≤
      ∫ _p : X × X, M ^ 2 ∂(μ.prod μ) := by
    refine integral_mono hint hconst ?_
    intro p
    dsimp only
    rw [← sq_abs (K p.1 p.2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbound p.1 p.2) 2
  have hmass : ∫ _p : X × X, (M ^ 2 : ℝ) ∂(μ.prod μ) = M ^ 2 := by
    simp
  rw [kernelHSNorm, kernelHSNormSq]
  calc Real.sqrt (∫ p : X × X, K p.1 p.2 ^ 2 ∂(μ.prod μ))
      ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt (by rwa [hmass] at hle)
    _ = M := Real.sqrt_sq hM

/-! ## Measurability of the pieces -/

/-- A function continuous on the profile strip is a.e. strongly measurable for
`(volume.restrict (Ioc 0 s)) × (μ₀ × μ₀)` when `s ∈ profileTimeInterval T`. -/
lemma aeStronglyMeasurable_Ioc_prod_of_continuousOn
    {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {g : ℝ × (Phase × Phase) → ℝ}
    (hg : ContinuousOn g (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase)))) :
    AEStronglyMeasurable g
      ((volume.restrict (Set.Ioc 0 s)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
  let ρ : Measure (Phase × Phase) := (vlasovMeasure f 0).prod (vlasovMeasure f 0)
  let μ3 : Measure (ℝ × (Phase × Phase)) := volume.prod ρ
  let S3 : Set (ℝ × (Phase × Phase)) :=
    profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))
  have hS3meas : MeasurableSet S3 := measurableSet_Icc.prod MeasurableSet.univ
  have hAE : AEStronglyMeasurable g (μ3.restrict S3) := hg.aestronglyMeasurable hS3meas
  have htarget : (volume.restrict (Set.Ioc 0 s)).prod ρ =
      μ3.restrict ((Set.Ioc 0 s) ×ˢ (univ : Set (Phase × Phase))) := by
    simpa only [μ3, ρ] using
      (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := ρ) (Set.Ioc 0 s))
  have hsub : ((Set.Ioc 0 s) ×ˢ (univ : Set (Phase × Phase))) ⊆ S3 := by
    intro q hq
    exact ⟨⟨hq.1.1.le, hq.1.2.trans hs.2⟩, mem_univ _⟩
  rw [htarget]
  exact hAE.mono_measure (Measure.restrict_mono_set μ3 hsub)

/-- Measurability of an interval integral of a jointly a.e.-strongly-measurable
kernel. -/
lemma aeStronglyMeasurable_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    {g : ℝ × (Phase × Phase) → ℝ}
    (hg : AEStronglyMeasurable g
      ((volume.restrict (Set.uIoc a b)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0)))) :
    AEStronglyMeasurable
      (fun p : Phase × Phase => ∫ r in a..b, g (r, p.1, p.2))
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  let ρ : Measure (Phase × Phase) := (vlasovMeasure f 0).prod (vlasovMeasure f 0)
  let μt : Measure ℝ := volume.restrict (Set.uIoc a b)
  have hg' : AEStronglyMeasurable
      (fun z : (Phase × Phase) × ℝ => g z.swap) (ρ.prod μt) := by
    have h := hg.prod_swap (μ := ρ) (ν := μt)
    simpa only [ρ, μt] using h
  have hint := hg'.integral_prod_right'
  have hcongr : (fun p : Phase × Phase => ∫ r in a..b, g (r, p.1, p.2)) =
      (fun p : Phase × Phase =>
        ∫ y : ℝ, (fun z : (Phase × Phase) × ℝ => g z.swap) (p, y) ∂μt) := by
    funext p
    show (∫ r in a..b, g (r, p.1, p.2)) = ∫ y : ℝ, g (y, p.1, p.2) ∂μt
    rw [show μt = volume.restrict (Set.Ioc a b) from by
      simp [μt, Set.uIoc_of_le hab]]
    rw [← intervalIntegral.integral_of_le hab]
  rw [hcongr]
  simpa only [ρ, μt] using hint

/-- On the profile time interval the relative distance is continuous. -/
lemma continuousOn_relDistance
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ) :
    ContinuousOn (fun q : ℝ × (Phase × Phase) => relDistance Φ q.1 q.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) := by
  let S2 : Set (ℝ × Phase) := profileTimeInterval T ×ˢ (univ : Set Phase)
  let S3 : Set (ℝ × (Phase × Phase)) :=
    profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))
  have hΦC : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2) S2 :=
    hframe.characteristics.contDiffOn.continuousOn
  have hproj1 : ContinuousOn (fun q : ℝ × (Phase × Phase) => (q.1, q.2.1)) S3 :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
  have hproj1_map : MapsTo (fun q : ℝ × (Phase × Phase) => (q.1, q.2.1)) S3 S2 :=
    fun q hq => ⟨hq.1, mem_univ _⟩
  have hproj2 : ContinuousOn (fun q : ℝ × (Phase × Phase) => (q.1, q.2.2)) S3 :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
  have hproj2_map : MapsTo (fun q : ℝ × (Phase × Phase) => (q.1, q.2.2)) S3 S2 :=
    fun q hq => ⟨hq.1, mem_univ _⟩
  have hp1 : ContinuousOn (fun q : ℝ × (Phase × Phase) => position (Φ q.1 0 q.2.1)) S3 :=
    continuous_fst.comp_continuousOn (hΦC.comp hproj1 hproj1_map)
  have hp2 : ContinuousOn (fun q : ℝ × (Phase × Phase) => position (Φ q.1 0 q.2.2)) S3 :=
    continuous_fst.comp_continuousOn (hΦC.comp hproj2 hproj2_map)
  simpa [relDistance, relPosition] using (hp1.sub hp2).norm

/-- The centring kernel is continuous on the profile strip. -/
lemma continuousOn_centringPulledBackKernel
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ) :
    ContinuousOn
      (fun q : ℝ × (Phase × Phase) =>
        centringPulledBackKernel α f Φ q.1 q.2.1 q.2.2)
      (profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))) := by
  let S2 : Set (ℝ × Phase) := profileTimeInterval T ×ˢ (univ : Set Phase)
  let S3 : Set (ℝ × (Phase × Phase)) :=
    profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))
  have hΦC : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2) S2 :=
    hframe.characteristics.contDiffOn.continuousOn
  have hproj1 : ContinuousOn (fun q : ℝ × (Phase × Phase) => (q.1, q.2.1)) S3 :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
  have hproj1_map : MapsTo (fun q : ℝ × (Phase × Phase) => (q.1, q.2.1)) S3 S2 :=
    fun q hq => ⟨hq.1, mem_univ _⟩
  have hΦz : ContinuousOn (fun q : ℝ × (Phase × Phase) => Φ q.1 0 q.2.1) S3 :=
    hΦC.comp hproj1 hproj1_map
  have hmapVel : ContinuousOn (fun q : ℝ × (Phase × Phase) => (q.1, Φ q.1 0 q.2.1)) S3 :=
    continuousOn_fst.prodMk hΦz
  have hmapVel_map : MapsTo
      (fun q : ℝ × (Phase × Phase) => (q.1, Φ q.1 0 q.2.1)) S3 S2 :=
    fun q hq => ⟨hq.1, mem_univ _⟩
  have hvelC : ContinuousOn
      (fun q : ℝ × (Phase × Phase) => velocityScore f q.1 (Φ q.1 0 q.2.1)) S3 :=
    (pr_score_continuousOn hbase.toC2).comp hmapVel hmapVel_map
  have hmapField : ContinuousOn
      (fun q : ℝ × (Phase × Phase) => (q.1, position (Φ q.1 0 q.2.1))) S3 :=
    continuousOn_fst.prodMk (continuous_fst.comp_continuousOn hΦz)
  have hmapField_map : MapsTo
      (fun q : ℝ × (Phase × Phase) => (q.1, position (Φ q.1 0 q.2.1))) S3
      (profileTimeInterval T ×ˢ (univ : Set Pos)) :=
    fun q hq => ⟨hq.1, mem_univ _⟩
  have hfieldC : ContinuousOn
      (fun q : ℝ × (Phase × Phase) =>
        rieszField α f q.1 (position (Φ q.1 0 q.2.1))) S3 :=
    (rieszField_continuousOn hα hbase).comp hmapField hmapField_map
  have hinner : ContinuousOn (fun q : ℝ × (Phase × Phase) =>
      ⟪velocityScore f q.1 (Φ q.1 0 q.2.1),
        rieszField α f q.1 (position (Φ q.1 0 q.2.1))⟫_ℝ) S3 :=
    ContinuousOn.inner (𝕜 := ℝ) hvelC hfieldC
  change ContinuousOn (fun q : ℝ × (Phase × Phase) =>
    -⟪velocityScore f q.1 (Φ q.1 0 q.2.1),
      rieszField α f q.1 (position (Φ q.1 0 q.2.1))⟫_ℝ) S3
  exact hinner.neg

lemma aeStronglyMeasurable_centringPulledBackKernel
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        centringPulledBackKernel α f Φ q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.Ioc 0 s)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) :=
  aeStronglyMeasurable_Ioc_prod_of_continuousOn hs
    (continuousOn_centringPulledBackKernel hbase hα hframe)

/-- Joint a.e. strong measurability of the raw attraction kernel. -/
lemma aeStronglyMeasurable_rawPulledBackKernel
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        rawPulledBackKernel α f Φ q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.Ioc 0 s)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [hs.1, hs.2]⟩
  have hpb : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => pulledBackKernel α f Φ q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc 0 s)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) :=
    aeStronglyMeasurable_pulledBackKernel_joint hbase hα hframe h0 hs
  rw [Set.uIoc_of_le hs.1] at hpb
  have hcent := aeStronglyMeasurable_centringPulledBackKernel hbase hα hframe hs
  have hsub := hpb.sub hcent
  refine hsub.congr (Filter.Eventually.of_forall fun q => ?_)
  have h := pulledBackKernel_eq_raw_add_centring α f Φ q.1 q.2.1 q.2.2
  simp only [Pi.sub_apply]
  rw [h]
  ring

/-- Joint a.e. strong measurability of the far-field cut of the raw kernel. -/
lemma aeStronglyMeasurable_farCutKernel
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        farCutKernel α f Φ q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.Ioc 0 s)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
  let ρ : Measure (Phase × Phase) := (vlasovMeasure f 0).prod (vlasovMeasure f 0)
  have hraw := aeStronglyMeasurable_rawPulledBackKernel hbase hα hframe hs
  have hrel : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => relDistance Φ q.1 q.2)
      ((volume.restrict (Set.Ioc 0 s)).prod ρ) :=
    aeStronglyMeasurable_Ioc_prod_of_continuousOn hs (continuousOn_relDistance hframe)
  let hreal : ℝ → ℝ := fun r => if 1 < r then (1 : ℝ) else 0
  have hh : Measurable hreal := by
    have hset : MeasurableSet {r : ℝ | 1 < r} := measurableSet_Ioi
    exact Measurable.ite hset measurable_const measurable_const
  have hind : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => hreal (relDistance Φ q.1 q.2))
      ((volume.restrict (Set.Ioc 0 s)).prod ρ) :=
    (hh.comp_aemeasurable hrel.aemeasurable).aestronglyMeasurable
  have hmul := hraw.mul hind
  refine hmul.congr (Filter.Eventually.of_forall fun q => ?_)
  simp only [Pi.mul_apply]
  unfold farCutKernel
  by_cases h : 1 < relDistance Φ q.1 q.2
  · have hmem : (q.2.1, q.2.2) ∈ {p : Phase × Phase | 1 < relDistance Φ q.1 p} := h
    rw [Set.indicator_of_mem hmem]
    simp [hreal, h]
  · have hmem : (q.2.1, q.2.2) ∉ {p : Phase × Phase | 1 < relDistance Φ q.1 p} := h
    rw [Set.indicator_of_notMem hmem]
    simp [hreal, h]

/-! ## Pointwise bounds -/

/-- Pointwise bound of the centring kernel from the bounded score and field. -/
lemma abs_centringPulledBackKernel_le
    {Φ : ℝ → ℝ → Phase → Phase} {r : ℝ} (z z' : Phase) {B E : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ z : Phase, ‖velocityScore f r z‖ ≤ B)
    (hE : ∀ x : Pos, ‖rieszField α f r x‖ ≤ E) :
    |centringPulledBackKernel α f Φ r z z'| ≤ B * E := by
  unfold centringPulledBackKernel
  rw [abs_neg]
  calc |⟪velocityScore f r (Φ r 0 z),
        rieszField α f r (position (Φ r 0 z))⟫_ℝ|
      ≤ ‖velocityScore f r (Φ r 0 z)‖ * ‖rieszField α f r (position (Φ r 0 z))‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ B * E :=
        mul_le_mul (hB _) (hE _) (norm_nonneg _) hB0

/-- Pointwise bound of the far-field cut: on `|x - x'| > 1` the Riesz kernel
is bounded by `1`. -/
lemma abs_farCutKernel_le
    {Φ : ℝ → ℝ → Phase → Phase} {r : ℝ} (hα : IsRieszExponent α) (z z' : Phase) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ z : Phase, ‖velocityScore f r z‖ ≤ B) :
    |farCutKernel α f Φ r z z'| ≤ B := by
  unfold farCutKernel rawPulledBackKernel
  by_cases h : 1 < relDistance Φ r (z, z')
  · have hmem : (z, z') ∈ {p : Phase × Phase | 1 < relDistance Φ r p} := h
    rw [Set.indicator_of_mem hmem, mul_one]
    have hx : 1 ≤ ‖position (Φ r 0 z) - position (Φ r 0 z')‖ := by
      simpa [relDistance, relPosition] using le_of_lt h
    have hKle : ‖rieszKernel α (position (Φ r 0 z) - position (Φ r 0 z'))‖ ≤ 1 := by
      have h1 := pr_norm_riesz_le hα (position (Φ r 0 z) - position (Φ r 0 z'))
      have h2 : ‖position (Φ r 0 z) - position (Φ r 0 z')‖ ^ (-α) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith [hα.one_lt])
      exact h1.trans h2
    calc |⟪velocityScore f r (Φ r 0 z),
          rieszKernel α (position (Φ r 0 z) - position (Φ r 0 z'))⟫_ℝ|
        ≤ ‖velocityScore f r (Φ r 0 z)‖ *
            ‖rieszKernel α (position (Φ r 0 z) - position (Φ r 0 z'))‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ B * 1 := mul_le_mul (hB _) hKle (norm_nonneg _) hB0
      _ = B := mul_one B
  · have hmem : (z, z') ∉ {p : Phase × Phase | 1 < relDistance Φ r p} := h
    rw [Set.indicator_of_notMem hmem, mul_zero, abs_zero]
    exact hB0

/-- Pointwise bound of the time-integrated centring kernel on `[0,s]`. -/
lemma abs_timeIntegratedCentring_le
    {Φ : ℝ → ℝ → Phase → Phase} {B E : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ r ∈ profileTimeInterval T, ∀ z : Phase, ‖velocityScore f r z‖ ≤ B)
    (hE : ∀ r ∈ profileTimeInterval T, ∀ x : Pos, ‖rieszField α f r x‖ ≤ E)
    {s : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ T + 1) (z z' : Phase) :
    |timeIntegratedCentring α f Φ s z z'| ≤ (B * E) * s := by
  unfold timeIntegratedCentring
  have hnorm : ‖∫ r in (0 : ℝ)..s,
      centringPulledBackKernel α f Φ r z z'‖ ≤ (B * E) * |s - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro r hr
    rw [Set.uIoc_of_le hs0] at hr
    have hrmem : r ∈ profileTimeInterval T := ⟨hr.1.le, hr.2.trans hsT⟩
    have hle := abs_centringPulledBackKernel_le (f := f) (α := α)
      (Φ := Φ) (r := r) z z' hB0 (hB r hrmem) (hE r hrmem)
    simpa [Real.norm_eq_abs] using hle
  simpa [sub_zero, abs_of_nonneg hs0, Real.norm_eq_abs] using hnorm

/-- Pointwise bound of the time-integrated far-field kernel on `[0,s]`. -/
lemma abs_timeIntegratedFar_le
    {Φ : ℝ → ℝ → Phase → Phase} (hα : IsRieszExponent α) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ r ∈ profileTimeInterval T, ∀ z : Phase, ‖velocityScore f r z‖ ≤ B)
    {s : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ T + 1) (z z' : Phase) :
    |timeIntegratedFar α f Φ s z z'| ≤ B * s := by
  unfold timeIntegratedFar
  have hnorm : ‖∫ r in (0 : ℝ)..s, farCutKernel α f Φ r z z'‖ ≤ B * |s - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro r hr
    rw [Set.uIoc_of_le hs0] at hr
    have hrmem : r ∈ profileTimeInterval T := ⟨hr.1.le, hr.2.trans hsT⟩
    have hle := abs_farCutKernel_le (f := f) (Φ := Φ) hα z z' (r := r) hB0 (hB r hrmem)
    simpa [Real.norm_eq_abs] using hle
  simpa [sub_zero, abs_of_nonneg hs0, Real.norm_eq_abs] using hnorm

/-! ## Main bounds for the centring term and the far field -/

/-- The time-integrated centring kernel over `[0,s]` is Hilbert--Schmidt with
`L²(μ₀ ⊗ μ₀)` norm at most `B E s` (uniform in `s ∈ [0,t]`). -/
theorem centringPulledBackKernel_timeIntegrated_bound
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0 : ℝ) t,
      IsHilbertSchmidtKernel (vlasovMeasure f 0)
        (timeIntegratedCentring α f Φ s) ∧
      kernelHSNorm (vlasovMeasure f 0) (timeIntegratedCentring α f Φ s) ≤ C * s := by
  obtain ⟨B, hB0, hB⟩ := pr_score_bound hbase.toC2
  obtain ⟨E, hE0, hE⟩ := pr_field_bounded hbase.toC2
  refine ⟨B * E, mul_nonneg hB0 hE0, fun s hs => ?_⟩
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    isProbabilityMeasure_vlasovMeasure_zero hbase
  have hsmem : s ∈ profileTimeInterval T := ⟨hs.1, hs.2.trans ht.2⟩
  have hcentAE := aeStronglyMeasurable_centringPulledBackKernel hbase hα hframe hsmem
  have hIntAE : AEStronglyMeasurable
      (fun p : Phase × Phase =>
        ∫ r in (0 : ℝ)..s, centringPulledBackKernel α f Φ r p.1 p.2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
    have h := hcentAE
    rw [← Set.uIoc_of_le hs.1] at h
    exact aeStronglyMeasurable_intervalIntegral hs.1 h
  have hbound : ∀ z z', |timeIntegratedCentring α f Φ s z z'| ≤ (B * E) * s :=
    fun z z' => abs_timeIntegratedCentring_le (f := f) (α := α) (Φ := Φ)
      hB0 hB hE hs.1 hsmem.2 z z'
  have hK : IsHilbertSchmidtKernel (vlasovMeasure f 0)
      (timeIntegratedCentring α f Φ s) :=
    isHilbertSchmidtKernel_of_ae_abs_le hIntAE hbound
  refine ⟨hK, ?_⟩
  exact kernelHSNorm_le_of_abs_le (mul_nonneg (mul_nonneg hB0 hE0) hs.1) hK hbound

/-- The time-integrated far-field kernel (`|x| > 1`) over `[0,s]` is
Hilbert--Schmidt with `L²(μ₀ ⊗ μ₀)` norm at most `B s`. -/
theorem farCutKernel_timeIntegrated_bound
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0 : ℝ) t,
      IsHilbertSchmidtKernel (vlasovMeasure f 0)
        (timeIntegratedFar α f Φ s) ∧
      kernelHSNorm (vlasovMeasure f 0) (timeIntegratedFar α f Φ s) ≤ C * s := by
  obtain ⟨B, hB0, hB⟩ := pr_score_bound hbase.toC2
  refine ⟨B, hB0, fun s hs => ?_⟩
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    isProbabilityMeasure_vlasovMeasure_zero hbase
  have hsmem : s ∈ profileTimeInterval T := ⟨hs.1, hs.2.trans ht.2⟩
  have hfarAE := aeStronglyMeasurable_farCutKernel hbase hα hframe hsmem
  have hIntAE : AEStronglyMeasurable
      (fun p : Phase × Phase =>
        ∫ r in (0 : ℝ)..s, farCutKernel α f Φ r p.1 p.2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
    have h := hfarAE
    rw [← Set.uIoc_of_le hs.1] at h
    exact aeStronglyMeasurable_intervalIntegral hs.1 h
  have hbound : ∀ z z', |timeIntegratedFar α f Φ s z z'| ≤ B * s :=
    fun z z' => abs_timeIntegratedFar_le (f := f) (α := α) (Φ := Φ)
      hα hB0 hB hs.1 hsmem.2 z z'
  have hK : IsHilbertSchmidtKernel (vlasovMeasure f 0)
      (timeIntegratedFar α f Φ s) :=
    isHilbertSchmidtKernel_of_ae_abs_le hIntAE hbound
  refine ⟨hK, ?_⟩
  exact kernelHSNorm_le_of_abs_le (mul_nonneg hB0 hs.1) hK hbound

/-- Combined bounded-kernel bound for the centring term plus the far field
(`|x| > 1`), with a single constant. -/
theorem farCentring_timeIntegrated_bound
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0 : ℝ) t,
      IsHilbertSchmidtKernel (vlasovMeasure f 0)
        (fun z z' => timeIntegratedFar α f Φ s z z' +
          timeIntegratedCentring α f Φ s z z') ∧
      kernelHSNorm (vlasovMeasure f 0)
        (fun z z' => timeIntegratedFar α f Φ s z z' +
          timeIntegratedCentring α f Φ s z z') ≤ C * s := by
  obtain ⟨B, hB0, hB⟩ := pr_score_bound hbase.toC2
  obtain ⟨E, hE0, hE⟩ := pr_field_bounded hbase.toC2
  refine ⟨B + B * E, add_nonneg hB0 (mul_nonneg hB0 hE0), fun s hs => ?_⟩
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    isProbabilityMeasure_vlasovMeasure_zero hbase
  have hsmem : s ∈ profileTimeInterval T := ⟨hs.1, hs.2.trans ht.2⟩
  have hfarAE := aeStronglyMeasurable_farCutKernel hbase hα hframe hsmem
  have hcentAE := aeStronglyMeasurable_centringPulledBackKernel hbase hα hframe hsmem
  have hfarAE' := hfarAE
  have hcentAE' := hcentAE
  rw [← Set.uIoc_of_le hs.1] at hfarAE' hcentAE'
  have hInt1 : AEStronglyMeasurable
      (fun p : Phase × Phase =>
        ∫ r in (0 : ℝ)..s, farCutKernel α f Φ r p.1 p.2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    aeStronglyMeasurable_intervalIntegral hs.1 hfarAE'
  have hInt2 : AEStronglyMeasurable
      (fun p : Phase × Phase =>
        ∫ r in (0 : ℝ)..s, centringPulledBackKernel α f Φ r p.1 p.2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    aeStronglyMeasurable_intervalIntegral hs.1 hcentAE'
  have hsum : AEStronglyMeasurable
      (fun p : Phase × Phase =>
        (∫ r in (0 : ℝ)..s, farCutKernel α f Φ r p.1 p.2) +
        (∫ r in (0 : ℝ)..s, centringPulledBackKernel α f Φ r p.1 p.2))
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
    refine (hInt1.add hInt2).congr (Filter.Eventually.of_forall fun p => ?_)
    simp [Pi.add_apply]
  have hIntAE : AEStronglyMeasurable
      (Function.uncurry (fun z z' =>
        timeIntegratedFar α f Φ s z z' + timeIntegratedCentring α f Φ s z z'))
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
    have hfun : Function.uncurry (fun z z' =>
        timeIntegratedFar α f Φ s z z' + timeIntegratedCentring α f Φ s z z') =
        (fun p : Phase × Phase =>
          (∫ r in (0 : ℝ)..s, farCutKernel α f Φ r p.1 p.2) +
          (∫ r in (0 : ℝ)..s, centringPulledBackKernel α f Φ r p.1 p.2)) := by
      funext p
      rfl
    rw [hfun]
    exact hsum
  have hbound : ∀ z z',
      |timeIntegratedFar α f Φ s z z' + timeIntegratedCentring α f Φ s z z'| ≤
        (B + B * E) * s := by
    intro z z'
    have hfar := abs_timeIntegratedFar_le (f := f) (α := α) (Φ := Φ)
      hα hB0 hB hs.1 hsmem.2 z z'
    have hcent := abs_timeIntegratedCentring_le (f := f) (α := α) (Φ := Φ)
      hB0 hB hE hs.1 hsmem.2 z z'
    calc |timeIntegratedFar α f Φ s z z' + timeIntegratedCentring α f Φ s z z'|
        ≤ |timeIntegratedFar α f Φ s z z'| +
            |timeIntegratedCentring α f Φ s z z'| := abs_add_le _ _
      _ ≤ B * s + (B * E) * s := add_le_add hfar hcent
      _ = (B + B * E) * s := by ring
  have hK : IsHilbertSchmidtKernel (vlasovMeasure f 0)
      (fun z z' => timeIntegratedFar α f Φ s z z' +
        timeIntegratedCentring α f Φ s z z') :=
    isHilbertSchmidtKernel_of_ae_abs_le hIntAE hbound
  refine ⟨hK, ?_⟩
  exact kernelHSNorm_le_of_abs_le (mul_nonneg (add_nonneg hB0 (mul_nonneg hB0 hE0)) hs.1)
    hK hbound

/-- Direct `hFar` input for `ShellSum.shellKernelBound_of_shell_decomposition`:
the sum kernel `F r z z' = farCutKernel r z z' + centringPulledBackKernel r z z'`
has time-integrated `L²(μ₀ ⊗ μ₀)` norm at most `C s` on `[0,s]`. -/
theorem farCentring_timeIntegratedKernel_bound
    (hbase : BaseProfile α T f) (hα : IsRieszExponent α)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (0 : ℝ) t,
      IsHilbertSchmidtKernel (vlasovMeasure f 0)
        (timeIntegratedKernel
          (fun r z z' => farCutKernel α f Φ r z z' +
            centringPulledBackKernel α f Φ r z z') 0 s) ∧
      kernelHSNorm (vlasovMeasure f 0)
        (timeIntegratedKernel
          (fun r z z' => farCutKernel α f Φ r z z' +
            centringPulledBackKernel α f Φ r z z') 0 s) ≤ C * s := by
  obtain ⟨B, hB0, hB⟩ := pr_score_bound hbase.toC2
  obtain ⟨E, hE0, hE⟩ := pr_field_bounded hbase.toC2
  refine ⟨B + B * E, add_nonneg hB0 (mul_nonneg hB0 hE0), fun s hs => ?_⟩
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    isProbabilityMeasure_vlasovMeasure_zero hbase
  have hsmem : s ∈ profileTimeInterval T := ⟨hs.1, hs.2.trans ht.2⟩
  let F : ℝ → Phase → Phase → ℝ := fun r z z' =>
    farCutKernel α f Φ r z z' + centringPulledBackKernel α f Φ r z z'
  have hfarAE := aeStronglyMeasurable_farCutKernel hbase hα hframe hsmem
  have hcentAE := aeStronglyMeasurable_centringPulledBackKernel hbase hα hframe hsmem
  have hFAE : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => F q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.Ioc 0 s)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
    have h := hfarAE.add hcentAE
    refine h.congr (Filter.Eventually.of_forall fun q => ?_)
    simp only [Pi.add_apply, F]
  have hFAE' := hFAE
  rw [← Set.uIoc_of_le hs.1] at hFAE'
  have hIntAE : AEStronglyMeasurable
      (fun p : Phase × Phase =>
        ∫ r in (0 : ℝ)..s, F r p.1 p.2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    aeStronglyMeasurable_intervalIntegral hs.1 hFAE'
  have hbound : ∀ z z',
      |timeIntegratedKernel F 0 s z z'| ≤ (B + B * E) * s := by
    intro z z'
    unfold timeIntegratedKernel
    have hnorm : ‖∫ r in (0 : ℝ)..s, F r z z'‖ ≤
        (B + B * E) * |s - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
      intro r hr
      rw [Set.uIoc_of_le hs.1] at hr
      have hrmem : r ∈ profileTimeInterval T := ⟨hr.1.le, hr.2.trans hsmem.2⟩
      have hfar := abs_farCutKernel_le (f := f) (Φ := Φ) hα z z' (r := r)
        hB0 (hB r hrmem)
      have hcent := abs_centringPulledBackKernel_le (f := f) (α := α) (Φ := Φ)
        (r := r) z z' hB0 (hB r hrmem) (hE r hrmem)
      show ‖F r z z'‖ ≤ B + B * E
      have hF : ‖F r z z'‖ = |F r z z'| := Real.norm_eq_abs _
      rw [hF]
      dsimp only [F]
      calc |farCutKernel α f Φ r z z' +
            centringPulledBackKernel α f Φ r z z'|
          ≤ |farCutKernel α f Φ r z z'| +
              |centringPulledBackKernel α f Φ r z z'| := abs_add_le _ _
        _ ≤ B + B * E := add_le_add hfar hcent
    simpa [sub_zero, abs_of_nonneg hs.1, Real.norm_eq_abs] using hnorm
  have hK : IsHilbertSchmidtKernel (vlasovMeasure f 0)
      (timeIntegratedKernel F 0 s) :=
    isHilbertSchmidtKernel_of_ae_abs_le hIntAE hbound
  refine ⟨hK, ?_⟩
  exact kernelHSNorm_le_of_abs_le (mul_nonneg (add_nonneg hB0 (mul_nonneg hB0 hE0)) hs.1)
    hK hbound

end RieszChaos.ProofsB
