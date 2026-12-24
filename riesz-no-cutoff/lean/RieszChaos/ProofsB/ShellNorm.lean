module

public import RieszChaos.Setting.Linearised
public import RieszChaos.Proofs.SchurOperator
public import RieszChaos.Proofs.Centring
public import RieszChaos.Proofs.PulledBackContinuity
public import RieszChaos.ProofsB.TimeIntegralKernel
public import RieszChaos.ProofsB.ShellNormFar
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# `ShellNorm`: the `L²(μ₀ ⊗ μ₀)` bound for time-integrated dyadic shell kernels

This module proves the `ShellNorm` step of the shell estimate of TeX
383--455: on the dyadic shell `2^{-j-1} < |x_t(z) - x_t(z')| ≤ 2^{-j}`
the raw attraction kernel `⟪ψ_t, K(x_t(z)-x_t(z'))⟫` is bounded by
`C 2^{α j}` and the double time integral of the two-visit probability is
`O(s 2^{-4j})`, so the time integral over `[0,s]` has `L²(μ₀⊗μ₀)` norm at
most `C √s 2^{-j(2-α)}`.  The centring term and the region `|x| ≥ 1` are
left to the bounded-kernel part (`ShellNorm` far field).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-! ## Shell sets and indicators (shared kernel definitions come from `ShellNormFar`) -/

/-- The dyadic shell set `a/2 < |x_t(z) - x_t(z')| ≤ a`. -/
def shellSet (Φ : ℝ → ℝ → Phase → Phase) (a t : ℝ) : Set (Phase × Phase) :=
  {p | a / 2 < relDistance Φ t p ∧ relDistance Φ t p ≤ a}

/-- The one-time ball set `|x_t(z) - x_t(z')| ≤ a`. -/
def ballSet (Φ : ℝ → ℝ → Phase → Phase) (a t : ℝ) : Set (Phase × Phase) :=
  {p | relDistance Φ t p ≤ a}

/-- The two-visit set `|x_t(z) - x_t(z')| ≤ a` at times `t` and `t'`. -/
def ballVisitSet (Φ : ℝ → ℝ → Phase → Phase) (a t t' : ℝ) : Set (Phase × Phase) :=
  {p | relDistance Φ t p ≤ a ∧ relDistance Φ t' p ≤ a}

lemma ballVisitSet_eq_inter (Φ : ℝ → ℝ → Phase → Phase) (a t t' : ℝ) :
    ballVisitSet Φ a t t' = ballSet Φ a t ∩ ballSet Φ a t' := rfl

/-- The indicator of the one-time ball `|x_t(z)-x_t(z')| ≤ a`. -/
noncomputable def visitIndicator (Φ : ℝ → ℝ → Phase → Phase) (a : ℝ) (t : ℝ)
    (p : Phase × Phase) : ℝ :=
  Set.indicator (ballSet Φ a t) (fun _ => (1 : ℝ)) p

/-- The ball indicator takes values in `[0,1]`. -/
lemma abs_visitIndicator_le_one (Φ : ℝ → ℝ → Phase → Phase) (a t : ℝ) (p : Phase × Phase) :
    |visitIndicator Φ a t p| ≤ 1 := by
  unfold visitIndicator
  by_cases h : p ∈ ballSet Φ a t
  · rw [Set.indicator_of_mem h]; simp
  · rw [Set.indicator_of_notMem h]; simp

/-- The ball indicator is nonnegative. -/
lemma visitIndicator_nonneg (Φ : ℝ → ℝ → Phase → Phase) (a t : ℝ) (p : Phase × Phase) :
    0 ≤ visitIndicator Φ a t p := by
  unfold visitIndicator
  by_cases h : p ∈ ballSet Φ a t
  · rw [Set.indicator_of_mem h]; norm_num
  · rw [Set.indicator_of_notMem h]

/-- The shell indicator takes values in `[0,1]`. -/
lemma abs_shellIndicator_le_one (Φ : ℝ → ℝ → Phase → Phase) (a t : ℝ) (p : Phase × Phase) :
    |Set.indicator (shellSet Φ a t) (fun _ => (1 : ℝ)) p| ≤ 1 := by
  by_cases h : p ∈ shellSet Φ a t
  · rw [Set.indicator_of_mem h]; simp
  · rw [Set.indicator_of_notMem h]; simp

/-- The raw attraction kernel cut to the shell `a/2 < |x_t(z)-x_t(z')| ≤ a`. -/
noncomputable def shellCutKernel (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (a : ℝ) (t : ℝ) (z z' : Phase) : ℝ :=
  rawPulledBackKernel α f Φ t z z' *
    Set.indicator (shellSet Φ a t) (fun _ => (1 : ℝ)) (z, z')

/-! ## Measurability of the relative distance and shell sets -/

/-- A.e. strong measurability of the relative distance on
`(volume.restrict (Ioc 0 s)) × (μ₀ × μ₀)` for `s ∈ profileTimeInterval T`. -/
theorem aeStronglyMeasurable_relDistance (hframe : IsVlasovFrame α T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    AEStronglyMeasurable (fun q : ℝ × (Phase × Phase) => relDistance Φ q.1 q.2)
      ((volume.restrict (Set.Ioc 0 s)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
  let ρ : Measure (Phase × Phase) := (vlasovMeasure f 0).prod (vlasovMeasure f 0)
  let μ3 : Measure (ℝ × (Phase × Phase)) := volume.prod ρ
  let S3 : Set (ℝ × (Phase × Phase)) := profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))
  have hS3meas : MeasurableSet S3 := measurableSet_Icc.prod MeasurableSet.univ
  have hcont := continuousOn_relDistance (f := f) (T := T) (α := α) hframe
  have hae : AEMeasurable (fun q : ℝ × (Phase × Phase) => relDistance Φ q.1 q.2)
      (μ3.restrict S3) := hcont.aemeasurable hS3meas
  have htarget : (volume.restrict (Set.Ioc 0 s)).prod ρ =
      μ3.restrict ((Set.Ioc 0 s) ×ˢ (univ : Set (Phase × Phase))) := by
    simpa only [μ3, ρ] using
      (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := ρ) (Set.Ioc 0 s))
  have hsub : ((Set.Ioc 0 s) ×ˢ (univ : Set (Phase × Phase))) ⊆ S3 := by
    intro q hq
    exact ⟨⟨hq.1.1.le, hq.1.2.trans hs.2⟩, mem_univ _⟩
  rw [htarget]
  exact (hae.mono_measure (Measure.restrict_mono_set μ3 hsub)).aestronglyMeasurable

theorem aeStronglyMeasurable_shellIndicator (hframe : IsVlasovFrame α T f Φ)
    {a s : ℝ} (hs : s ∈ profileTimeInterval T) :
    AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        Set.indicator (shellSet Φ a q.1) (fun _ => (1 : ℝ)) q.2)
      ((volume.restrict (Set.Ioc 0 s)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
  have hrel := aeStronglyMeasurable_relDistance (f := f) (T := T) (α := α) hframe hs
  let hreal : ℝ → ℝ := fun r => if a / 2 < r ∧ r ≤ a then (1 : ℝ) else 0
  have hh : Measurable hreal := by
    have hset : MeasurableSet {r : ℝ | a / 2 < r ∧ r ≤ a} :=
      measurableSet_Ioi.inter measurableSet_Iic
    exact Measurable.ite hset measurable_const measurable_const
  have hcomp : AEMeasurable
      (fun q : ℝ × (Phase × Phase) => hreal (relDistance Φ q.1 q.2))
      ((volume.restrict (Set.Ioc 0 s)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) :=
    hh.comp_aemeasurable hrel.aemeasurable
  have hEq : (fun q : ℝ × (Phase × Phase) =>
        Set.indicator (shellSet Φ a q.1) (fun _ => (1 : ℝ)) q.2) =
      (fun q : ℝ × (Phase × Phase) => hreal (relDistance Φ q.1 q.2)) := by
    funext q
    by_cases h : a / 2 < relDistance Φ q.1 q.2 ∧ relDistance Φ q.1 q.2 ≤ a
    · have hmem : (q.2 : Phase × Phase) ∈ shellSet Φ a q.1 := h
      simp [hreal, shellSet, Set.indicator_of_mem, h]
    · have hmem : (q.2 : Phase × Phase) ∉ shellSet Φ a q.1 := h
      simp [hreal, shellSet, Set.indicator_of_notMem, h]
  rw [hEq]
  exact hcomp.aestronglyMeasurable


/-- Fixed-time continuity of the forward characteristic `z ↦ Φ_{t,0} z`. -/
theorem continuous_flow_space_fixed (hframe : IsVlasovFrame α T f Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Continuous (fun z : Phase => Φ t 0 z) := by
  rw [← continuousOn_univ]
  have hg : ContinuousOn (fun z : Phase => ((t : ℝ), z)) (univ : Set Phase) :=
    continuousOn_const.prodMk continuousOn_id
  have hm : MapsTo (fun z : Phase => ((t : ℝ), z)) (univ : Set Phase)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) := by
    intro z _; exact ⟨ht, mem_univ z⟩
  exact hframe.characteristics.contDiffOn.continuousOn.comp hg hm

/-- The one-time ball set is measurable at every time in the profile interval. -/
theorem measurableSet_ballSet (hframe : IsVlasovFrame α T f Φ)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (a : ℝ) :
    MeasurableSet (ballSet Φ a t) := by
  have hΦ : Continuous (fun z : Phase => Φ t 0 z) :=
    continuous_flow_space_fixed (f := f) (T := T) (α := α) hframe ht
  have hp1 : Continuous (fun p : Phase × Phase => position (Φ t 0 p.1)) :=
    (continuous_fst.comp hΦ).comp continuous_fst
  have hp2 : Continuous (fun p : Phase × Phase => position (Φ t 0 p.2)) :=
    (continuous_fst.comp hΦ).comp continuous_snd
  have hcont : Continuous (fun p : Phase × Phase => relDistance Φ t p) :=
    (hp1.sub hp2).norm
  exact isClosed_le hcont continuous_const |>.measurableSet

/-- The two-visit set is measurable at every pair of times in the profile
interval. -/
theorem measurableSet_ballVisitSet (hframe : IsVlasovFrame α T f Φ)
    {t t' : ℝ} (ht : t ∈ profileTimeInterval T) (ht' : t' ∈ profileTimeInterval T)
    (a : ℝ) : MeasurableSet (ballVisitSet Φ a t t') :=
  (measurableSet_ballSet (f := f) (T := T) (α := α) hframe ht a).inter
    (measurableSet_ballSet (f := f) (T := T) (α := α) hframe ht' a)

/-- Joint measurability of the one-time ball indicator on
`(Ioc 0 s) × (μ₀ × μ₀)`. -/
theorem aeStronglyMeasurable_visitIndicator (hframe : IsVlasovFrame α T f Φ)
    {a s : ℝ} (hs : s ∈ profileTimeInterval T) :
    AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => visitIndicator Φ a q.1 q.2)
      ((volume.restrict (Set.Ioc 0 s)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
  have hrel := aeStronglyMeasurable_relDistance (f := f) (T := T) (α := α) hframe hs
  let hreal : ℝ → ℝ := fun r => if r ≤ a then (1 : ℝ) else 0
  have hset : MeasurableSet {r : ℝ | r ≤ a} := measurableSet_Iic
  have hh : Measurable hreal :=
    Measurable.ite hset measurable_const measurable_const
  have hcomp : AEMeasurable
      (fun q : ℝ × (Phase × Phase) => hreal (relDistance Φ q.1 q.2))
      ((volume.restrict (Set.Ioc 0 s)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) :=
    hh.comp_aemeasurable hrel.aemeasurable
  have hEq : (fun q : ℝ × (Phase × Phase) => visitIndicator Φ a q.1 q.2) =
      (fun q : ℝ × (Phase × Phase) => hreal (relDistance Φ q.1 q.2)) := by
    funext q
    by_cases h : relDistance Φ q.1 q.2 ≤ a
    · have hmem : (q.2 : Phase × Phase) ∈ ballSet Φ a q.1 := h
      simp [hreal, ballSet, visitIndicator, Set.indicator_of_mem, h]
    · have hmem : (q.2 : Phase × Phase) ∉ ballSet Φ a q.1 := h
      simp [hreal, ballSet, visitIndicator, Set.indicator_of_notMem, h]
  rw [hEq]
  exact hcomp.aestronglyMeasurable

/-- Joint measurability of the raw attraction kernel
`(t,z,z') ↦ ⟪ψ_t(Φ_{t,0}z), K(x_t(z)-x_t(z'))⟫` on
`(Ioc 0 s) × (μ₀ × μ₀)`. -/
theorem aeStronglyMeasurable_rawPulledBackKernel_joint
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        rawPulledBackKernel α f Φ q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.Ioc 0 s)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
  let ρ : Measure (Phase × Phase) := (vlasovMeasure f 0).prod (vlasovMeasure f 0)
  let μ3 : Measure (ℝ × (Phase × Phase)) := volume.prod ρ
  let S3 : Set (ℝ × (Phase × Phase)) :=
    profileTimeInterval T ×ˢ (univ : Set (Phase × Phase))
  have hS3meas : MeasurableSet S3 := measurableSet_Icc.prod MeasurableSet.univ
  -- forward characteristic `(t,z) ↦ Φ_{t,0} z` is continuous on `S2`
  have hΦC2 : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    hframe.characteristics.contDiffOn.continuousOn
  have hproj1 : ContinuousOn (fun q : ℝ × (Phase × Phase) => (q.1, q.2.1)) S3 :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
  have hproj1_map : MapsTo (fun q : ℝ × (Phase × Phase) => (q.1, q.2.1)) S3
      (profileTimeInterval T ×ˢ (univ : Set Phase)) := by
    intro q hq; exact ⟨hq.1, mem_univ _⟩
  have hproj2 : ContinuousOn (fun q : ℝ × (Phase × Phase) => (q.1, q.2.2)) S3 :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
  have hproj2_map : MapsTo (fun q : ℝ × (Phase × Phase) => (q.1, q.2.2)) S3
      (profileTimeInterval T ×ˢ (univ : Set Phase)) := by
    intro q hq; exact ⟨hq.1, mem_univ _⟩
  have hΦzC : ContinuousOn (fun q : ℝ × (Phase × Phase) => Φ q.1 0 q.2.1) S3 :=
    hΦC2.comp hproj1 hproj1_map
  have hΦz'C : ContinuousOn (fun q : ℝ × (Phase × Phase) => Φ q.1 0 q.2.2) S3 :=
    hΦC2.comp hproj2 hproj2_map
  -- velocity score
  have hmapVel : ContinuousOn
      (fun q : ℝ × (Phase × Phase) => (q.1, Φ q.1 0 q.2.1)) S3 :=
    continuousOn_fst.prodMk hΦzC
  have hmapVel_map : MapsTo
      (fun q : ℝ × (Phase × Phase) => (q.1, Φ q.1 0 q.2.1)) S3
      (profileTimeInterval T ×ˢ (univ : Set Phase)) := by
    intro q hq; exact ⟨hq.1, mem_univ _⟩
  have hvelC : ContinuousOn
      (fun q : ℝ × (Phase × Phase) => velocityScore f q.1 (Φ q.1 0 q.2.1)) S3 :=
    (pr_score_continuousOn hbase.toC2).comp hmapVel hmapVel_map
  have hvelAE : AEMeasurable
      (fun q : ℝ × (Phase × Phase) => velocityScore f q.1 (Φ q.1 0 q.2.1))
      (μ3.restrict S3) :=
    hvelC.aemeasurable hS3meas
  -- Riesz kernel of the relative position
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
  have hinnerAE : AEMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        inner ℝ (velocityScore f q.1 (Φ q.1 0 q.2.1))
          (rieszKernel α (position (Φ q.1 0 q.2.1) - position (Φ q.1 0 q.2.2))))
      (μ3.restrict S3) :=
    hvelAE.inner hkerAE
  have hfun : (fun q : ℝ × (Phase × Phase) =>
        rawPulledBackKernel α f Φ q.1 q.2.1 q.2.2) =
      (fun q : ℝ × (Phase × Phase) =>
        inner ℝ (velocityScore f q.1 (Φ q.1 0 q.2.1))
          (rieszKernel α (position (Φ q.1 0 q.2.1) - position (Φ q.1 0 q.2.2)))) := by
    funext q; rfl
  have htarget : (volume.restrict (Set.Ioc 0 s)).prod ρ =
      μ3.restrict ((Set.Ioc 0 s) ×ˢ (univ : Set (Phase × Phase))) := by
    simpa only [μ3, ρ] using
      (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := ρ) (Set.Ioc 0 s))
  have hsub : ((Set.Ioc 0 s) ×ˢ (univ : Set (Phase × Phase))) ⊆ S3 := by
    intro q hq
    exact ⟨⟨hq.1.1.le, hq.1.2.trans hs.2⟩, mem_univ _⟩
  have hinnerAE' : AEMeasurable
      (fun q : ℝ × (Phase × Phase) =>
        inner ℝ (velocityScore f q.1 (Φ q.1 0 q.2.1))
          (rieszKernel α (position (Φ q.1 0 q.2.1) - position (Φ q.1 0 q.2.2))))
      ((volume.restrict (Set.Ioc 0 s)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
    rw [show (vlasovMeasure f 0).prod (vlasovMeasure f 0) = ρ from rfl, htarget]
    exact hinnerAE.mono_measure (Measure.restrict_mono_set μ3 hsub)
  rw [hfun]
  exact hinnerAE'.aestronglyMeasurable

/-- Joint measurability of the shell-cut raw kernel. -/
theorem aeStronglyMeasurable_shellCutKernel_joint
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {a s : ℝ} (hs : s ∈ profileTimeInterval T) :
    AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => shellCutKernel α f Φ a q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.Ioc 0 s)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
  have hraw := aeStronglyMeasurable_rawPulledBackKernel_joint
    (f := f) (T := T) (α := α) hbase hframe hs
  have hind := aeStronglyMeasurable_shellIndicator
    (f := f) (T := T) (α := α) hframe (a := a) hs
  have hEq : (fun q : ℝ × (Phase × Phase) =>
        shellCutKernel α f Φ a q.1 q.2.1 q.2.2) =
      (fun q : ℝ × (Phase × Phase) =>
        rawPulledBackKernel α f Φ q.1 q.2.1 q.2.2 *
          Set.indicator (shellSet Φ a q.1) (fun _ => (1 : ℝ)) q.2) := by
    funext q; rfl
  rw [hEq]
  exact hraw.mul hind


/-- For `t,t'` in the profile interval, the product of the two ball indicators
integrates to the two-visit `μ₀ ⊗ μ₀` measure. -/
theorem integral_visitIndicator_mul_eq_measureReal
    (hframe : IsVlasovFrame α T f Φ) {t t' : ℝ}
    (ht : t ∈ profileTimeInterval T) (ht' : t' ∈ profileTimeInterval T) (a : ℝ) :
    ∫ p : Phase × Phase,
        visitIndicator Φ a t p * visitIndicator Φ a t' p
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))
      = ((vlasovMeasure f 0).prod (vlasovMeasure f 0)).real
          (ballVisitSet Φ a t t') := by
  have hmeas : MeasurableSet (ballVisitSet Φ a t t') :=
    measurableSet_ballVisitSet (f := f) (T := T) (α := α) hframe ht ht' a
  have hEq : (fun p : Phase × Phase =>
        visitIndicator Φ a t p * visitIndicator Φ a t' p) =
      Set.indicator (ballVisitSet Φ a t t') (fun _ => (1 : ℝ)) := by
    funext p
    change visitIndicator Φ a t p * visitIndicator Φ a t' p =
      Set.indicator (ballVisitSet Φ a t t') (fun _ => (1 : ℝ)) p
    by_cases h : p ∈ ballVisitSet Φ a t t'
    · rw [Set.indicator_of_mem h]
      have h1 : p ∈ ballSet Φ a t := h.1
      have h2 : p ∈ ballSet Φ a t' := h.2
      simp [visitIndicator, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · rw [Set.indicator_of_notMem h]
      have h1 : (p ∈ ballSet Φ a t ∧ p ∈ ballSet Φ a t') → False := h
      by_cases hb : p ∈ ballSet Φ a t
      · have hb2 : p ∉ ballSet Φ a t' := fun h2 => h1 ⟨hb, h2⟩
        simp [visitIndicator, Set.indicator_of_mem hb, Set.indicator_of_notMem hb2]
      · simp [visitIndicator, Set.indicator_of_notMem hb]
  rw [hEq]
  exact integral_indicator_one hmeas

set_option maxHeartbeats 800000 in
/-- Key Fubini reduction: the `μ₀ ⊗ μ₀` integral of the squared time integral of
the ball indicator equals the double time integral of the two-visit probability. -/
theorem integral_sq_visitIndicator_eq
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {a s : ℝ} (hs : s ∈ profileTimeInterval T) :
    ∫ p : Phase × Phase,
        (∫ t in (0 : ℝ)..s, visitIndicator Φ a t p ∂volume) ^ 2
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))
      = ∫ t in (0 : ℝ)..s, ∫ t' in (0 : ℝ)..s,
          ((vlasovMeasure f 0).prod (vlasovMeasure f 0)).real
            (ballVisitSet Φ a t t') ∂volume ∂volume := by
  let μ : Measure Phase := vlasovMeasure f 0
  let μp : Measure (Phase × Phase) := μ.prod μ
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 s)
  haveI hμprob : IsProbabilityMeasure μ := isProbabilityMeasure_vlasovMeasure_zero hbase
  haveI hμp_prob : IsProbabilityMeasure μp := by infer_instance
  have hvol : volume (Set.Ioc (0 : ℝ) s) ≠ ⊤ := by
    rw [Real.volume_Ioc]
    simp
  haveI hν_fin : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hvol
  have hg_ae : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => visitIndicator Φ a q.1 q.2) (ν.prod μp) := by
    have h := aeStronglyMeasurable_visitIndicator (f := f) (T := T) (α := α) hframe
      (a := a) (s := s) hs
    simpa [ν, μp, μ] using h
  have hg_ae_m : AEMeasurable
      (fun q : ℝ × (Phase × Phase) => visitIndicator Φ a q.1 q.2) (ν.prod μp) :=
    hg_ae.aemeasurable
  -- measurability of sections in `t` for a.e. `p`
  have hg_swap : AEStronglyMeasurable
      (fun q : (Phase × Phase) × ℝ => visitIndicator Φ a q.2 q.1) (μp.prod ν) := by
    have h := hg_ae.comp_quasiMeasurePreserving
      (Measure.measurePreserving_swap (μ := μp) (ν := ν)).quasiMeasurePreserving
    simpa [Function.comp_def] using h
  have hsec : ∀ᵐ p ∂μp, AEStronglyMeasurable (fun t : ℝ => visitIndicator Φ a t p) ν :=
    hg_swap.prodMk_left
  have hsquare_ae : ∀ᵐ p ∂μp,
      (∫ t in (0 : ℝ)..s, visitIndicator Φ a t p ∂volume) ^ 2 =
        (∫ t, visitIndicator Φ a t p ∂ν) ^ 2 := by
    filter_upwards [hsec] with p hp
    congr 1
    rw [intervalIntegral.integral_of_le hs.1]
  -- the triple integrand and its measurability/integrability
  have hqmp1 : QuasiMeasurePreserving
      (fun q : (Phase × Phase) × (ℝ × ℝ) => (q.2.1, q.1))
      (μp.prod (ν.prod ν)) (ν.prod μp) := by
    have hsw := (Measure.measurePreserving_swap (μ := μp) (ν := ν.prod ν)).quasiMeasurePreserving
    have hmap : QuasiMeasurePreserving
        (Prod.map Prod.fst (id : (Phase × Phase) → (Phase × Phase)))
        ((ν.prod ν).prod μp) (ν.prod μp) :=
      QuasiMeasurePreserving.prodMap
        (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν))
        (QuasiMeasurePreserving.id μp)
    have hcomp := hmap.comp hsw
    simpa [Function.comp_def, Prod.map] using hcomp
  have hqmp2 : QuasiMeasurePreserving
      (fun q : (Phase × Phase) × (ℝ × ℝ) => (q.2.2, q.1))
      (μp.prod (ν.prod ν)) (ν.prod μp) := by
    have hsw := (Measure.measurePreserving_swap (μ := μp) (ν := ν.prod ν)).quasiMeasurePreserving
    have hmap : QuasiMeasurePreserving
        (Prod.map Prod.snd (id : (Phase × Phase) → (Phase × Phase)))
        ((ν.prod ν).prod μp) (ν.prod μp) :=
      QuasiMeasurePreserving.prodMap
        (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν))
        (QuasiMeasurePreserving.id μp)
    have hcomp := hmap.comp hsw
    simpa [Function.comp_def, Prod.map] using hcomp
  have hfac1 : AEMeasurable
      (fun q : (Phase × Phase) × (ℝ × ℝ) => visitIndicator Φ a q.2.1 q.1)
      (μp.prod (ν.prod ν)) := by
    have h := hg_ae_m.comp_quasiMeasurePreserving hqmp1
    simpa [Function.comp_def] using h
  have hfac2 : AEMeasurable
      (fun q : (Phase × Phase) × (ℝ × ℝ) => visitIndicator Φ a q.2.2 q.1)
      (μp.prod (ν.prod ν)) := by
    have h := hg_ae_m.comp_quasiMeasurePreserving hqmp2
    simpa [Function.comp_def] using h
  have hF_ae : AEMeasurable
      (fun q : (Phase × Phase) × (ℝ × ℝ) =>
        visitIndicator Φ a q.2.1 q.1 * visitIndicator Φ a q.2.2 q.1)
      (μp.prod (ν.prod ν)) := hfac1.mul hfac2
  have hF_int : Integrable
      (fun q : (Phase × Phase) × (ℝ × ℝ) =>
        visitIndicator Φ a q.2.1 q.1 * visitIndicator Φ a q.2.2 q.1)
      (μp.prod (ν.prod ν)) := by
    refine Integrable.of_bound hF_ae.aestronglyMeasurable 1 (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (abs_visitIndicator_le_one Φ a _ _)
      (abs_visitIndicator_le_one Φ a _ _) (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
  -- swap the phase integral and the double time integral
  have hswap :
      ∫ p : Phase × Phase,
          ∫ z : ℝ × ℝ, visitIndicator Φ a z.1 p * visitIndicator Φ a z.2 p
            ∂(ν.prod ν) ∂μp
        = ∫ z : ℝ × ℝ,
            ∫ p : Phase × Phase,
              visitIndicator Φ a z.1 p * visitIndicator Φ a z.2 p
                ∂μp ∂(ν.prod ν) := by
    let H : (Phase × Phase) × (ℝ × ℝ) → ℝ := fun q =>
      visitIndicator Φ a q.2.1 q.1 * visitIndicator Φ a q.2.2 q.1
    have hH_int : Integrable H (μp.prod (ν.prod ν)) := by
      simpa [H] using hF_int
    have h1 := integral_prod (μ := μp) (ν := ν.prod ν) (f := H) hH_int
    have h2 := integral_prod_symm (μ := μp) (ν := ν.prod ν) (f := H) hH_int
    calc ∫ p : Phase × Phase,
          ∫ z : ℝ × ℝ, visitIndicator Φ a z.1 p * visitIndicator Φ a z.2 p
            ∂(ν.prod ν) ∂μp
        = ∫ q : (Phase × Phase) × (ℝ × ℝ), H q ∂(μp.prod (ν.prod ν)) := h1.symm
      _ = ∫ z : ℝ × ℝ,
            ∫ p : Phase × Phase,
              visitIndicator Φ a z.1 p * visitIndicator Φ a z.2 p
                ∂μp ∂(ν.prod ν) := h2
  -- measurability of the inner phase integral
  have hF_swap_ae : AEStronglyMeasurable
      (fun q : (ℝ × ℝ) × (Phase × Phase) =>
        visitIndicator Φ a q.1.1 q.2 * visitIndicator Φ a q.1.2 q.2)
      ((ν.prod ν).prod μp) := by
    have h := hF_ae.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.measurePreserving_swap (μ := ν.prod ν) (ν := μp)).quasiMeasurePreserving
    simpa [Function.comp_def] using h
  have hJ1_ae : AEStronglyMeasurable
      (fun z : ℝ × ℝ => ∫ p : Phase × Phase,
        visitIndicator Φ a z.1 p * visitIndicator Φ a z.2 p ∂μp) (ν.prod ν) :=
    hF_swap_ae.integral_prod_right'
  -- pointwise identification of the phase integral for a.e. time pair
  have hinner_ae : (fun z : ℝ × ℝ => ∫ p : Phase × Phase,
        visitIndicator Φ a z.1 p * visitIndicator Φ a z.2 p ∂μp)
      =ᵐ[ν.prod ν]
      (fun z : ℝ × ℝ => μp.real (ballVisitSet Φ a z.1 z.2)) := by
    rw [show ν.prod ν = (volume.prod volume).restrict
      ((Set.Ioc 0 s) ×ˢ (Set.Ioc 0 s)) from
        Measure.prod_restrict (μ := volume) (ν := volume) (s := Set.Ioc 0 s) (t := Set.Ioc 0 s)]
    filter_upwards [MeasureTheory.ae_restrict_mem
      (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
    have hz1 : z.1 ∈ profileTimeInterval T := ⟨hz.1.1.le, hz.1.2.trans hs.2⟩
    have hz2 : z.2 ∈ profileTimeInterval T := ⟨hz.2.1.le, hz.2.2.trans hs.2⟩
    have h := integral_visitIndicator_mul_eq_measureReal
      (f := f) (T := T) (α := α) hframe hz1 hz2 a
    simpa [μp, μ] using h
  -- end-point identification of the double restricted integral
  let J : ℝ × ℝ → ℝ := fun z => μp.real (ballVisitSet Φ a z.1 z.2)
  have hJ_ae : AEStronglyMeasurable J (ν.prod ν) :=
    hJ1_ae.congr hinner_ae
  have hJ_abs : ∀ z : ℝ × ℝ, |J z| ≤ 1 := by
    intro z
    have hnn : 0 ≤ J z := measureReal_nonneg
    have hle : J z ≤ 1 := measureReal_le_one (μ := μp) (s := ballVisitSet Φ a z.1 z.2)
    exact abs_le.mpr ⟨by linarith, hle⟩
  have hJ_int : Integrable J (ν.prod ν) := by
    refine Integrable.of_bound hJ_ae 1 (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs]
    exact hJ_abs z
  have hiter : ∫ z : ℝ × ℝ, J z ∂(ν.prod ν) =
      ∫ t in (0 : ℝ)..s, ∫ t' in (0 : ℝ)..s,
        μp.real (ballVisitSet Φ a t t') ∂volume ∂volume := by
    rw [integral_prod J hJ_int]
    have hinner : ∀ t : ℝ, ∫ t' : ℝ, J (t, t') ∂ν =
        ∫ t' in (0 : ℝ)..s, J (t, t') ∂volume := by
      intro t
      rw [← intervalIntegral.integral_of_le hs.1]
    simp_rw [hinner]
    rw [← intervalIntegral.integral_of_le hs.1]
  calc ∫ p : Phase × Phase,
        (∫ t in (0 : ℝ)..s, visitIndicator Φ a t p ∂volume) ^ 2 ∂μp
      = ∫ p : Phase × Phase,
          (∫ t, visitIndicator Φ a t p ∂ν) ^ 2 ∂μp := by
        apply integral_congr_ae
        filter_upwards [hsquare_ae] with p hp
        simpa [μp, μ] using hp
    _ = ∫ p : Phase × Phase,
          ∫ z : ℝ × ℝ, visitIndicator Φ a z.1 p * visitIndicator Φ a z.2 p
            ∂(ν.prod ν) ∂μp := by
        apply integral_congr_ae
        filter_upwards with p
        rw [sq]
        exact (integral_prod_mul (μ := ν) (ν := ν)
          (f := fun t : ℝ => visitIndicator Φ a t p)
          (g := fun t : ℝ => visitIndicator Φ a t p)).symm
    _ = ∫ z : ℝ × ℝ,
          ∫ p : Phase × Phase,
            visitIndicator Φ a z.1 p * visitIndicator Φ a z.2 p
              ∂μp ∂(ν.prod ν) := hswap
    _ = ∫ z : ℝ × ℝ, J z ∂(ν.prod ν) := by
        apply integral_congr_ae
        filter_upwards [hinner_ae] with z hz
        simpa [J] using hz
    _ = ∫ t in (0 : ℝ)..s, ∫ t' in (0 : ℝ)..s,
          μp.real (ballVisitSet Φ a t t') ∂volume ∂volume := hiter


/-! ## The time-integrated two-visit input and its consequence for the ball indicator -/

/-- The `ShellTime` input: the double time integral of the two-visit probability
is at most `C s a^4` for `0 < a ≤ 1` and `s ∈ [0,T+1]`. -/
def ShellVisitTimeBound (T : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ a : ℝ, 0 < a → a ≤ 1 →
    (∫ t in (0 : ℝ)..s, ∫ t' in (0 : ℝ)..s,
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)).real
        (ballVisitSet Φ a t t') ∂volume ∂volume)
      ≤ C * s * a ^ 4

/-- Consequence of the `ShellTime` bound and the Fubini reduction: the
`L²(μ₀ ⊗ μ₀)` norm squared of the time-integrated ball indicator is at most
`C s a^4`. -/
theorem integral_sq_visitIndicator_le_of_visitTime
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {C s a : ℝ} (hs : s ∈ profileTimeInterval T) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hvisit : (∫ t in (0 : ℝ)..s, ∫ t' in (0 : ℝ)..s,
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0)).real
          (ballVisitSet Φ a t t') ∂volume ∂volume) ≤ C * s * a ^ 4) :
    ∫ p : Phase × Phase,
        (∫ t in (0 : ℝ)..s, visitIndicator Φ a t p ∂volume) ^ 2
          ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0))
      ≤ C * s * a ^ 4 := by
  rw [integral_sq_visitIndicator_eq (f := f) (T := T) (α := α) hbase hframe hs]
  exact hvisit


/-! ## Pointwise bound on a shell and comparison of indicators -/

/-- On the shell `a/2 < |x_t(z) - x_t(z')| ≤ a` the raw attraction kernel is
bounded by `B (a/2)^{-α}`. -/
theorem norm_rawPulledBackKernel_le_of_shell
    (hα : IsRieszExponent α) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, ‖velocityScore f t z‖ ≤ B)
    {a t : ℝ} (ht : t ∈ profileTimeInterval T) (ha : 0 < a)
    {z z' : Phase} (hmem : (z, z') ∈ shellSet Φ a t) :
    ‖rawPulledBackKernel α f Φ t z z'‖ ≤ B * (a / 2) ^ (-α) := by
  have hdist : a / 2 < ‖relPosition Φ t (z, z')‖ := hmem.1
  have hpos : 0 < a / 2 := by linarith
  have hαpos : 0 < α := hα.pos
  have hpow_le : ‖relPosition Φ t (z, z')‖ ^ (-α) ≤ (a / 2) ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos hpos hdist.le (by linarith)
  unfold rawPulledBackKernel
  have h1 : ‖⟪velocityScore f t (Φ t 0 z),
      rieszKernel α (position (Φ t 0 z) - position (Φ t 0 z'))⟫_ℝ‖
      ≤ ‖velocityScore f t (Φ t 0 z)‖ *
        ‖rieszKernel α (position (Φ t 0 z) - position (Φ t 0 z'))‖ :=
    norm_inner_le_norm _ _
  have h2 : ‖rieszKernel α (position (Φ t 0 z) - position (Φ t 0 z'))‖
      ≤ ‖relPosition Φ t (z, z')‖ ^ (-α) := pr_norm_riesz_le hα _
  have h3 : ‖velocityScore f t (Φ t 0 z)‖ ≤ B := hB t ht _
  have hKnonneg : 0 ≤ ‖rieszKernel α (position (Φ t 0 z) - position (Φ t 0 z'))‖ := norm_nonneg _
  calc
    ‖⟪velocityScore f t (Φ t 0 z),
        rieszKernel α (position (Φ t 0 z) - position (Φ t 0 z'))⟫_ℝ‖
      ≤ ‖velocityScore f t (Φ t 0 z)‖ *
          ‖rieszKernel α (position (Φ t 0 z) - position (Φ t 0 z'))‖ := h1
    _ ≤ B * ‖relPosition Φ t (z, z')‖ ^ (-α) :=
        mul_le_mul h3 h2 hKnonneg hB0
    _ ≤ B * (a / 2) ^ (-α) :=
        mul_le_mul_of_nonneg_left hpow_le hB0

/-- Pointwise bound of the shell-cut raw kernel by `B (a/2)^{-α}` times the
shell indicator. -/
theorem norm_shellCutKernel_le
    (hα : IsRieszExponent α) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, ‖velocityScore f t z‖ ≤ B)
    {a t : ℝ} (ht : t ∈ profileTimeInterval T) (ha : 0 < a) (p : Phase × Phase) :
    ‖shellCutKernel α f Φ a t p.1 p.2‖ ≤
      B * (a / 2) ^ (-α) *
        Set.indicator (shellSet Φ a t) (fun _ => (1 : ℝ)) p := by
  unfold shellCutKernel
  by_cases hmem : p ∈ shellSet Φ a t
  · rw [Set.indicator_of_mem hmem, mul_one]
    simpa using norm_rawPulledBackKernel_le_of_shell (f := f) (T := T) (Φ := Φ)
      hα hB0 hB ht ha hmem
  · rw [Set.indicator_of_notMem hmem, mul_zero]
    simp

/-- The shell indicator is dominated by the ball indicator of the same radius. -/
lemma shellIndicator_le_visitIndicator (Φ : ℝ → ℝ → Phase → Phase) (a t : ℝ)
    (p : Phase × Phase) :
    Set.indicator (shellSet Φ a t) (fun _ => (1 : ℝ)) p ≤ visitIndicator Φ a t p := by
  unfold visitIndicator
  by_cases h : p ∈ shellSet Φ a t
  · rw [Set.indicator_of_mem h]
    have hb : p ∈ ballSet Φ a t := h.2
    rw [Set.indicator_of_mem hb]
  · rw [Set.indicator_of_notMem h]
    by_cases hb : p ∈ ballSet Φ a t
    · rw [Set.indicator_of_mem hb]; norm_num
    · rw [Set.indicator_of_notMem hb]


/-! ## Measurability and pointwise norm bounds for the time-integrated shell -/

/-- Parameter-integral measurability: if `(t,p) ↦ F t p` is a.e. strongly
measurable on `(Ioc 0 s) × (μ₀ ⊗ μ₀)`, then `p ↦ ∫_0^s F t p dt` is a.e.
strongly measurable on `μ₀ ⊗ μ₀`. -/
theorem aeStronglyMeasurable_intervalIntegral_Ioc
    {F : ℝ → (Phase × Phase) → ℝ} {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (hF : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => F q.1 q.2)
      ((volume.restrict (Set.Ioc 0 s)).prod
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0)))) :
    AEStronglyMeasurable
      (fun p : Phase × Phase => ∫ t in (0 : ℝ)..s, F t p ∂volume)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  let μp : Measure (Phase × Phase) :=
    (vlasovMeasure f 0).prod (vlasovMeasure f 0)
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 s)
  have hF' : AEStronglyMeasurable (fun q : ℝ × (Phase × Phase) => F q.1 q.2) (ν.prod μp) := by
    simpa [ν, μp] using hF
  have hF_swap : AEStronglyMeasurable
      (fun q : (Phase × Phase) × ℝ => F q.2 q.1) (μp.prod ν) := by
    have h := hF'.comp_quasiMeasurePreserving
      (Measure.measurePreserving_swap (μ := μp) (ν := ν)).quasiMeasurePreserving
    simpa [Function.comp_def] using h
  have hIntν : AEStronglyMeasurable (fun p : Phase × Phase => ∫ t, F t p ∂ν) μp :=
    hF_swap.integral_prod_right'
  have hsec : ∀ᵐ p ∂μp, AEStronglyMeasurable (fun t : ℝ => F t p) ν :=
    hF_swap.prodMk_left
  have hEq_ae : (fun p : Phase × Phase => ∫ t in (0 : ℝ)..s, F t p ∂volume)
      =ᵐ[μp] (fun p : Phase × Phase => ∫ t, F t p ∂ν) := by
    filter_upwards [hsec] with p hp
    rw [intervalIntegral.integral_of_le hs.1]
  simpa [μp, ν] using hIntν.congr hEq_ae.symm

/-- A.e. strong measurability of the time-integrated shell kernel. -/
theorem aeStronglyMeasurable_timeIntegrated_shell
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {a s : ℝ} (hs : s ∈ profileTimeInterval T) :
    AEStronglyMeasurable
      (fun p : Phase × Phase =>
        ∫ t in (0 : ℝ)..s, shellCutKernel α f Φ a t p.1 p.2 ∂volume)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  refine aeStronglyMeasurable_intervalIntegral_Ioc (f := f) (T := T) hs ?_
  have h := aeStronglyMeasurable_shellCutKernel_joint
    (f := f) (T := T) (α := α) hbase hframe (a := a) (s := s) hs
  simpa using h

/-- A.e. strong measurability of the time-integrated ball indicator. -/
theorem aeStronglyMeasurable_timeIntegrated_visitIndicator
    (hframe : IsVlasovFrame α T f Φ) {a s : ℝ} (hs : s ∈ profileTimeInterval T) :
    AEStronglyMeasurable
      (fun p : Phase × Phase =>
        ∫ t in (0 : ℝ)..s, visitIndicator Φ a t p ∂volume)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  refine aeStronglyMeasurable_intervalIntegral_Ioc (f := f) (T := T) hs ?_
  have h := aeStronglyMeasurable_visitIndicator (f := f) (T := T) (α := α) hframe
    (a := a) (s := s) hs
  simpa using h

/-- Pointwise norm bound for the time-integrated shell kernel, valid for a.e.
phase pair: controlled by `B (a/2)^{-α}` times the time-integrated ball
indicator. -/
theorem timeIntegral_shellCutKernel_le
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hα : IsRieszExponent α) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, ‖velocityScore f t z‖ ≤ B)
    {a s : ℝ} (hs : s ∈ profileTimeInterval T) (ha : 0 < a) :
    ∀ᵐ p ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)),
      ‖∫ t in (0 : ℝ)..s, shellCutKernel α f Φ a t p.1 p.2 ∂volume‖
        ≤ (B * (a / 2) ^ (-α)) *
            ∫ t in (0 : ℝ)..s, visitIndicator Φ a t p ∂volume := by
  let μp : Measure (Phase × Phase) :=
    (vlasovMeasure f 0).prod (vlasovMeasure f 0)
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 s)
  have hvol : volume (Set.Ioc (0 : ℝ) s) ≠ ⊤ := by
    rw [Real.volume_Ioc]; simp
  haveI hν_fin : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hvol
  have hMa0 : 0 ≤ B * (a / 2) ^ (-α) :=
    mul_nonneg hB0 (Real.rpow_nonneg (by positivity) _)
  -- joint measurability and sections
  have hK_joint : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => shellCutKernel α f Φ a q.1 q.2.1 q.2.2)
      (ν.prod μp) := by
    have h := aeStronglyMeasurable_shellCutKernel_joint
      (f := f) (T := T) (α := α) hbase hframe (a := a) (s := s) hs
    simpa [ν, μp] using h
  have hV_joint : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => visitIndicator Φ a q.1 q.2)
      (ν.prod μp) := by
    have h := aeStronglyMeasurable_visitIndicator
      (f := f) (T := T) (α := α) hframe (a := a) (s := s) hs
    simpa [ν, μp] using h
  have hK_swap : AEStronglyMeasurable
      (fun q : (Phase × Phase) × ℝ => shellCutKernel α f Φ a q.2 q.1.1 q.1.2)
      (μp.prod ν) := by
    have h := hK_joint.comp_quasiMeasurePreserving
      (Measure.measurePreserving_swap (μ := μp) (ν := ν)).quasiMeasurePreserving
    simpa [Function.comp_def] using h
  have hV_swap : AEStronglyMeasurable
      (fun q : (Phase × Phase) × ℝ => visitIndicator Φ a q.2 q.1)
      (μp.prod ν) := by
    have h := hV_joint.comp_quasiMeasurePreserving
      (Measure.measurePreserving_swap (μ := μp) (ν := ν)).quasiMeasurePreserving
    simpa [Function.comp_def] using h
  filter_upwards [hK_swap.prodMk_left, hV_swap.prodMk_left] with p hKsec hVsec
  -- integrability of the two comparison functions on `ν`
  -- Instead of all `t`, work with the `ν`-a.e. statement
  have hKpoint_ae : ∀ᵐ t ∂ν,
      ‖shellCutKernel α f Φ a t p.1 p.2‖ ≤
        (B * (a / 2) ^ (-α)) * visitIndicator Φ a t p := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    have htP : t ∈ profileTimeInterval T :=
      ⟨ht.1.le, ht.2.trans hs.2⟩
    exact (norm_shellCutKernel_le (f := f) (T := T) (Φ := Φ) hα hB0 hB htP ha p).trans
      (mul_le_mul_of_nonneg_left (shellIndicator_le_visitIndicator Φ a t p) hMa0)
  have hKbound_const : ∀ᵐ t ∂ν,
      ‖shellCutKernel α f Φ a t p.1 p.2‖ ≤ B * (a / 2) ^ (-α) := by
    filter_upwards [hKpoint_ae] with t ht
    refine ht.trans ?_
    have hv0 : 0 ≤ visitIndicator Φ a t p := visitIndicator_nonneg Φ a t p
    have hv1 : visitIndicator Φ a t p ≤ 1 := by
      have h := abs_visitIndicator_le_one Φ a t p
      exact (abs_le.mp h).2
    calc (B * (a / 2) ^ (-α)) * visitIndicator Φ a t p
        ≤ (B * (a / 2) ^ (-α)) * 1 := mul_le_mul_of_nonneg_left hv1 hMa0
      _ = B * (a / 2) ^ (-α) := mul_one _
  have hKnorm_ae : AEStronglyMeasurable
      (fun t : ℝ => ‖shellCutKernel α f Φ a t p.1 p.2‖) ν := hKsec.norm
  have hKnorm_int : Integrable (fun t : ℝ => ‖shellCutKernel α f Φ a t p.1 p.2‖) ν := by
    refine Integrable.of_bound hKnorm_ae (B * (a / 2) ^ (-α)) ?_
    filter_upwards [hKbound_const] with t ht
    rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hV_int : Integrable (fun t : ℝ =>
      (B * (a / 2) ^ (-α)) * visitIndicator Φ a t p) ν := by
    refine Integrable.of_bound (hVsec.const_mul (B * (a / 2) ^ (-α)))
      (B * (a / 2) ^ (-α)) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hMa0]
    calc (B * (a / 2) ^ (-α)) * |visitIndicator Φ a t p|
        ≤ (B * (a / 2) ^ (-α)) * 1 :=
          mul_le_mul_of_nonneg_left (abs_visitIndicator_le_one Φ a t p) hMa0
      _ = B * (a / 2) ^ (-α) := mul_one _
  -- norm inequality for the restricted integral
  calc ‖∫ t in (0 : ℝ)..s, shellCutKernel α f Φ a t p.1 p.2 ∂volume‖
      = ‖∫ t, shellCutKernel α f Φ a t p.1 p.2 ∂ν‖ := by
        rw [intervalIntegral.integral_of_le hs.1]
    _ ≤ ∫ t, ‖shellCutKernel α f Φ a t p.1 p.2‖ ∂ν :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t, (B * (a / 2) ^ (-α)) * visitIndicator Φ a t p ∂ν :=
        integral_mono_ae hKnorm_int hV_int hKpoint_ae
    _ = (B * (a / 2) ^ (-α)) * ∫ t, visitIndicator Φ a t p ∂ν :=
        integral_const_mul _ _
    _ = (B * (a / 2) ^ (-α)) *
          ∫ t in (0 : ℝ)..s, visitIndicator Φ a t p ∂volume := by
        rw [intervalIntegral.integral_of_le hs.1]


/-- A.e. bound of the time-integrated ball indicator: it lies in `[0,s]`. -/
theorem integral_visitIndicator_bounds
    (hframe : IsVlasovFrame α T f Φ) {a s : ℝ} (hs : s ∈ profileTimeInterval T) :
    ∀ᵐ p ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)),
      0 ≤ ∫ t in (0 : ℝ)..s, visitIndicator Φ a t p ∂volume ∧
        ∫ t in (0 : ℝ)..s, visitIndicator Φ a t p ∂volume ≤ s := by
  let μp : Measure (Phase × Phase) :=
    (vlasovMeasure f 0).prod (vlasovMeasure f 0)
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 s)
  have hvol : volume (Set.Ioc (0 : ℝ) s) ≠ ⊤ := by
    rw [Real.volume_Ioc]; simp
  haveI hν_fin : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hvol
  have hV_joint : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => visitIndicator Φ a q.1 q.2) (ν.prod μp) := by
    have h := aeStronglyMeasurable_visitIndicator
      (f := f) (T := T) (α := α) hframe (a := a) (s := s) hs
    simpa [ν, μp] using h
  have hV_swap : AEStronglyMeasurable
      (fun q : (Phase × Phase) × ℝ => visitIndicator Φ a q.2 q.1) (μp.prod ν) := by
    have h := hV_joint.comp_quasiMeasurePreserving
      (Measure.measurePreserving_swap (μ := μp) (ν := ν)).quasiMeasurePreserving
    simpa [Function.comp_def] using h
  filter_upwards [hV_swap.prodMk_left] with p hp
  constructor
  · exact intervalIntegral.integral_nonneg hs.1 fun t _ => visitIndicator_nonneg Φ a t p
  · have hν_eq : ∫ t in (0 : ℝ)..s, visitIndicator Φ a t p ∂volume =
        ∫ t, visitIndicator Φ a t p ∂ν := by
      rw [intervalIntegral.integral_of_le hs.1]
    rw [hν_eq]
    have hV_int : Integrable (fun t : ℝ => visitIndicator Φ a t p) ν := by
      refine Integrable.of_bound hp 1 (Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs]
      exact abs_visitIndicator_le_one Φ a t p
    have hconst_int : Integrable (fun _ : ℝ => (1 : ℝ)) ν := integrable_const _
    have hle := integral_mono hV_int hconst_int (fun t => by
      have h := (abs_le.mp (abs_visitIndicator_le_one Φ a t p)).2
      exact h)
    have hconst : ∫ t : ℝ, (1 : ℝ) ∂ν = s := by
      rw [integral_const]
      simp [ν, Real.volume_Ioc, hs.1]
    simpa [hconst] using hle

/-- Pointwise (a.e.) squared bound: the squared time-integrated shell kernel is
dominated by `(B (a/2)^{-α})²` times the squared time-integrated ball
indicator. -/
theorem timeIntegral_shellCutKernel_sq_le
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hα : IsRieszExponent α) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, ‖velocityScore f t z‖ ≤ B)
    {a s : ℝ} (hs : s ∈ profileTimeInterval T) (ha : 0 < a) :
    ∀ᵐ p ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)),
      (∫ t in (0 : ℝ)..s, shellCutKernel α f Φ a t p.1 p.2 ∂volume) ^ 2
        ≤ (B * (a / 2) ^ (-α)) ^ 2 *
            (∫ t in (0 : ℝ)..s, visitIndicator Φ a t p ∂volume) ^ 2 := by
  filter_upwards [timeIntegral_shellCutKernel_le (f := f) (T := T) (Φ := Φ)
    hbase hframe hα hB0 hB hs ha] with p hp
  have hu : (∫ t in (0 : ℝ)..s, shellCutKernel α f Φ a t p.1 p.2 ∂volume) ^ 2
      = ‖∫ t in (0 : ℝ)..s, shellCutKernel α f Φ a t p.1 p.2 ∂volume‖ ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]
  rw [hu]
  calc ‖∫ t in (0 : ℝ)..s, shellCutKernel α f Φ a t p.1 p.2 ∂volume‖ ^ 2
      ≤ ((B * (a / 2) ^ (-α)) *
          ∫ t in (0 : ℝ)..s, visitIndicator Φ a t p ∂volume) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hp 2
    _ = (B * (a / 2) ^ (-α)) ^ 2 *
          (∫ t in (0 : ℝ)..s, visitIndicator Φ a t p ∂volume) ^ 2 := by ring


/-- Algebra: `(a/2)^{-α} = 2^α a^{-α}` for `a > 0`. -/
lemma half_rpow_neg {a : ℝ} (ha : 0 < a) (α : ℝ) :
    (a / 2) ^ (-α) = (2 : ℝ) ^ α * a ^ (-α) := by
  have h2 : ((2 : ℝ)⁻¹) ^ (-α) = (2 : ℝ) ^ α := by
    rw [Real.inv_rpow (x := (2 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Real.rpow_neg (x := (2 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2) α]
    simp
  calc (a / 2) ^ (-α) = (a * (2 : ℝ)⁻¹) ^ (-α) := by
        rw [show a / 2 = a * (2 : ℝ)⁻¹ by ring]
    _ = a ^ (-α) * ((2 : ℝ)⁻¹) ^ (-α) := Real.mul_rpow ha.le (by positivity)
    _ = a ^ (-α) * (2 : ℝ) ^ α := by rw [h2]
    _ = (2 : ℝ) ^ α * a ^ (-α) := by ring

/-- The main single-shell estimate: for `0 < a ≤ 1` and `s ∈ [0,T+1]`, the
time integral over `[0,s]` of the raw kernel cut to the shell
`a/2 < |x_t(z)-x_t(z')| ≤ a` is Hilbert--Schmidt for `μ₀ ⊗ μ₀` with norm at
most `(B 2^α √C) √s a^{2-α}`. -/
theorem shellCutKernel_timeIntegral_hsNorm_le
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hα : IsRieszExponent α) {B Cvisit : ℝ}
    (hB0 : 0 ≤ B)
    (hB : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, ‖velocityScore f t z‖ ≤ B)
    (hC0 : 0 ≤ Cvisit)
    (hvisit : ∀ s ∈ profileTimeInterval T, ∀ a : ℝ, 0 < a → a ≤ 1 →
      (∫ t in (0 : ℝ)..s, ∫ t' in (0 : ℝ)..s,
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0)).real
          (ballVisitSet Φ a t t') ∂volume ∂volume) ≤ Cvisit * s * a ^ 4)
    {s a : ℝ} (hs : s ∈ profileTimeInterval T) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    IsHilbertSchmidtKernel (vlasovMeasure f 0)
        (timeIntegratedKernel (shellCutKernel α f Φ a) 0 s) ∧
      kernelHSNorm (vlasovMeasure f 0)
          (timeIntegratedKernel (shellCutKernel α f Φ a) 0 s)
        ≤ (B * (2 : ℝ) ^ α * Real.sqrt Cvisit) * Real.sqrt s * a ^ (2 - α) := by
  let μ : Measure Phase := vlasovMeasure f 0
  let μp : Measure (Phase × Phase) := μ.prod μ
  let u : Phase × Phase → ℝ := fun p =>
    ∫ t in (0 : ℝ)..s, shellCutKernel α f Φ a t p.1 p.2 ∂volume
  let v : Phase × Phase → ℝ := fun p =>
    ∫ t in (0 : ℝ)..s, visitIndicator Φ a t p ∂volume
  let Ma : ℝ := B * (a / 2) ^ (-α)
  have hμprob : IsProbabilityMeasure μ := isProbabilityMeasure_vlasovMeasure_zero hbase
  haveI hμp_prob : IsProbabilityMeasure μp := by infer_instance
  have hMa0 : 0 ≤ Ma := mul_nonneg hB0 (Real.rpow_nonneg (by positivity) _)
  have hs0 : 0 ≤ s := hs.1
  -- measurability
  have hu_ae : AEStronglyMeasurable u μp := by
    have h := aeStronglyMeasurable_timeIntegrated_shell
      (f := f) (T := T) (α := α) hbase hframe (a := a) (s := s) hs
    simpa [u, μp, μ] using h
  have hv_ae : AEStronglyMeasurable v μp := by
    have h := aeStronglyMeasurable_timeIntegrated_visitIndicator
      (f := f) (T := T) (α := α) hframe (a := a) (s := s) hs
    simpa [v, μp, μ] using h
  -- integrability of `v²` and its integral bound
  have hvb := integral_visitIndicator_bounds (f := f) (T := T) (α := α)
    hframe (a := a) (s := s) hs
  have hv_sq_ae : AEStronglyMeasurable (fun p : Phase × Phase => (v p) ^ 2) μp :=
    hv_ae.pow 2
  have hv_sq_int : Integrable (fun p : Phase × Phase => (v p) ^ 2) μp := by
    refine Integrable.of_bound hv_sq_ae (s ^ 2) ?_
    filter_upwards [hvb] with p hp
    have hv0 : 0 ≤ v p := hp.1
    have hvs : v p ≤ s := hp.2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hv0 hvs 2
  -- squared pointwise bound and integrability of `u²`
  have hH_le := timeIntegral_shellCutKernel_sq_le (f := f) (T := T) (Φ := Φ)
    hbase hframe hα hB0 hB hs ha0
  have hH_le' : (fun p : Phase × Phase => (u p) ^ 2) ≤ᵐ[μp]
      fun p => Ma ^ 2 * (v p) ^ 2 := by
    filter_upwards [hH_le] with p hp
    simpa [u, v, Ma, μp, μ] using hp
  have hu_sq_ae : AEStronglyMeasurable (fun p : Phase × Phase => (u p) ^ 2) μp :=
    hu_ae.pow 2
  have hu_sq_int : Integrable (fun p : Phase × Phase => (u p) ^ 2) μp := by
    refine Integrable.of_bound hu_sq_ae (Ma ^ 2 * s ^ 2) ?_
    filter_upwards [hH_le', hvb] with p hp hpb
    have hv0 : 0 ≤ v p := hpb.1
    have hvs : v p ≤ s := hpb.2
    have hv2 : (v p) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hv0 hvs 2
    have hle : (u p) ^ 2 ≤ Ma ^ 2 * s ^ 2 := by
      calc (u p) ^ 2 ≤ Ma ^ 2 * (v p) ^ 2 := hp
        _ ≤ Ma ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_left hv2 (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hle
  -- Hilbert--Schmidt membership
  let K : Phase → Phase → ℝ := timeIntegratedKernel (shellCutKernel α f Φ a) 0 s
  have hK_eq : Function.uncurry K = u := by
    funext p; rfl
  have hHSkernel : IsHilbertSchmidtKernel μ K := by
    unfold IsHilbertSchmidtKernel
    rw [show μ.prod μ = μp from rfl, hK_eq]
    exact (memLp_two_iff_integrable_sq hu_ae).2 hu_sq_int
  refine ⟨hHSkernel, ?_⟩
  -- bound on the squared kernel norm
  have hKsq_eq : kernelHSNormSq μ K = ∫ p : Phase × Phase, (u p) ^ 2 ∂μp := by
    unfold kernelHSNormSq
    rfl
  have hKsq_le : kernelHSNormSq μ K ≤ Ma ^ 2 * Cvisit * s * a ^ 4 := by
    rw [hKsq_eq]
    have hMav_int : Integrable (fun p : Phase × Phase => Ma ^ 2 * (v p) ^ 2) μp :=
      hv_sq_int.const_mul _
    have h1 : ∫ p : Phase × Phase, (u p) ^ 2 ∂μp ≤
        ∫ p : Phase × Phase, Ma ^ 2 * (v p) ^ 2 ∂μp :=
      integral_mono_ae hu_sq_int hMav_int hH_le'
    have h2 : ∫ p : Phase × Phase, Ma ^ 2 * (v p) ^ 2 ∂μp =
        Ma ^ 2 * ∫ p : Phase × Phase, (v p) ^ 2 ∂μp :=
      integral_const_mul _ _
    have h3 : ∫ p : Phase × Phase, (v p) ^ 2 ∂μp ≤ Cvisit * s * a ^ 4 := by
      have h := integral_sq_visitIndicator_le_of_visitTime
        (f := f) (T := T) (α := α) hbase hframe (C := Cvisit) (a := a) (s := s)
        hs ha0 ha1 (hvisit s hs a ha0 ha1)
      simpa [v, μp, μ] using h
    calc ∫ p : Phase × Phase, (u p) ^ 2 ∂μp
        ≤ Ma ^ 2 * ∫ p : Phase × Phase, (v p) ^ 2 ∂μp := by
          rw [← h2]; exact h1
      _ ≤ Ma ^ 2 * (Cvisit * s * a ^ 4) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = Ma ^ 2 * Cvisit * s * a ^ 4 := by ring
  -- square-root algebra
  have hMa_eq : Ma = B * (2 : ℝ) ^ α * a ^ (-α) := by
    unfold Ma
    rw [half_rpow_neg ha0 α]
    ring
  have ha_pow : (a ^ (-α)) ^ 2 * a ^ 4 = (a ^ (2 - α)) ^ 2 := by
    have h1 : a ^ (-α) * a ^ 2 = a ^ (2 - α) := by
      rw [← Real.rpow_natCast a 2, ← Real.rpow_add ha0]
      congr 1
      ring
    calc (a ^ (-α)) ^ 2 * a ^ 4 = (a ^ (-α) * a ^ 2) ^ 2 := by ring
      _ = (a ^ (2 - α)) ^ 2 := by rw [h1]
  have hsq_algebra : Ma ^ 2 * Cvisit * s * a ^ 4 =
      ((B * (2 : ℝ) ^ α * Real.sqrt Cvisit) * Real.sqrt s * a ^ (2 - α)) ^ 2 := by
    rw [hMa_eq]
    have hCs : Cvisit * s = (Real.sqrt Cvisit * Real.sqrt s) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC0, Real.sq_sqrt hs0]
    calc (B * (2 : ℝ) ^ α * a ^ (-α)) ^ 2 * Cvisit * s * a ^ 4
        = (B * (2 : ℝ) ^ α) ^ 2 * ((a ^ (-α)) ^ 2 * a ^ 4) * Cvisit * s := by ring
      _ = (B * (2 : ℝ) ^ α) ^ 2 * (a ^ (2 - α)) ^ 2 * Cvisit * s := by rw [ha_pow]
      _ = ((B * (2 : ℝ) ^ α) ^ 2 * (a ^ (2 - α)) ^ 2) * (Cvisit * s) := by ring
      _ = ((B * (2 : ℝ) ^ α) ^ 2 * (a ^ (2 - α)) ^ 2) *
            (Real.sqrt Cvisit * Real.sqrt s) ^ 2 := by rw [hCs]
      _ = ((B * (2 : ℝ) ^ α * Real.sqrt Cvisit) * Real.sqrt s * a ^ (2 - α)) ^ 2 := by
          ring
  have hP0 : 0 ≤ (B * (2 : ℝ) ^ α * Real.sqrt Cvisit) * Real.sqrt s * a ^ (2 - α) := by
    have h1 : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
    have h2 : 0 ≤ Real.sqrt Cvisit := Real.sqrt_nonneg _
    have h3 : 0 ≤ Real.sqrt s := Real.sqrt_nonneg _
    have h4 : 0 ≤ a ^ (2 - α) := Real.rpow_nonneg ha0.le _
    positivity
  have hsqrt_bound : Real.sqrt (kernelHSNormSq μ K) ≤
      (B * (2 : ℝ) ^ α * Real.sqrt Cvisit) * Real.sqrt s * a ^ (2 - α) := by
    calc Real.sqrt (kernelHSNormSq μ K)
        ≤ Real.sqrt (Ma ^ 2 * Cvisit * s * a ^ 4) := Real.sqrt_le_sqrt hKsq_le
      _ = Real.sqrt (((B * (2 : ℝ) ^ α * Real.sqrt Cvisit) * Real.sqrt s *
            a ^ (2 - α)) ^ 2) := by rw [hsq_algebra]
      _ = (B * (2 : ℝ) ^ α * Real.sqrt Cvisit) * Real.sqrt s * a ^ (2 - α) :=
          Real.sqrt_sq hP0
  exact hsqrt_bound

/-- Uniform single-shell estimate with the constant independent of `s` and
`a`, derived from `ShellVisitTimeBound`. -/
theorem shellCutKernel_timeIntegral_uniform
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hα : IsRieszExponent α) (hvisit : ShellVisitTimeBound T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ a : ℝ, 0 < a → a ≤ 1 →
      IsHilbertSchmidtKernel (vlasovMeasure f 0)
          (timeIntegratedKernel (shellCutKernel α f Φ a) 0 s) ∧
        kernelHSNorm (vlasovMeasure f 0)
            (timeIntegratedKernel (shellCutKernel α f Φ a) 0 s)
          ≤ C * Real.sqrt s * a ^ (2 - α) := by
  obtain ⟨Cvisit, hC0, hvisit'⟩ := hvisit
  obtain ⟨B, hB0, hB⟩ := pr_score_bound hbase.toC2
  refine ⟨B * (2 : ℝ) ^ α * Real.sqrt Cvisit, ?_, ?_⟩
  · have h1 : 0 ≤ (2 : ℝ) ^ α := Real.rpow_nonneg (by norm_num) _
    have h2 : 0 ≤ Real.sqrt Cvisit := Real.sqrt_nonneg _
    positivity
  · intro s hs a ha0 ha1
    exact shellCutKernel_timeIntegral_hsNorm_le (f := f) (T := T) (Φ := Φ)
      hbase hframe hα hB0 hB hC0 hvisit' hs ha0 ha1


/-! ## Dyadic shells `2^{-j-1} < |x| ≤ 2^{-j}` -/

/-- The `j`-th dyadic shell kernel `2^{-j-1} < |x_r(z)-x_r(z')| ≤ 2^{-j}`. -/
noncomputable def dyadicShellKernel (α : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (j : ℕ) : ℝ → Phase → Phase → ℝ :=
  shellCutKernel α f Φ ((2 : ℝ) ^ (-(j : ℝ)))

/-- `2^{-(j+1)} = 2^{-j}/2`, matching the shell convention `a/2 < |x| ≤ a`
with `a = 2^{-j}`. -/
lemma two_rpow_succ_neg_div_two (j : ℕ) :
    (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (-(j : ℝ)) / 2 := by
  have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  rw [hcast, show -((j : ℝ) + 1) = -(j : ℝ) + (-1) by ring,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  norm_num [Real.rpow_neg_one]
  ring

/-- The dyadic shell set `{2^{-j-1} < |x_r(z)-x_r(z')| ≤ 2^{-j}}` agrees with
`shellSet` at `a = 2^{-j}`. -/
lemma dyadicShellSet_eq (Φ : ℝ → ℝ → Phase → Phase) (j : ℕ) (t : ℝ) :
    shellSet Φ ((2 : ℝ) ^ (-(j : ℝ))) t =
      {p | (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ)) < relDistance Φ t p ∧
        relDistance Φ t p ≤ (2 : ℝ) ^ (-(j : ℝ))} := by
  have h := two_rpow_succ_neg_div_two j
  unfold shellSet
  rw [h]

lemma two_rpow_neg_pos (j : ℕ) : 0 < (2 : ℝ) ^ (-(j : ℝ)) :=
  Real.rpow_pos_of_pos (by norm_num) _

lemma two_rpow_neg_le_one (j : ℕ) : (2 : ℝ) ^ (-(j : ℝ)) ≤ 1 := by
  refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 2) ?_
  have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  linarith

/-- The dyadic exponent agrees with the geometric-ratio form
`(2^{-(2-α)})^j`. -/
lemma dyadic_exponent_eq_pow (α : ℝ) (j : ℕ) :
    (2 : ℝ) ^ (-(j : ℝ) * (2 - α)) = ((2 : ℝ) ^ (-(2 - α))) ^ j := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(2 - α))) j]
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

/-- Uniform dyadic shell estimate:
`‖∫_0^s shell_j‖_{L²(μ₀⊗μ₀)} ≤ C √s 2^{-j(2-α)}`, uniformly in `j : ℕ` and
`s ∈ [0,T+1]`, assuming `ShellVisitTimeBound`. -/
theorem dyadicShellKernel_timeIntegral_uniform
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hα : IsRieszExponent α) (hvisit : ShellVisitTimeBound T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ j : ℕ,
      IsHilbertSchmidtKernel (vlasovMeasure f 0)
          (timeIntegratedKernel (dyadicShellKernel α f Φ j) 0 s) ∧
        kernelHSNorm (vlasovMeasure f 0)
            (timeIntegratedKernel (dyadicShellKernel α f Φ j) 0 s)
          ≤ C * Real.sqrt s * (2 : ℝ) ^ (-(j : ℝ) * (2 - α)) := by
  obtain ⟨C, hC0, hC⟩ := shellCutKernel_timeIntegral_uniform
    (f := f) (T := T) (Φ := Φ) hbase hframe hα hvisit
  refine ⟨C, hC0, fun s hs j => ?_⟩
  have ha0 : (0 : ℝ) < (2 : ℝ) ^ (-(j : ℝ)) := two_rpow_neg_pos j
  have ha1 : (2 : ℝ) ^ (-(j : ℝ)) ≤ 1 := two_rpow_neg_le_one j
  have h := hC s hs ((2 : ℝ) ^ (-(j : ℝ))) ha0 ha1
  have hpow : ((2 : ℝ) ^ (-(j : ℝ))) ^ (2 - α) =
      (2 : ℝ) ^ (-(j : ℝ) * (2 - α)) := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hpow] at h
  simpa [dyadicShellKernel] using h

/-- Geometric-ratio form of the uniform dyadic bound (matching
`ShellSum.dyadicGeomRatio`). -/
theorem dyadicShellKernel_timeIntegral_uniform_geom
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    (hα : IsRieszExponent α) (hvisit : ShellVisitTimeBound T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ j : ℕ,
      IsHilbertSchmidtKernel (vlasovMeasure f 0)
          (timeIntegratedKernel (dyadicShellKernel α f Φ j) 0 s) ∧
        kernelHSNorm (vlasovMeasure f 0)
            (timeIntegratedKernel (dyadicShellKernel α f Φ j) 0 s)
          ≤ C * Real.sqrt s * ((2 : ℝ) ^ (-(2 - α))) ^ j := by
  obtain ⟨C, hC0, hC⟩ := dyadicShellKernel_timeIntegral_uniform
    (f := f) (T := T) (Φ := Φ) hbase hframe hα hvisit
  refine ⟨C, hC0, fun s hs j => ?_⟩
  have h := hC s hs j
  rw [dyadic_exponent_eq_pow α j] at h
  exact h

end RieszChaos.ProofsB
