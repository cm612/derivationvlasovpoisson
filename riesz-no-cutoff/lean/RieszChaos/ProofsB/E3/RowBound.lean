module

public import RieszChaos.ProofsB.E3.SoftGradF

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.SoftGrad

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- The symmetrised regularised generator kernel `b_v = K_v + K_v^T` in the
Vlasov frame. -/
noncomputable def bSourceKernel (χ : ℝ → ℝ) (d : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (v : ℝ) (z z' : Phase) : ℝ :=
  regularisedPulledBackKernel 2 χ d f Φ v z z' +
    regularisedPulledBackKernel 2 χ d f Φ v z' z

lemma rowL2_bSource_fixed_le
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ)
    (hT0 : 0 < T0) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℝ) (hd : 0 < d) (hd1 : d < 1)
      (r : ℝ) (hr : r ∈ softTimeInterval T0) (z : Phase),
        rowL2 (vlasovMeasure f 0) (fun z z' => bSourceKernel χ d f Φ r z z') z ≤
          C / Real.sqrt d := by
  obtain ⟨Crow, hCrow0, hCrow⟩ := rowL2_regPulled_le (f := f) (Φ := Φ) hbase hframe hT0 hχ
  obtain ⟨Ccol, hCcol0, hCcol⟩ := colL2_regPulled_le (f := f) (Φ := Φ) hbase hframe hT0 hχ
  refine ⟨Crow + Ccol, by positivity, ?_⟩
  intro d hd hd1 r hr z
  obtain ⟨Cker, hCker0, hCker⟩ :=
    regPulled_pointwise_bound_const (f := f) (Φ := Φ) hbase hframe hT0 hχ hd hd1
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    svb_soft_isProbabilityMeasure_vlasovMeasure_zero hbase hT0.le
  have hmeas := regPulled_measurable_time (f := f) (Φ := Φ) hbase hframe hT0 hχ hd hr
  have hm1 : Measurable (fun z' : Phase =>
      regularisedPulledBackKernel 2 χ d f Φ r z z') := by
    have hzmap : Measurable (fun z' : Phase => (z, z')) :=
      measurable_const.prodMk measurable_id
    have hc := hmeas.comp hzmap
    have hfun : (fun z' : Phase => regularisedPulledBackKernel 2 χ d f Φ r z z') =
        fun z' => Function.uncurry (regularisedPulledBackKernel 2 χ d f Φ r) (z, z') := by
      funext z'; rfl
    rw [hfun]; exact hc
  have hm2 : Measurable (fun z' : Phase =>
      regularisedPulledBackKernel 2 χ d f Φ r z' z) := by
    have hzmap : Measurable (fun z' : Phase => (z', z)) :=
      measurable_id.prodMk measurable_const
    have hc := hmeas.comp hzmap
    have hfun : (fun z' : Phase => regularisedPulledBackKernel 2 χ d f Φ r z' z) =
        fun z' => Function.uncurry (regularisedPulledBackKernel 2 χ d f Φ r) (z', z) := by
      funext z'; rfl
    rw [hfun]; exact hc
  have hint1 : Integrable (fun z' : Phase =>
      (regularisedPulledBackKernel 2 χ d f Φ r z z') ^ 2) (vlasovMeasure f 0) := by
    refine Integrable.of_bound (hm1.pow_const 2).aestronglyMeasurable (Cker ^ 2) ?_
    filter_upwards with z'
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hCker r hr z z') 2
  have hint2 : Integrable (fun z' : Phase =>
      (regularisedPulledBackKernel 2 χ d f Φ r z' z) ^ 2) (vlasovMeasure f 0) := by
    refine Integrable.of_bound (hm2.pow_const 2).aestronglyMeasurable (Cker ^ 2) ?_
    filter_upwards with z'
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hCker r hr z' z) 2
  have hadd := rowL2_add_le (μ := vlasovMeasure f 0)
    (Q1 := fun z z' => regularisedPulledBackKernel 2 χ d f Φ r z z')
    (Q2 := fun z z' => regularisedPulledBackKernel 2 χ d f Φ r z' z) (z := z)
    hm1.aemeasurable hm2.aemeasurable hint1 hint2
  have h1 := hCrow d hd hd1 r hr z
  have h2 := hCcol d hd hd1 r hr z
  have hfun : bSourceKernel χ d f Φ r = fun z z' =>
      regularisedPulledBackKernel 2 χ d f Φ r z z' +
        regularisedPulledBackKernel 2 χ d f Φ r z' z := rfl
  rw [hfun]
  refine hadd.trans ?_
  calc rowL2 (vlasovMeasure f 0)
        (fun z z' => regularisedPulledBackKernel 2 χ d f Φ r z z') z +
      rowL2 (vlasovMeasure f 0)
        (fun z z' => regularisedPulledBackKernel 2 χ d f Φ r z' z) z
      ≤ Crow / Real.sqrt d + Ccol / Real.sqrt d := add_le_add h1 h2
    _ = (Crow + Ccol) / Real.sqrt d := by ring


lemma bSource_continuousOn_joint_fixed_z
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ)
    (hT0 : 0 < T0) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {d : ℝ} (hd : 0 < d)
    (z : Phase) :
    ContinuousOn (fun q : ℝ × Phase => bSourceKernel χ d f Φ q.1 z q.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) := by
  have hcontP := regPulled_continuousOn_joint (T0 := T0) (f := f) (Φ := Φ)
    hbase hframe hT0 hχ hd
  have hcont1 : ContinuousOn
      (fun q : ℝ × Phase => regularisedPulledBackKernel 2 χ d f Φ q.1 z q.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) := by
    let m1 : ℝ × Phase → ℝ × (Phase × Phase) := fun q => (q.1, (z, q.2))
    have hm1 : Continuous m1 := by fun_prop
    have hmap1 : Set.MapsTo m1 (softTimeInterval T0 ×ˢ (Set.univ : Set Phase))
        (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) := by
      intro q hq; exact ⟨hq.1, mem_univ _⟩
    have := hcontP.comp hm1.continuousOn hmap1
    simpa [m1, Function.comp_def] using this
  have hcont2 : ContinuousOn
      (fun q : ℝ × Phase => regularisedPulledBackKernel 2 χ d f Φ q.1 q.2 z)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) := by
    let m2 : ℝ × Phase → ℝ × (Phase × Phase) := fun q => (q.1, (q.2, z))
    have hm2 : Continuous m2 := by fun_prop
    have hmap2 : Set.MapsTo m2 (softTimeInterval T0 ×ˢ (Set.univ : Set Phase))
        (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) := by
      intro q hq; exact ⟨hq.1, mem_univ _⟩
    have := hcontP.comp hm2.continuousOn hmap2
    simpa [m2, Function.comp_def] using this
  have hsum := hcont1.add hcont2
  refine hsum.congr ?_
  intro q hq
  rfl

lemma rowL2_bSource_linear_le
    (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ)
    (hT0 : 0 < T0) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℝ) (hd : 0 < d) (hd1 : d < 1)
      (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T0) (z : Phase),
        rowL2 (vlasovMeasure f 0)
          (fun z z' => ∫ v in a..b, bSourceKernel χ d f Φ v z z') z ≤
          C * ((b - a) / Real.sqrt d) := by
  obtain ⟨C0, hC00, hC0⟩ := rowL2_bSource_fixed_le (f := f) (Φ := Φ) hbase hframe hT0 hχ
  refine ⟨C0, hC00, ?_⟩
  intro d hd hd1
  obtain ⟨Cker, hCker0, hCker⟩ :=
    regPulled_pointwise_bound_const (f := f) (Φ := Φ) hbase hframe hT0 hχ hd hd1
  intro a b ha hab hbT z
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    svb_soft_isProbabilityMeasure_vlasovMeasure_zero hbase hT0.le
  have hcont := bSource_continuousOn_joint_fixed_z (T0 := T0) (f := f) (Φ := Φ)
    hbase hframe hT0 hχ hd z
  have hSsub : Set.Icc a b ⊆ softTimeInterval T0 := fun v hv =>
    ⟨le_trans ha hv.1, le_trans hv.2 hbT⟩
  have hjoint : ContinuousOn (fun q : ℝ × Phase => bSourceKernel χ d f Φ q.1 z q.2)
      (Set.Icc a b ×ˢ (Set.univ : Set Phase)) :=
    hcont.mono (Set.prod_mono hSsub (subset_univ _))
  have hmeas : AEStronglyMeasurable (fun q : ℝ × Phase => bSourceKernel χ d f Φ q.1 z q.2)
      ((volume.restrict (Set.uIoc a b)).prod (vlasovMeasure f 0)) :=
    aeStronglyMeasurable_interval_prod_gen (T0 := T0) (ν := vlasovMeasure f 0)
      hcont ha hbT hab
  have hbound : ∃ CK, ∀ v ∈ Set.Icc a b, ∀ z z',
      |bSourceKernel χ d f Φ v z z'| ≤ CK := by
    refine ⟨2 * Cker, fun v hv z z' => ?_⟩
    dsimp [bSourceKernel]
    have h1 := hCker v (hSsub hv) z z'
    have h2 := hCker v (hSsub hv) z' z
    calc |regularisedPulledBackKernel 2 χ d f Φ v z z' +
          regularisedPulledBackKernel 2 χ d f Φ v z' z|
        ≤ |regularisedPulledBackKernel 2 χ d f Φ v z z'| +
          |regularisedPulledBackKernel 2 χ d f Φ v z' z| := abs_add_le _ _
      _ ≤ Cker + Cker := add_le_add h1 h2
      _ = 2 * Cker := by ring
  have hM : ∀ v ∈ Set.Icc a b, ∀ z,
      rowL2 (vlasovMeasure f 0) (fun z z' => bSourceKernel χ d f Φ v z z') z ≤
        C0 / Real.sqrt d := by
    intro v hv z
    exact hC0 d hd hd1 v (hSsub hv) z
  have h := rowL2_timeIntegral_le (μ := vlasovMeasure f 0) (K := bSourceKernel χ d f Φ)
    hab (by positivity) z hjoint hmeas hbound hM
  calc rowL2 (vlasovMeasure f 0)
        (fun z z' => ∫ v in a..b, bSourceKernel χ d f Φ v z z') z
      ≤ (b - a) * (C0 / Real.sqrt d) := h
    _ = C0 * ((b - a) / Real.sqrt d) := by ring

end RieszChaos.ProofsB.SoftGrad
