module

public import RieszChaos.ProofsB.E3.CompKernelFacts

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
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma canonK_rowcol_real
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ CR : ℝ, 0 ≤ CR ∧ ∀ u ∈ softTimeInterval T0,
      (∀ z : Phase, ∫ w : Phase,
        |regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ u z w|
          ∂(vlasovMeasure f 0) ≤ CR) ∧
      (∀ z' : Phase, ∫ w : Phase,
        |regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ u w z'|
          ∂(vlasovMeasure f 0) ≤ CR) := by
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hΦfields : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  have hd : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega)
  obtain ⟨CR, hCR0, hRC⟩ := m4_Kx_rowcol hf hΦfields hT0 hχ
  refine ⟨CR, hCR0, fun u hu => ⟨?_, ?_⟩⟩
  · intro z
    have hcont : Continuous (fun w : Phase =>
        regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ u z w) := by
      have hcontP := regPulled_continuousOn_joint (T0 := T0) (f := f) (Φ := Φ)
        hf hΦfields hT0 hχ hd
      have hmap : Set.MapsTo (fun w : Phase => ((u, (z, w)) : ℝ × (Phase × Phase)))
          (Set.univ : Set Phase) (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
        fun w _ => ⟨hu, mem_univ _⟩
      have hmapfn : Continuous (fun w : Phase => ((u, (z, w)) : ℝ × (Phase × Phase))) :=
        (continuous_const (y := u)).prodMk (continuous_const.prodMk continuous_id)
      have hc := hcontP.comp hmapfn.continuousOn hmap
      exact continuousOn_univ.mp (by simpa [Function.comp_def] using hc)
    exact m4_abs_integral_le_of_lintegral hcont hCR0 ((hRC (softCutoffScale σ N) hd u hu).1 z)
  · intro z'
    have hcont : Continuous (fun w : Phase =>
        regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ u w z') := by
      have hcontP := regPulled_continuousOn_joint (T0 := T0) (f := f) (Φ := Φ)
        hf hΦfields hT0 hχ hd
      have hmap : Set.MapsTo (fun w : Phase => ((u, (w, z')) : ℝ × (Phase × Phase)))
          (Set.univ : Set Phase) (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
        fun w _ => ⟨hu, mem_univ _⟩
      have hmapfn : Continuous (fun w : Phase => ((u, (w, z')) : ℝ × (Phase × Phase))) :=
        (continuous_const (y := u)).prodMk (continuous_id.prodMk continuous_const)
      have hc := hcontP.comp hmapfn.continuousOn hmap
      exact continuousOn_univ.mp (by simpa [Function.comp_def] using hc)
    exact m4_abs_integral_le_of_lintegral hcont hCR0 ((hRC (softCutoffScale σ N) hd u hu).2 z')

/-- Measurability and square-integrability in `z'` of a time integral of a
jointly continuous kernel family on a compact time interval. -/
lemma timeIntegral_kernel_measurable_integrable {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : ℝ → Phase → Phase → ℝ} {a b : ℝ} (z : Phase) {T0 : ℝ}
    (hcont : ContinuousOn (fun q : ℝ × Phase => K q.1 z q.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)))
    (ha : 0 ≤ a) (hbT : b ≤ T0) (hab : a ≤ b)
    {M : ℝ} (hM0 : 0 ≤ M) (hbound : ∀ u ∈ Set.Icc a b, ∀ z' : Phase, |K u z z'| ≤ M) :
    AEMeasurable (fun z' : Phase => ∫ u in a..b, K u z z') μ ∧
      Integrable (fun z' : Phase => (∫ u in a..b, K u z z') ^ 2) μ := by
  set ν : Measure ℝ := volume.restrict (Set.uIoc a b) with hνdef
  have hvolfin : volume (Set.uIoc a b) ≠ ⊤ := by
    rw [Set.uIoc_of_le hab, Real.volume_Ioc]; simp
  haveI hfin : IsFiniteMeasure ν := by rw [hνdef]; exact isFiniteMeasure_restrict.2 hvolfin
  have hmeas : AEStronglyMeasurable (fun q : ℝ × Phase => K q.1 z q.2) (ν.prod μ) := by
    rw [hνdef]
    exact aeStronglyMeasurable_interval_prod_gen (T0 := T0) (ν := μ) hcont ha hbT hab
  have hmeas_sw : AEStronglyMeasurable (fun q : Phase × ℝ => K q.2 z q.1) (μ.prod ν) := by
    have hmp := Measure.measurePreserving_swap (μ := μ) (ν := ν)
    have hcomp := hmeas.comp_measurePreserving hmp
    simpa [Function.comp_def, Prod.swap] using hcomp
  have hint_meas := hmeas_sw.integral_prod_right'
  have hA : AEMeasurable (fun z' : Phase => ∫ u in a..b, K u z z') μ := by
    refine hint_meas.aemeasurable.congr ?_
    exact Filter.Eventually.of_forall fun z' => by
      simp only []
      rw [hνdef, Set.uIoc_of_le hab, ← intervalIntegral.integral_of_le hab]
  refine ⟨hA, ?_⟩
  have hbound_int : ∀ z' : Phase, |∫ u in a..b, K u z z'| ≤ M * (b - a) := by
    intro z'
    have hcont_v : ContinuousOn (fun u => K u z z') (Set.Icc a b) := by
      have hmap : Set.MapsTo (fun u : ℝ => ((u, z') : ℝ × Phase)) (Set.Icc a b)
          (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) :=
        fun u hu => ⟨⟨le_trans ha hu.1, le_trans hu.2 hbT⟩, mem_univ z'⟩
      have hc := hcont.comp
        ((continuous_id (X := ℝ)).prodMk (continuous_const (y := z'))).continuousOn hmap
      simpa [Function.comp_def] using hc
    have hnorm : ‖∫ u in a..b, K u z z'‖ ≤ M * |b - a| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
      intro u hu
      rw [Set.uIoc_of_le hab] at hu
      have huI : u ∈ Set.Icc a b := ⟨le_of_lt hu.1, hu.2⟩
      rw [Real.norm_eq_abs]
      exact hbound u huI z'
    rw [Real.norm_eq_abs] at hnorm
    have hbma : |b - a| = b - a := abs_of_nonneg (sub_nonneg.mpr hab)
    rwa [hbma] at hnorm
  refine Integrable.of_bound (hA.pow_const 2).aestronglyMeasurable ((M * (b - a)) ^ 2) ?_
  filter_upwards with z'
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hbound_int z') 2


lemma canonK_bound
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ CK : ℝ, 0 ≤ CK ∧ ∀ u ∈ softTimeInterval T0, ∀ z z' : Phase,
      |canonK χ (softCutoffScale σ N) f Φ u z z'| ≤ CK := by
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hΦfields : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  obtain ⟨C1, hC10, hC1⟩ := m4_Kx_bound (T0 := T0) (f := f) hf hΦfields hT0 hχ
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega)
  have hd1 : softCutoffScale σ N ≤ 1 := by
    rcases Nat.eq_or_lt_of_le hN with h | h
    · rw [← h]; exact le_of_eq (softCutoffScale_one σ)
    · exact le_of_lt (softCutoffScale_lt_one hb.hσ0 h)
  refine ⟨C1 / (softCutoffScale σ N) ^ 2, by positivity, fun u hu z z' => ?_⟩
  exact hC1 (softCutoffScale σ N) hd0 hd1 u hu z z'

lemma canonP_uniform_bound
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ CP : ℝ, 0 ≤ CP ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
        |m6CanonP hb hΦ N s t z z'| ≤ CP / softCutoffScale σ N :=
  m4_canonP_bounded_all hb hΦ

lemma m6CanonP_volterra_decomp
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {N : ℕ} (hN : 1 ≤ N) {s Tau : ℝ}
    (hs : s ∈ softTimeInterval T0) (hTau : Tau ∈ softTimeInterval T0) (hsTau : s ≤ Tau)
    (z z' : Phase) :
    m6CanonP hb hΦ N s Tau z z' =
      (∫ u in s..Tau, bSourceKernel χ (softCutoffScale σ N) f Φ u z z') -
      (∫ u in s..Tau, adjCompKernel (vlasovMeasure f 0)
        (canonK χ (softCutoffScale σ N) f Φ)
        (fun r z z' => m6CanonP hb hΦ N r Tau z z') u z z') -
      (∫ u in s..Tau, rightCompKernel (vlasovMeasure f 0)
        (canonK χ (softCutoffScale σ N) f Φ)
        (fun r z z' => m6CanonP hb hΦ N r Tau z z') u z z') := by
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hb.limiting hb.hT0
  let Kfun : ℝ → Phase → Phase → ℝ := canonK χ (softCutoffScale σ N) f Φ
  let Pfun : ℝ → Phase → Phase → ℝ := fun r z z' => m6CanonP hb hΦ N r Tau z z'
  let B : ℝ → ℝ := fun u => bSourceKernel χ (softCutoffScale σ N) f Φ u z z'
  let C1 : ℝ → ℝ := fun u => adjCompKernel (vlasovMeasure f 0) Kfun Pfun u z z'
  let C2 : ℝ → ℝ := fun u => rightCompKernel (vlasovMeasure f 0) Kfun Pfun u z z'
  have hvol := m6CanonP_volterra hb hΦ hN hs hTau hsTau z z'
  have hbi : ∀ u, bi_Gk (vlasovMeasure f 0) Kfun Pfun u z z' = -B u + C1 u + C2 u := by
    intro u
    dsimp [bi_Gk, B, C1, C2, Kfun, canonK, adjCompKernel, rightCompKernel,
      bSourceKernel, transposedKernel, kernelComposition]
  have hBcont : ContinuousOn (fun u : ℝ => B u) (Set.Icc s Tau) := by
    have hdpos0 : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega)
    have hBs := bSource_continuousOn_joint_fixed_z (T0 := T0) (f := f) (Φ := Φ)
      hb.limiting (m6_frameFields hΦ) hb.hT0 hb.cutoff
      (d := softCutoffScale σ N) hdpos0 z
    have hmap : Set.MapsTo (fun u : ℝ => ((u, z') : ℝ × Phase)) (Set.Icc s Tau)
        (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) :=
      fun u hu => ⟨⟨le_trans hs.1 hu.1, le_trans hu.2 hTau.2⟩, mem_univ z'⟩
    have hmapfn : Continuous (fun u : ℝ => ((u, z') : ℝ × Phase)) :=
      (continuous_id (X := ℝ)).prodMk continuous_const
    have hc := hBs.comp hmapfn.continuousOn hmap
    have hc' : ContinuousOn (fun u : ℝ => bSourceKernel χ (softCutoffScale σ N) f Φ u z z')
        (Set.Icc s Tau) := by
      simpa [Function.comp_def] using hc
    exact hc'
  have hKc : ContinuousOn (fun q : ℝ × (Phase × Phase) => Kfun q.1 q.2.1 q.2.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) := by
    have hdpos0 : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega)
    simpa [Kfun, canonK] using
      (regPulled_continuousOn_joint (T0 := T0) (f := f) (Φ := Φ) hb.limiting
        (m6_frameFields hΦ) hb.hT0 hb.cutoff (R := softCutoffScale σ N) hdpos0)
  have hPc : ContinuousOn (fun q : ℝ × (Phase × Phase) => Pfun q.1 q.2.1 q.2.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
    (m6CanonP_continuous_fixed_t hb hΦ hN Tau).continuousOn
  obtain ⟨CK, hCK0, hCKb⟩ := canonK_bound hb hΦ hN
  obtain ⟨CP, hCP0, hCPb⟩ := canonP_uniform_bound hb hΦ
  have hdpos : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega)
  have hPb : ∀ u ∈ softTimeInterval T0, ∀ z z' : Phase, |Pfun u z z'| ≤ CP / softCutoffScale σ N :=
    fun u hu z z' => hCPb N hN u hu Tau hTau z z'
  have hC1cont : ContinuousOn (fun q : ℝ × (Phase × Phase) =>
      adjCompKernel (vlasovMeasure f 0) Kfun Pfun q.1 q.2.1 q.2.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
    adjCompKernel_continuousOn (μ := vlasovMeasure f 0) hCK0 (div_nonneg hCP0 hdpos.le)
      hKc hPc hCKb hPb
  have hC2cont : ContinuousOn (fun q : ℝ × (Phase × Phase) =>
      rightCompKernel (vlasovMeasure f 0) Kfun Pfun q.1 q.2.1 q.2.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
    rightCompKernel_continuousOn (μ := vlasovMeasure f 0) hCK0 (div_nonneg hCP0 hdpos.le)
      hKc hPc hCKb hPb
  have hC1slice : ContinuousOn (fun u : ℝ => C1 u) (Set.Icc s Tau) := by
    have hmap : Set.MapsTo (fun u : ℝ => ((u, (z, z')) : ℝ × (Phase × Phase)))
        (Set.Icc s Tau) (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
      fun u hu => ⟨⟨le_trans hs.1 hu.1, le_trans hu.2 hTau.2⟩, mem_univ _⟩
    have hmapfn : Continuous (fun u : ℝ => ((u, (z, z')) : ℝ × (Phase × Phase))) :=
      (continuous_id (X := ℝ)).prodMk continuous_const
    have hc := hC1cont.comp hmapfn.continuousOn hmap
    simpa [Function.comp_def, C1] using hc
  have hC2slice : ContinuousOn (fun u : ℝ => C2 u) (Set.Icc s Tau) := by
    have hmap : Set.MapsTo (fun u : ℝ => ((u, (z, z')) : ℝ × (Phase × Phase)))
        (Set.Icc s Tau) (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
      fun u hu => ⟨⟨le_trans hs.1 hu.1, le_trans hu.2 hTau.2⟩, mem_univ _⟩
    have hmapfn : Continuous (fun u : ℝ => ((u, (z, z')) : ℝ × (Phase × Phase))) :=
      (continuous_id (X := ℝ)).prodMk continuous_const
    have hc := hC2cont.comp hmapfn.continuousOn hmap
    simpa [Function.comp_def, C2] using hc
  have hBint : IntervalIntegrable B volume s Tau := by
    have : ContinuousOn B (Set.uIcc s Tau) := by rwa [Set.uIcc_of_le hsTau]
    exact this.intervalIntegrable
  have hC1int : IntervalIntegrable C1 volume s Tau := by
    have : ContinuousOn C1 (Set.uIcc s Tau) := by rwa [Set.uIcc_of_le hsTau]
    exact this.intervalIntegrable
  have hC2int : IntervalIntegrable C2 volume s Tau := by
    have : ContinuousOn C2 (Set.uIcc s Tau) := by rwa [Set.uIcc_of_le hsTau]
    exact this.intervalIntegrable
  have hnegBint : IntervalIntegrable (fun u => -B u) volume s Tau := hBint.neg
  have hint_bi : ∫ u in s..Tau, bi_Gk (vlasovMeasure f 0) Kfun Pfun u z z' =
      (-∫ u in s..Tau, B u) + (∫ u in s..Tau, C1 u) + (∫ u in s..Tau, C2 u) := by
    rw [intervalIntegral.integral_congr (fun u _ => hbi u)]
    rw [intervalIntegral.integral_add (hnegBint.add hC1int) hC2int,
      intervalIntegral.integral_add hnegBint hC1int, intervalIntegral.integral_neg]
  rw [hvol, hint_bi]
  ring


lemma rowL2_neg {μ : Measure Phase} (Q : Phase → Phase → ℝ) (z : Phase) :
    rowL2 μ (fun z z' => -Q z z') z = rowL2 μ Q z := by
  unfold rowL2
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
  ring

lemma rowL2_sub_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Q1 Q2 : Phase → Phase → ℝ} {z : Phase}
    (hm1 : AEMeasurable (fun z' => Q1 z z') μ)
    (hm2 : AEMeasurable (fun z' => Q2 z z') μ)
    (hint1 : Integrable (fun z' => (Q1 z z') ^ 2) μ)
    (hint2 : Integrable (fun z' => (Q2 z z') ^ 2) μ) :
    rowL2 μ (fun z z' => Q1 z z' - Q2 z z') z ≤
      rowL2 μ Q1 z + rowL2 μ Q2 z := by
  have hneg_meas : AEMeasurable (fun z' => -Q2 z z') μ := hm2.neg
  have hneg_int : Integrable (fun z' => (-Q2 z z') ^ 2) μ := by
    refine hint2.congr (Filter.Eventually.of_forall fun z' => ?_)
    ring
  have hsub : (fun z z' => Q1 z z' - Q2 z z') =
      fun z z' => Q1 z z' + (-Q2 z z') := by
    funext z z'; ring
  rw [hsub]
  have h := rowL2_add_le (μ := μ) (Q1 := Q1) (Q2 := fun z z' => -Q2 z z') (z := z)
    hm1 hneg_meas hint1 hneg_int
  have hneg : rowL2 μ (fun z z' => -Q2 z z') z = rowL2 μ Q2 z := rowL2_neg Q2 z
  simpa [hneg] using h

lemma sourceMin_mono {c d : ℝ} (hc0 : 0 ≤ c) (hd0 : 0 < d)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) :
    min (Real.sqrt (a * c)) (a / Real.sqrt d) ≤
      min (Real.sqrt (b * c)) (b / Real.sqrt d) := by
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hA : Real.sqrt (a * c) ≤ Real.sqrt (b * c) := by
    refine Real.sqrt_le_sqrt ?_
    exact mul_le_mul_of_nonneg_right hab hc0
  have hB : a / Real.sqrt d ≤ b / Real.sqrt d :=
    div_le_div_of_nonneg_right hab hsd.le
  exact min_le_min hA hB



lemma K_rowcol_real_uniform
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ CR : ℝ, 0 ≤ CR ∧ ∀ R : ℝ, 0 < R → ∀ u ∈ softTimeInterval T0,
      (∀ z : Phase, ∫ w : Phase,
        |regularisedPulledBackKernel 2 χ R f Φ u z w| ∂(vlasovMeasure f 0) ≤ CR) ∧
      (∀ z' : Phase, ∫ w : Phase,
        |regularisedPulledBackKernel 2 χ R f Φ u w z'| ∂(vlasovMeasure f 0) ≤ CR) := by
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hΦfields : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  obtain ⟨CR, hCR0, hRC⟩ := m4_Kx_rowcol hf hΦfields hT0 hχ
  refine ⟨CR, hCR0, fun R hR u hu => ⟨?_, ?_⟩⟩
  · intro z
    have hcont : Continuous (fun w : Phase =>
        regularisedPulledBackKernel 2 χ R f Φ u z w) := by
      have hcontP := regPulled_continuousOn_joint (T0 := T0) (f := f) (Φ := Φ)
        hf hΦfields hT0 hχ hR
      have hmap : Set.MapsTo (fun w : Phase => ((u, (z, w)) : ℝ × (Phase × Phase)))
          (Set.univ : Set Phase) (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
        fun w _ => ⟨hu, mem_univ _⟩
      have hmapfn : Continuous (fun w : Phase => ((u, (z, w)) : ℝ × (Phase × Phase))) :=
        (continuous_const (y := u)).prodMk (continuous_const.prodMk continuous_id)
      have hc := hcontP.comp hmapfn.continuousOn hmap
      exact continuousOn_univ.mp (by simpa [Function.comp_def] using hc)
    exact m4_abs_integral_le_of_lintegral hcont hCR0 ((hRC R hR u hu).1 z)
  · intro z'
    have hcont : Continuous (fun w : Phase =>
        regularisedPulledBackKernel 2 χ R f Φ u w z') := by
      have hcontP := regPulled_continuousOn_joint (T0 := T0) (f := f) (Φ := Φ)
        hf hΦfields hT0 hχ hR
      have hmap : Set.MapsTo (fun w : Phase => ((u, (w, z')) : ℝ × (Phase × Phase)))
          (Set.univ : Set Phase) (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
        fun w _ => ⟨hu, mem_univ _⟩
      have hmapfn : Continuous (fun w : Phase => ((u, (w, z')) : ℝ × (Phase × Phase))) :=
        (continuous_const (y := u)).prodMk (continuous_id.prodMk continuous_const)
      have hc := hcontP.comp hmapfn.continuousOn hmap
      exact continuousOn_univ.mp (by simpa [Function.comp_def] using hc)
    exact m4_abs_integral_le_of_lintegral hcont hCR0 ((hRC R hR u hu).2 z')

end RieszChaos.ProofsB.SoftGrad
