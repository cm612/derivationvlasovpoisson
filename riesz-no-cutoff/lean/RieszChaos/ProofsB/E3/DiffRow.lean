module

public import RieszChaos.ProofsB.E3.SingleRow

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

lemma rowL2_sub_le_of_bounded {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Q1 Q2 : Phase → Phase → ℝ} {z : Phase} {B1 B2 : ℝ}
    (hB10 : 0 ≤ B1) (hB20 : 0 ≤ B2)
    (hm1 : AEMeasurable (fun z' => Q1 z z') μ)
    (hm2 : AEMeasurable (fun z' => Q2 z z') μ)
    (hb1 : ∀ z' : Phase, |Q1 z z'| ≤ B1)
    (hb2 : ∀ z' : Phase, |Q2 z z'| ≤ B2) :
    rowL2 μ (fun z z' => Q1 z z' - Q2 z z') z ≤
      rowL2 μ Q1 z + rowL2 μ Q2 z := by
  have hint1 : Integrable (fun z' : Phase => (Q1 z z') ^ 2) μ := by
    refine Integrable.of_bound (hm1.pow_const 2).aestronglyMeasurable (B1 ^ 2)
      (Filter.Eventually.of_forall fun z' => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb1 z') 2
  have hint2 : Integrable (fun z' : Phase => (Q2 z z') ^ 2) μ := by
    refine Integrable.of_bound (hm2.pow_const 2).aestronglyMeasurable (B2 ^ 2)
      (Filter.Eventually.of_forall fun z' => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb2 z') 2
  exact rowL2_sub_le (μ := μ) hm1 hm2 hint1 hint2


lemma m6CanonP_diff_decomp
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {N : ℕ} (hN : 1 ≤ N) {s t Tau : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (hTau : Tau ∈ softTimeInterval T0) (hst : s ≤ t) (htTau : t ≤ Tau)
    (z z' : Phase) :
    m6CanonP hb hΦ N s Tau z z' - m6CanonP hb hΦ N s t z z' =
      (∫ u in t..Tau, bSourceKernel χ (softCutoffScale σ N) f Φ u z z') -
      (∫ u in s..t, adjCompKernel (vlasovMeasure f 0)
        (canonK χ (softCutoffScale σ N) f Φ)
        (fun r z z' => m6CanonP hb hΦ N r Tau z z' -
          m6CanonP hb hΦ N r t z z') u z z') -
      (∫ u in s..t, rightCompKernel (vlasovMeasure f 0)
        (canonK χ (softCutoffScale σ N) f Φ)
        (fun r z z' => m6CanonP hb hΦ N r Tau z z' -
          m6CanonP hb hΦ N r t z z') u z z') -
      (∫ u in t..Tau, adjCompKernel (vlasovMeasure f 0)
        (canonK χ (softCutoffScale σ N) f Φ)
        (fun r z z' => m6CanonP hb hΦ N r Tau z z') u z z') -
      (∫ u in t..Tau, rightCompKernel (vlasovMeasure f 0)
        (canonK χ (softCutoffScale σ N) f Φ)
        (fun r z z' => m6CanonP hb hΦ N r Tau z z') u z z') := by
  classical
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hΦfields : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega)
  obtain ⟨CP, hCP0, hCPb⟩ := canonP_uniform_bound hb hΦ
  obtain ⟨CK, hCK0, hCKb⟩ := canonK_bound hb hΦ hN
  have hCPd0 : 0 ≤ CP / softCutoffScale σ N := div_nonneg hCP0 hd0.le
  let d : ℝ := softCutoffScale σ N
  let Kfun : ℝ → Phase → Phase → ℝ := fun r z z' =>
    regularisedPulledBackKernel 2 χ d f Φ r z z'
  let Pk : ℝ → ℝ → Phase → Phase → ℝ := fun u T z z' => m6CanonP hb hΦ N u T z z'
  have hKc_full : ContinuousOn (fun q : ℝ × (Phase × Phase) => Kfun q.1 q.2.1 q.2.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) := by
    simpa [Kfun, d] using
      (regPulled_continuousOn_joint (T0 := T0) (f := f) (Φ := Φ) hf hΦfields hT0 hχ
        (R := softCutoffScale σ N) hd0)
  have hKb_full : ∀ u ∈ softTimeInterval T0, ∀ z z' : Phase, |Kfun u z z'| ≤ CK := by
    intro u hu z z'
    simpa [Kfun, d, canonK] using hCKb u hu z z'
  have hPc_full : ∀ T ∈ softTimeInterval T0,
      ContinuousOn (fun q : ℝ × (Phase × Phase) => Pk q.1 T q.2.1 q.2.2)
        (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
    fun T _ => (m6CanonP_continuous_fixed_t hb hΦ hN T).continuousOn
  have hPb_full : ∀ T ∈ softTimeInterval T0, ∀ u ∈ softTimeInterval T0,
      ∀ z z' : Phase, |Pk u T z z'| ≤ CP / d := by
    intro T hT u hu z z'
    exact hCPb N hN u hu T hT z z'
  have hC1_full : ∀ T ∈ softTimeInterval T0,
      ContinuousOn (fun q : ℝ × (Phase × Phase) =>
        adjCompKernel (vlasovMeasure f 0) Kfun (fun r z z' => Pk r T z z') q.1 q.2.1 q.2.2)
        (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) := by
    intro T hT
    exact adjCompKernel_continuousOn (μ := vlasovMeasure f 0) hCK0 hCPd0
      hKc_full (hPc_full T hT) hKb_full (hPb_full T hT)
  have hC2_full : ∀ T ∈ softTimeInterval T0,
      ContinuousOn (fun q : ℝ × (Phase × Phase) =>
        rightCompKernel (vlasovMeasure f 0) Kfun (fun r z z' => Pk r T z z') q.1 q.2.1 q.2.2)
        (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) := by
    intro T hT
    exact rightCompKernel_continuousOn (μ := vlasovMeasure f 0) hCK0 hCPd0
      hKc_full (hPc_full T hT) hKb_full (hPb_full T hT)
  let Bf : ℝ → ℝ := fun u => bSourceKernel χ d f Φ u z z'
  let C1T : ℝ → ℝ := fun u => adjCompKernel (vlasovMeasure f 0) Kfun
    (fun r z z' => Pk r Tau z z') u z z'
  let C2T : ℝ → ℝ := fun u => rightCompKernel (vlasovMeasure f 0) Kfun
    (fun r z z' => Pk r Tau z z') u z z'
  let C1t : ℝ → ℝ := fun u => adjCompKernel (vlasovMeasure f 0) Kfun
    (fun r z z' => Pk r t z z') u z z'
  let C2t : ℝ → ℝ := fun u => rightCompKernel (vlasovMeasure f 0) Kfun
    (fun r z z' => Pk r t z z') u z z'
  let C1Q : ℝ → ℝ := fun u => adjCompKernel (vlasovMeasure f 0) Kfun
    (fun r z z' => Pk r Tau z z' - Pk r t z z') u z z'
  let C2Q : ℝ → ℝ := fun u => rightCompKernel (vlasovMeasure f 0) Kfun
    (fun r z z' => Pk r Tau z z' - Pk r t z z') u z z'
  have hIBcont : ContinuousOn Bf (Set.Icc s Tau) := by
    have hBs := bSource_continuousOn_joint_fixed_z (T0 := T0) (f := f) (Φ := Φ)
      hf hΦfields hT0 hχ (d := softCutoffScale σ N) hd0 z
    have hmap : Set.MapsTo (fun u : ℝ => ((u, z') : ℝ × Phase)) (Set.Icc s Tau)
        (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) :=
      fun u hu => ⟨⟨le_trans hs.1 hu.1, le_trans hu.2 hTau.2⟩, mem_univ z'⟩
    have hmapfn : Continuous (fun u : ℝ => ((u, z') : ℝ × Phase)) :=
      (continuous_id (X := ℝ)).prodMk continuous_const
    have hc := hBs.comp hmapfn.continuousOn hmap
    simpa [Function.comp_def, Bf, d] using hc
  have hslice : ∀ (T : ℝ), T ∈ softTimeInterval T0 →
      (ContinuousOn (fun u : ℝ => adjCompKernel (vlasovMeasure f 0) Kfun
        (fun r z z' => Pk r T z z') u z z') (Set.Icc s Tau)) ∧
      (ContinuousOn (fun u : ℝ => rightCompKernel (vlasovMeasure f 0) Kfun
        (fun r z z' => Pk r T z z') u z z') (Set.Icc s Tau)) := by
    intro T hT
    have hmap : Set.MapsTo (fun u : ℝ => ((u, (z, z')) : ℝ × (Phase × Phase)))
        (Set.Icc s Tau) (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
      fun u hu => ⟨⟨le_trans hs.1 hu.1, le_trans hu.2 hTau.2⟩, mem_univ _⟩
    have hmapfn : Continuous (fun u : ℝ => ((u, (z, z')) : ℝ × (Phase × Phase))) :=
      (continuous_id (X := ℝ)).prodMk continuous_const
    constructor
    · have hc := (hC1_full T hT).comp hmapfn.continuousOn hmap
      simpa [Function.comp_def] using hc
    · have hc := (hC2_full T hT).comp hmapfn.continuousOn hmap
      simpa [Function.comp_def] using hc
  have hIC1T : ContinuousOn C1T (Set.Icc s Tau) := by
    simpa [C1T] using (hslice Tau hTau).1
  have hIC2T : ContinuousOn C2T (Set.Icc s Tau) := by
    simpa [C2T] using (hslice Tau hTau).2
  have hIC1t : ContinuousOn C1t (Set.Icc s Tau) := by
    simpa [C1t] using (hslice t ht).1
  have hIC2t : ContinuousOn C2t (Set.Icc s Tau) := by
    simpa [C2t] using (hslice t ht).2
  have hI_sub : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc s Tau) →
      IntervalIntegrable f volume s Tau := by
    intro f hf
    have : ContinuousOn f (Set.uIcc s Tau) := by
      simpa [Set.uIcc_of_le (le_trans hst htTau)] using hf
    exact this.intervalIntegrable
  have hIBint := hI_sub Bf hIBcont
  have hIC1Tint := hI_sub C1T hIC1T
  have hIC2Tint := hI_sub C2T hIC2T
  have hIC1tint := hI_sub C1t hIC1t
  have hIC2tint := hI_sub C2t hIC2t
  have hsub1 : Set.uIcc s t ⊆ Set.uIcc s Tau := by
    simpa [Set.uIcc_of_le (le_trans hst htTau), Set.uIcc_of_le hst] using
      (Set.Icc_subset_Icc le_rfl htTau : Set.Icc s t ⊆ Set.Icc s Tau)
  have hsub2 : Set.uIcc t Tau ⊆ Set.uIcc s Tau := by
    simpa [Set.uIcc_of_le (le_trans hst htTau), Set.uIcc_of_le htTau] using
      (Set.Icc_subset_Icc hst le_rfl : Set.Icc t Tau ⊆ Set.Icc s Tau)
  have hsplit : ∀ f : ℝ → ℝ, IntervalIntegrable f volume s Tau →
      (∫ u in s..Tau, f u) = (∫ u in s..t, f u) + (∫ u in t..Tau, f u) := by
    intro f hf
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hf.mono_set hsub1) (hf.mono_set hsub2)).symm
  have hlin1 : ∀ u ∈ Set.Icc s t,
      C1T u - C1t u = C1Q u := by
    intro u hu
    have huS : u ∈ softTimeInterval T0 := ⟨le_trans hs.1 hu.1, le_trans hu.2 (le_trans htTau hTau.2)⟩
    have hcont1 : Continuous (fun w : Phase => Kfun u w z) := by
      have hmap : Set.MapsTo (fun w : Phase => (u, (w, z)))
          (Set.univ : Set Phase) (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
        fun w _ => ⟨huS, mem_univ _⟩
      have hc := hKc_full.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn hmap
      exact continuousOn_univ.mp (by simpa [Function.comp_def] using hc)
    have hcontP1 : Continuous (fun w : Phase => Kfun u w z * Pk u Tau w z') := by
      have hcontP : Continuous (fun w : Phase => Pk u Tau w z') := by
        have hmap : Set.MapsTo (fun w : Phase => (u, (w, z')))
            (Set.univ : Set Phase) (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
          fun w _ => ⟨huS, mem_univ _⟩
        have hc := (hPc_full Tau hTau).comp
          (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn hmap
        exact continuousOn_univ.mp (by simpa [Function.comp_def] using hc)
      exact hcont1.mul hcontP
    have hcontP0 : Continuous (fun w : Phase => Kfun u w z * Pk u t w z') := by
      have hcontP : Continuous (fun w : Phase => Pk u t w z') := by
        have hmap : Set.MapsTo (fun w : Phase => (u, (w, z')))
            (Set.univ : Set Phase) (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
          fun w _ => ⟨huS, mem_univ _⟩
        have hc := (hPc_full t ht).comp
          (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn hmap
        exact continuousOn_univ.mp (by simpa [Function.comp_def] using hc)
      exact hcont1.mul hcontP
    have hint1 : Integrable (fun w : Phase => Kfun u w z * Pk u Tau w z') (vlasovMeasure f 0) := by
      refine Integrable.of_bound hcontP1.aestronglyMeasurable (CK * (CP / d)) ?_
      filter_upwards with w
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hKb_full u huS w z) (hPb_full Tau hTau u huS w z')
        (abs_nonneg _) hCK0
    have hint0 : Integrable (fun w : Phase => Kfun u w z * Pk u t w z') (vlasovMeasure f 0) := by
      refine Integrable.of_bound hcontP0.aestronglyMeasurable (CK * (CP / d)) ?_
      filter_upwards with w
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hKb_full u huS w z) (hPb_full t ht u huS w z')
        (abs_nonneg _) hCK0
    dsimp [C1T, C1t, C1Q, adjCompKernel]
    rw [← integral_sub hint1 hint0]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    dsimp [Pk]
    ring
  have hlin2 : ∀ u ∈ Set.Icc s t,
      C2T u - C2t u = C2Q u := by
    intro u hu
    have huS : u ∈ softTimeInterval T0 := ⟨le_trans hs.1 hu.1, le_trans hu.2 (le_trans htTau hTau.2)⟩
    have hcontK : Continuous (fun w : Phase => Kfun u w z') := by
      have hmap : Set.MapsTo (fun w : Phase => (u, (w, z')))
          (Set.univ : Set Phase) (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
        fun w _ => ⟨huS, mem_univ _⟩
      have hc := hKc_full.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn hmap
      exact continuousOn_univ.mp (by simpa [Function.comp_def] using hc)
    have hcontP1 : Continuous (fun w : Phase => Pk u Tau z w * Kfun u w z') := by
      have hcontP : Continuous (fun w : Phase => Pk u Tau z w) := by
        have hmap : Set.MapsTo (fun w : Phase => (u, (z, w)))
            (Set.univ : Set Phase) (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
          fun w _ => ⟨huS, mem_univ _⟩
        have hc := (hPc_full Tau hTau).comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn hmap
        exact continuousOn_univ.mp (by simpa [Function.comp_def] using hc)
      exact hcontP.mul hcontK
    have hcontP0 : Continuous (fun w : Phase => Pk u t z w * Kfun u w z') := by
      have hcontP : Continuous (fun w : Phase => Pk u t z w) := by
        have hmap : Set.MapsTo (fun w : Phase => (u, (z, w)))
            (Set.univ : Set Phase) (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
          fun w _ => ⟨huS, mem_univ _⟩
        have hc := (hPc_full t ht).comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn hmap
        exact continuousOn_univ.mp (by simpa [Function.comp_def] using hc)
      exact hcontP.mul hcontK
    have hint1 : Integrable (fun w : Phase => Pk u Tau z w * Kfun u w z') (vlasovMeasure f 0) := by
      refine Integrable.of_bound hcontP1.aestronglyMeasurable ((CP / d) * CK) ?_
      filter_upwards with w
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hPb_full Tau hTau u huS z w) (hKb_full u huS w z')
        (abs_nonneg _) hCPd0
    have hint0 : Integrable (fun w : Phase => Pk u t z w * Kfun u w z') (vlasovMeasure f 0) := by
      refine Integrable.of_bound hcontP0.aestronglyMeasurable ((CP / d) * CK) ?_
      filter_upwards with w
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hPb_full t ht u huS z w) (hKb_full u huS w z')
        (abs_nonneg _) hCPd0
    dsimp [C2T, C2t, C2Q, rightCompKernel]
    rw [← integral_sub hint1 hint0]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    dsimp [Pk]
    ring
  -- rewrite integrals over [s,Tau] via splits
  have hdecT := m6CanonP_volterra_decomp hb hΦ hN hs hTau (le_trans hst htTau) z z'
  have hdect := m6CanonP_volterra_decomp hb hΦ hN hs ht hst z z'
  -- interval integrals over [s,t] of C1T etc
  have hIB_st : IntervalIntegrable Bf volume s t :=
    hIBint.mono_set hsub1
  have hIC1T_st : IntervalIntegrable C1T volume s t :=
    hIC1Tint.mono_set hsub1
  have hIC2T_st : IntervalIntegrable C2T volume s t :=
    hIC2Tint.mono_set hsub1
  have hIC1t_st : IntervalIntegrable C1t volume s t :=
    hIC1tint.mono_set hsub1
  have hIC2t_st : IntervalIntegrable C2t volume s t :=
    hIC2tint.mono_set hsub1
  have hC1lin : ∫ u in s..t, C1Q u = (∫ u in s..t, C1T u) - (∫ u in s..t, C1t u) := by
    rw [← intervalIntegral.integral_sub hIC1T_st hIC1t_st]
    exact intervalIntegral.integral_congr (fun u hu => by
      have huIcc : u ∈ Set.Icc s t := by rwa [Set.uIcc_of_le hst] at hu
      exact (hlin1 u huIcc).symm)
  have hC2lin : ∫ u in s..t, C2Q u = (∫ u in s..t, C2T u) - (∫ u in s..t, C2t u) := by
    rw [← intervalIntegral.integral_sub hIC2T_st hIC2t_st]
    exact intervalIntegral.integral_congr (fun u hu => by
      have huIcc : u ∈ Set.Icc s t := by rwa [Set.uIcc_of_le hst] at hu
      exact (hlin2 u huIcc).symm)
  rw [hdecT, hdect]
  have hsplitB := hsplit Bf hIBint
  have hsplitC1 := hsplit C1T hIC1Tint
  have hsplitC2 := hsplit C2T hIC2Tint
  have eC1T : C1T = fun u => adjCompKernel (vlasovMeasure f 0)
      (canonK χ (softCutoffScale σ N) f Φ)
      (fun r z z' => m6CanonP hb hΦ N r Tau z z') u z z' := by
    funext u; rfl
  have eC2T : C2T = fun u => rightCompKernel (vlasovMeasure f 0)
      (canonK χ (softCutoffScale σ N) f Φ)
      (fun r z z' => m6CanonP hb hΦ N r Tau z z') u z z' := by
    funext u; rfl
  have eC1t : C1t = fun u => adjCompKernel (vlasovMeasure f 0)
      (canonK χ (softCutoffScale σ N) f Φ)
      (fun r z z' => m6CanonP hb hΦ N r t z z') u z z' := by
    funext u; rfl
  have eC2t : C2t = fun u => rightCompKernel (vlasovMeasure f 0)
      (canonK χ (softCutoffScale σ N) f Φ)
      (fun r z z' => m6CanonP hb hΦ N r t z z') u z z' := by
    funext u; rfl
  have eC1Q : C1Q = fun u => adjCompKernel (vlasovMeasure f 0)
      (canonK χ (softCutoffScale σ N) f Φ)
      (fun r z z' => m6CanonP hb hΦ N r Tau z z' -
        m6CanonP hb hΦ N r t z z') u z z' := by
    funext u; rfl
  have eC2Q : C2Q = fun u => rightCompKernel (vlasovMeasure f 0)
      (canonK χ (softCutoffScale σ N) f Φ)
      (fun r z z' => m6CanonP hb hΦ N r Tau z z' -
        m6CanonP hb hΦ N r t z z') u z z' := by
    funext u; rfl
  have eBf : Bf = fun u => bSourceKernel χ (softCutoffScale σ N) f Φ u z z' := by
    funext u; rfl
  simp only [eBf, eC1T, eC2T, eC1t, eC2t, eC1Q, eC2Q] at hsplitB hsplitC1 hsplitC2 hC1lin hC2lin ⊢
  rw [hsplitB, hsplitC1, hsplitC2, hC1lin, hC2lin]
  ring_nf

end RieszChaos.ProofsB.SoftGrad
