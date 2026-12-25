module

public import RieszChaos.ProofsB.E3.Defs
public import RieszChaos.ProofsB.E3.DiffRow
public import RieszChaos.ProofsB.E3.CanonFacts
public import RieszChaos.ProofsB.E3.RowAux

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

private lemma aemeasurable_fun_sub {μ : Measure Phase} {f g : Phase → ℝ}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    AEMeasurable (fun x => f x - g x) μ := by
  have h := hf.sub hg
  have heq : (f - g : Phase → ℝ) = fun x => f x - g x := by
    funext x; exact (Pi.sub_apply f g x).symm
  rwa [heq] at h

private lemma aemeasurable_fun_sub' {μ : Measure Phase} (f g : Phase → ℝ)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    AEMeasurable (fun x => f x - g x) μ := by
  have h := hf.sub hg
  have heq : (f - g : Phase → ℝ) = fun x => f x - g x := by
    funext x; exact (Pi.sub_apply f g x).symm
  rwa [heq] at h

set_option maxHeartbeats 790000 in
theorem eq_softgrad_row
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        rowSupL2 (vlasovMeasure f 0) (qKernel hb hΦ N s t t') ≤
          C * min (Real.sqrt ((t' - t) * (1 + Real.log (1 / softCutoffScale σ N))))
            ((t' - t) / Real.sqrt (softCutoffScale σ N)) := by
  classical
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hσ0 : 0 < σ := hb.hσ0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hΦfields : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  have hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  obtain ⟨CP, hCP0, hCPb⟩ := SoftGrad.canonP_uniform_bound hb hΦ
  obtain ⟨CR, hCR0, hCRrowcol⟩ := SoftGrad.K_rowcol_real_uniform hb hΦ
  obtain ⟨L, hL0, hTaylor⟩ := svb_trajectory_position_taylor hf hΦfields
  obtain ⟨Csrc, hCsrc0, hCsrc⟩ := SoftGrad.rowL2_bSource_min_le (T0 := T0) (f := f) (Φ := Φ)
    hf hΦfields hT0 hχ L hL0 hTaylor
  obtain ⟨Crow, hCrow0, hCrow⟩ := SoftGrad.m6CanonP_rowSup_single_le hb hΦ
  let Kfac : ℝ := 2 * CR
  have hKfac0 : 0 ≤ Kfac := by dsimp [Kfac]; positivity
  let Cfac : ℝ := 1 + Kfac * T0 * Real.exp (Kfac * T0)
  have hCfac0 : 0 ≤ Cfac := by dsimp [Cfac]; positivity
  refine ⟨(Csrc + 2 * CR * Crow * T0) * Cfac, ?_, ?_⟩
  · have h1 : 0 ≤ Csrc + 2 * CR * Crow * T0 := by
      have : 0 ≤ 2 * CR * Crow * T0 := by positivity
      linarith
    exact mul_nonneg h1 hCfac0
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN2
  intro s hs t ht Tau hTau
  have hN1 : 1 ≤ N := by omega
  have hNpos : 0 < N := by omega
  set d : ℝ := softCutoffScale σ N with hddef
  have hd0 : 0 < d := softCutoffScale_pos hNpos
  have hd1 : d < 1 := softCutoffScale_lt_one hσ0 (by omega)
  have hs0 : 0 ≤ s := hs.1
  have hst : s ≤ t := ht.1
  have htTau : t ≤ Tau := hTau.1
  have hTauT : Tau ≤ T := hTau.2
  have htT : t ≤ T := le_trans htTau hTauT
  have ht0 : 0 ≤ t := le_trans hs0 hst
  have hTau0 : 0 ≤ Tau := le_trans ht0 htTau
  have hTT0 : T ≤ T0 := hT
  have hsoft : softTimeInterval T0 = Set.Icc (0 : ℝ) T0 := rfl
  have hsS : s ∈ softTimeInterval T0 := ⟨hs0, le_trans (le_trans hst htT) hTT0⟩
  have htS : t ∈ softTimeInterval T0 := ⟨ht0, le_trans htT hTT0⟩
  have hTauS : Tau ∈ softTimeInterval T0 := ⟨hTau0, le_trans hTauT hTT0⟩
  have hCPd0 : 0 ≤ CP / d := div_nonneg hCP0 hd0.le
  obtain ⟨CK, hCK0, hCKb⟩ := SoftGrad.canonK_bound hb hΦ hN1
  let Kfun : ℝ → Phase → Phase → ℝ := SoftGrad.canonK χ d f Φ
  let Pk : ℝ → ℝ → Phase → Phase → ℝ := fun u u' z z' => m6CanonP hb hΦ N u u' z z'
  let Qk : ℝ → Phase → Phase → ℝ := fun u z z' => Pk u Tau z z' - Pk u t z z'
  let A0 : ℝ := min (Real.sqrt ((Tau - t) * (1 + Real.log (1 / d))))
    ((Tau - t) / Real.sqrt d)
  have hA00 : 0 ≤ A0 := by
    dsimp [A0]
    refine le_min (Real.sqrt_nonneg _) ?_
    have hts0 : 0 ≤ Tau - t := sub_nonneg.mpr htTau
    positivity
  have hlog1d : 0 ≤ 1 + Real.log (1 / d) := by
    have hlog0 : 0 ≤ Real.log (1 / d) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ hd0]
      linarith [hd1]
    linarith
  -- joint continuity of the regularised generator kernel
  have hKc_full : ContinuousOn (fun q : ℝ × (Phase × Phase) => Kfun q.1 q.2.1 q.2.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) := by
    simpa [Kfun, d, SoftGrad.canonK] using
      (regPulled_continuousOn_joint (T0 := T0) (f := f) (Φ := Φ) hf hΦfields hT0 hχ
        (R := softCutoffScale σ N) hd0)
  have hKb_full : ∀ u ∈ softTimeInterval T0, ∀ z z' : Phase, |Kfun u z z'| ≤ CK := by
    intro u hu z z'
    simpa [Kfun, d, SoftGrad.canonK] using hCKb u hu z z'
  have hKrowcol : ∀ u ∈ softTimeInterval T0,
      (∀ z : Phase, ∫ w : Phase, |Kfun u z w| ∂(vlasovMeasure f 0) ≤ CR) ∧
      (∀ z' : Phase, ∫ w : Phase, |Kfun u w z'| ∂(vlasovMeasure f 0) ≤ CR) := by
    intro u hu
    simpa [Kfun, d, SoftGrad.canonK] using hCRrowcol d hd0 u hu
  have hPcont_phase : ∀ u u' : ℝ,
      Continuous (fun p : Phase × Phase => Pk u u' p.1 p.2) := by
    intro u u'
    have h := (SoftGrad.m6CanonP_continuous_joint hb hΦ hN1).comp
      (f := fun p : Phase × Phase => (((u, u'), p) : (ℝ × ℝ) × (Phase × Phase)))
      (by fun_prop)
    simpa [Pk, Function.comp_def] using h
  have hPb_full : ∀ u ∈ softTimeInterval T0, ∀ u' ∈ softTimeInterval T0,
      ∀ z z' : Phase, |Pk u u' z z'| ≤ CP / d := by
    intro u hu u' hu' z z'
    exact hCPb N hN1 u hu u' hu' z z'
  -- continuity and bounds of Qk
  have hQcont_phase : ∀ u : ℝ,
      Continuous (fun p : Phase × Phase => Qk u p.1 p.2) := by
    intro u
    have h1 := hPcont_phase u Tau
    have h2 := hPcont_phase u t
    have : (fun p : Phase × Phase => Qk u p.1 p.2) =
        fun p : Phase × Phase => Pk u Tau p.1 p.2 - Pk u t p.1 p.2 := rfl
    rw [this]
    exact h1.sub h2
  have hQb : ∀ u ∈ softTimeInterval T0, ∀ z z' : Phase, |Qk u z z'| ≤ 2 * CP / d := by
    intro u hu z z'
    dsimp [Qk]
    refine le_trans (abs_sub _ _) ?_
    have h1 := hPb_full u hu Tau hTauS z z'
    have h2 := hPb_full u hu t htS z z'
    calc |Pk u Tau z z'| + |Pk u t z z'| ≤ CP / d + CP / d := add_le_add h1 h2
      _ = 2 * CP / d := by ring
  have hQcont_joint : ContinuousOn (fun q : ℝ × (Phase × Phase) => Qk q.1 q.2.1 q.2.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) := by
    have h1 : Continuous (fun q : ℝ × (Phase × Phase) =>
        m6CanonP hb hΦ N q.1 Tau q.2.1 q.2.2) := by
      have h := (SoftGrad.m6CanonP_continuous_joint hb hΦ hN1).comp
        (f := fun q : ℝ × (Phase × Phase) => ((q.1, Tau), q.2)) (by fun_prop)
      simpa [Function.comp_def] using h
    have h2 : Continuous (fun q : ℝ × (Phase × Phase) =>
        m6CanonP hb hΦ N q.1 t q.2.1 q.2.2) := by
      have h := (SoftGrad.m6CanonP_continuous_joint hb hΦ hN1).comp
        (f := fun q : ℝ × (Phase × Phase) => ((q.1, t), q.2)) (by fun_prop)
      simpa [Function.comp_def] using h
    have hcont : Continuous (fun q : ℝ × (Phase × Phase) => Qk q.1 q.2.1 q.2.2) := by
      have hsub := h1.sub h2
      have hEq : ((fun q : ℝ × (Phase × Phase) => m6CanonP hb hΦ N q.1 Tau q.2.1 q.2.2) -
          (fun q : ℝ × (Phase × Phase) => m6CanonP hb hΦ N q.1 t q.2.1 q.2.2)) =
          (fun q : ℝ × (Phase × Phase) => Qk q.1 q.2.1 q.2.2) := by
        funext q
        rfl
      rwa [hEq] at hsub
    exact hcont.continuousOn
  -- pointwise row bounds
  have hQrow_le : ∀ u ∈ softTimeInterval T0, ∀ z : Phase,
      SoftGrad.rowL2 (vlasovMeasure f 0) (Qk u) z ≤ 2 * CP / d := by
    intro u hu z
    have hPjoint := SoftGrad.m6CanonP_continuous_joint hb hΦ hN1
    have hrow_cont : ∀ u' : ℝ, Continuous (fun z' : Phase => Pk u u' z z') := by
      intro u'
      have h := hPjoint.comp
        (f := fun z' : Phase => (((u, u'), (z, z')) : (ℝ × ℝ) × (Phase × Phase)))
        (by fun_prop)
      simpa [Pk, Function.comp_def] using h
    have h1 : AEMeasurable (fun z' : Phase => Pk u Tau z z') (vlasovMeasure f 0) :=
      (hrow_cont Tau).aestronglyMeasurable.aemeasurable
    have h2 : AEMeasurable (fun z' : Phase => Pk u t z z') (vlasovMeasure f 0) :=
      (hrow_cont t).aestronglyMeasurable.aemeasurable
    have hsub := SoftGrad.rowL2_sub_le_of_bounded (μ := vlasovMeasure f 0) (z := z)
      hCPd0 hCPd0 h1 h2
      (fun z' => hPb_full u hu Tau hTauS z z')
      (fun z' => hPb_full u hu t htS z z')
    have hr1 := SoftGrad.rowL2_le_of_abs_bound (μ := vlasovMeasure f 0) hCPd0
      (hPcont_phase u Tau) (fun z z' => hPb_full u hu Tau hTauS z z') z
    have hr2 := SoftGrad.rowL2_le_of_abs_bound (μ := vlasovMeasure f 0) hCPd0
      (hPcont_phase u t) (fun z z' => hPb_full u hu t htS z z') z
    have hQeq : Qk u = fun z z' => Pk u Tau z z' - Pk u t z z' := rfl
    rw [hQeq]
    have hgoal : (2 : ℝ) * CP / d = 2 * (CP / d) := by ring
    rw [hgoal]
    linarith
  -- the supremum function G
  let G : ℝ → ℝ := fun u => SoftGrad.rowSupD (vlasovMeasure f 0) (Qk u)
  have hGmeas : Measurable G := by
    have h := Measurable.sSup (δ := ℝ) (mδ := borel ℝ) (s := Set.univ)
      (f := fun n : ℕ => fun u : ℝ =>
        SoftGrad.rowL2 (vlasovMeasure f 0) (Qk u) (TopologicalSpace.denseSeq Phase n))
      Set.countable_univ ?_
    · simpa [G, SoftGrad.rowSupD, Set.image_univ] using h
    · intro n _
      have hc := qKernel_rowL2_continuous_u hb hΦ hN1 t Tau
        (TopologicalSpace.denseSeq Phase n)
      simpa [Qk, Pk] using hc.measurable
  have hGbdd : ∀ u ∈ softTimeInterval T0, BddAbove (Set.range fun n : ℕ =>
      SoftGrad.rowL2 (vlasovMeasure f 0) (Qk u) (TopologicalSpace.denseSeq Phase n)) := by
    intro u hu
    exact ⟨2 * CP / d, by rintro _ ⟨n, rfl⟩; exact hQrow_le u hu _⟩
  have hG_nonneg : ∀ u ∈ softTimeInterval T0, 0 ≤ G u := by
    intro u hu
    exact SoftGrad.rowSupD_nonneg _ _ (hGbdd u hu)
  have hG_le : ∀ u ∈ softTimeInterval T0, G u ≤ 2 * CP / d := by
    intro u hu
    exact SoftGrad.rowSupD_le (fun z => hQrow_le u hu z)
  have hG_int : ∀ a b : ℝ, 0 ≤ a → b ≤ T0 → a ≤ b →
      IntervalIntegrable G volume a b := by
    intro a b ha hbT hab
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hvolfin : volume (Set.Ioc a b) ≠ ⊤ := by
      rw [Real.volume_Ioc]; simp
    haveI hfin : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
      isFiniteMeasure_restrict.2 hvolfin
    refine Integrable.of_bound
      (hGmeas.aestronglyMeasurable.mono_measure (Measure.restrict_le_self)) (2 * CP / d) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have huI : u ∈ Set.Icc a b := ⟨le_of_lt hu.1, hu.2⟩
    have huS : u ∈ softTimeInterval T0 := ⟨le_trans ha huI.1, le_trans huI.2 hbT⟩
    have hGu0 : 0 ≤ G u := hG_nonneg u huS
    rw [Real.norm_eq_abs, abs_of_nonneg hGu0]
    exact hG_le u huS
  have hQrow_le_sup : ∀ u ∈ softTimeInterval T0, ∀ z : Phase,
      SoftGrad.rowL2 (vlasovMeasure f 0) (Qk u) z ≤ G u := by
    intro u hu z
    refine SoftGrad.rowL2_le_rowSupD (hGbdd u hu) ?_ z
    exact SoftGrad.continuous_rowL2_of_continuous_bounded (μ := vlasovMeasure f 0)
      (hQcont_phase u) (fun z z' => hQb u hu z z')
  -- continuity in the time variable of the composition kernels, fixed z
  have hC1cont_z : ∀ z : Phase, ContinuousOn (fun q : ℝ × Phase =>
      SoftGrad.adjCompKernel (vlasovMeasure f 0) Kfun (fun r z z' => Qk r z z') q.1 z q.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) := by
    intro z
    have hbase := SoftGrad.adjCompKernel_continuousOn (μ := vlasovMeasure f 0)
      (S := softTimeInterval T0) hCK0 (by positivity : 0 ≤ 2 * CP / d)
      hKc_full hQcont_joint hKb_full
      (fun u hu z1 z2 => hQb u hu z1 z2)
    have hmap : Set.MapsTo (fun q : ℝ × Phase => (q.1, (z, q.2)))
        (softTimeInterval T0 ×ˢ (Set.univ : Set Phase))
        (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
      fun q hq => ⟨hq.1, mem_univ _⟩
    have hc := hbase.comp
      (continuous_fst.continuousOn.prodMk (continuous_const.prodMk continuous_snd).continuousOn) hmap
    simpa [Function.comp_def] using hc
  have hC2cont_z : ∀ z : Phase, ContinuousOn (fun q : ℝ × Phase =>
      SoftGrad.rightCompKernel (vlasovMeasure f 0) Kfun (fun r z z' => Qk r z z') q.1 z q.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) := by
    intro z
    have hbase := SoftGrad.rightCompKernel_continuousOn (μ := vlasovMeasure f 0)
      (S := softTimeInterval T0) hCK0 (by positivity : 0 ≤ 2 * CP / d)
      hKc_full hQcont_joint hKb_full
      (fun u hu z1 z2 => hQb u hu z1 z2)
    have hmap : Set.MapsTo (fun q : ℝ × Phase => (q.1, (z, q.2)))
        (softTimeInterval T0 ×ˢ (Set.univ : Set Phase))
        (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
      fun q hq => ⟨hq.1, mem_univ _⟩
    have hc := hbase.comp
      (continuous_fst.continuousOn.prodMk (continuous_const.prodMk continuous_snd).continuousOn) hmap
    simpa [Function.comp_def] using hc
  -- the P-family composition continuity, fixed z
  have hPfam_cont_joint : ContinuousOn (fun q : ℝ × (Phase × Phase) =>
      Pk q.1 Tau q.2.1 q.2.2) (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) := by
    have h1 : Continuous (fun q : ℝ × (Phase × Phase) =>
        m6CanonP hb hΦ N q.1 Tau q.2.1 q.2.2) := by
      have h := (SoftGrad.m6CanonP_continuous_joint hb hΦ hN1).comp
        (f := fun q : ℝ × (Phase × Phase) => ((q.1, Tau), q.2)) (by fun_prop)
      simpa [Function.comp_def] using h
    simpa [Pk] using h1.continuousOn
  have hD1cont_z : ∀ z : Phase, ContinuousOn (fun q : ℝ × Phase =>
      SoftGrad.adjCompKernel (vlasovMeasure f 0) Kfun (fun r z z' => Pk r Tau z z') q.1 z q.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) := by
    intro z
    have hbase := SoftGrad.adjCompKernel_continuousOn (μ := vlasovMeasure f 0)
      (S := softTimeInterval T0) hCK0 hCPd0
      hKc_full hPfam_cont_joint hKb_full
      (fun u hu z1 z2 => hPb_full u hu Tau hTauS z1 z2)
    have hmap : Set.MapsTo (fun q : ℝ × Phase => (q.1, (z, q.2)))
        (softTimeInterval T0 ×ˢ (Set.univ : Set Phase))
        (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
      fun q hq => ⟨hq.1, mem_univ _⟩
    have hc := hbase.comp
      (continuous_fst.continuousOn.prodMk (continuous_const.prodMk continuous_snd).continuousOn) hmap
    simpa [Function.comp_def] using hc
  have hD2cont_z : ∀ z : Phase, ContinuousOn (fun q : ℝ × Phase =>
      SoftGrad.rightCompKernel (vlasovMeasure f 0) Kfun (fun r z z' => Pk r Tau z z') q.1 z q.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) := by
    intro z
    have hbase := SoftGrad.rightCompKernel_continuousOn (μ := vlasovMeasure f 0)
      (S := softTimeInterval T0) hCK0 hCPd0
      hKc_full hPfam_cont_joint hKb_full
      (fun u hu z1 z2 => hPb_full u hu Tau hTauS z1 z2)
    have hmap : Set.MapsTo (fun q : ℝ × Phase => (q.1, (z, q.2)))
        (softTimeInterval T0 ×ˢ (Set.univ : Set Phase))
        (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
      fun q hq => ⟨hq.1, mem_univ _⟩
    have hc := hbase.comp
      (continuous_fst.continuousOn.prodMk (continuous_const.prodMk continuous_snd).continuousOn) hmap
    simpa [Function.comp_def] using hc
  -- B-source continuity at fixed z
  have hBcont_z : ∀ z : Phase, ContinuousOn (fun q : ℝ × Phase =>
      SoftGrad.bSourceKernel χ d f Φ q.1 z q.2) (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) := by
    intro z
    have h := SoftGrad.bSource_continuousOn_joint_fixed_z (T0 := T0) (f := f) (Φ := Φ)
      hf hΦfields hT0 hχ (d := d) hd0 z
    simpa [d] using h
  -- main pointwise inequality for u in [s,t]
  have hpoint_u : ∀ u ∈ Set.Icc s t, ∀ z : Phase,
      SoftGrad.rowL2 (vlasovMeasure f 0) (Qk u) z ≤
        (Csrc + 2 * CR * Crow * T0) * A0 + Kfac * ∫ v in u..t, G v := by
    intro u hu z
    have huS : u ∈ softTimeInterval T0 := ⟨le_trans hs0 hu.1, le_trans hu.2 htS.2⟩
    have hut : u ≤ t := hu.2
    let Bint : Phase → Phase → ℝ := fun z z' =>
      ∫ v in t..Tau, SoftGrad.bSourceKernel χ d f Φ v z z'
    let C1int : Phase → Phase → ℝ := fun z z' =>
      ∫ v in u..t, SoftGrad.adjCompKernel (vlasovMeasure f 0) Kfun
        (fun r z z' => Qk r z z') v z z'
    let C2int : Phase → Phase → ℝ := fun z z' =>
      ∫ v in u..t, SoftGrad.rightCompKernel (vlasovMeasure f 0) Kfun
        (fun r z z' => Qk r z z') v z z'
    let D1int : Phase → Phase → ℝ := fun z z' =>
      ∫ v in t..Tau, SoftGrad.adjCompKernel (vlasovMeasure f 0) Kfun
        (fun r z z' => Pk r Tau z z') v z z'
    let D2int : Phase → Phase → ℝ := fun z z' =>
      ∫ v in t..Tau, SoftGrad.rightCompKernel (vlasovMeasure f 0) Kfun
        (fun r z z' => Pk r Tau z z') v z z'
    have hPeq : Qk u = fun z z' => Bint z z' - C1int z z' - C2int z z' - D1int z z' - D2int z z' := by
      funext z0 z0'
      exact SoftGrad.m6CanonP_diff_decomp hb hΦ hN1 huS htS hTauS hut htTau z0 z0'
    -- integrability / measurability of the sections
    have hBsec := SoftGrad.timeIntegral_kernel_measurable_integrable (μ := vlasovMeasure f 0)
      (K := fun v z z' => SoftGrad.bSourceKernel χ d f Φ v z z')
      (a := t) (b := Tau) z (T0 := T0) (hBcont_z z) ht0 hTauS.2 htTau
      (M := 2 * CK) (by positivity)
      (fun v hv z' => by
        have hvS : v ∈ softTimeInterval T0 := ⟨le_trans ht0 hv.1, le_trans hv.2 hTauS.2⟩
        dsimp [SoftGrad.bSourceKernel]
        calc |_| ≤ |regularisedPulledBackKernel 2 χ d f Φ v z z'| +
              |regularisedPulledBackKernel 2 χ d f Φ v z' z| := abs_add_le _ _
          _ ≤ CK + CK := add_le_add (hKb_full v hvS z z') (hKb_full v hvS z' z)
          _ = 2 * CK := by ring)
    have hC1sec := SoftGrad.timeIntegral_kernel_measurable_integrable (μ := vlasovMeasure f 0)
      (K := fun v z z' => SoftGrad.adjCompKernel (vlasovMeasure f 0) Kfun
        (fun r z z' => Qk r z z') v z z')
      (a := u) (b := t) z (T0 := T0) (hC1cont_z z) (le_trans hs0 hu.1) htS.2 hut
      (M := CK * (2 * CP / d)) (by positivity)
      (fun v hv z' => by
        have hvS : v ∈ softTimeInterval T0 := ⟨le_trans (le_trans hs0 hu.1) hv.1, le_trans hv.2 htS.2⟩
        exact SoftGrad.adjCompKernel_bound (μ := vlasovMeasure f 0) hCK0
          (by positivity : 0 ≤ 2 * CP / d) hKc_full hQcont_joint hKb_full
          (fun r hr z1 z2 => hQb r hr z1 z2) hvS z z')
    have hC2sec := SoftGrad.timeIntegral_kernel_measurable_integrable (μ := vlasovMeasure f 0)
      (K := fun v z z' => SoftGrad.rightCompKernel (vlasovMeasure f 0) Kfun
        (fun r z z' => Qk r z z') v z z')
      (a := u) (b := t) z (T0 := T0) (hC2cont_z z) (le_trans hs0 hu.1) htS.2 hut
      (M := (2 * CP / d) * CK) (by positivity)
      (fun v hv z' => by
        have hvS : v ∈ softTimeInterval T0 := ⟨le_trans (le_trans hs0 hu.1) hv.1, le_trans hv.2 htS.2⟩
        exact SoftGrad.rightCompKernel_bound (μ := vlasovMeasure f 0) hCK0
          (by positivity : 0 ≤ 2 * CP / d) hKc_full hQcont_joint hKb_full
          (fun r hr z1 z2 => hQb r hr z1 z2) hvS z z')
    have hD1sec := SoftGrad.timeIntegral_kernel_measurable_integrable (μ := vlasovMeasure f 0)
      (K := fun v z z' => SoftGrad.adjCompKernel (vlasovMeasure f 0) Kfun
        (fun r z z' => Pk r Tau z z') v z z')
      (a := t) (b := Tau) z (T0 := T0) (hD1cont_z z) ht0 hTauS.2 htTau
      (M := CK * (CP / d)) (by positivity)
      (fun v hv z' => by
        have hvS : v ∈ softTimeInterval T0 := ⟨le_trans ht0 hv.1, le_trans hv.2 hTauS.2⟩
        exact SoftGrad.adjCompKernel_bound (μ := vlasovMeasure f 0) hCK0 hCPd0
          hKc_full hPfam_cont_joint hKb_full
          (fun r hr z1 z2 => hPb_full r hr Tau hTauS z1 z2) hvS z z')
    have hD2sec := SoftGrad.timeIntegral_kernel_measurable_integrable (μ := vlasovMeasure f 0)
      (K := fun v z z' => SoftGrad.rightCompKernel (vlasovMeasure f 0) Kfun
        (fun r z z' => Pk r Tau z z') v z z')
      (a := t) (b := Tau) z (T0 := T0) (hD2cont_z z) ht0 hTauS.2 htTau
      (M := (CP / d) * CK) (by positivity)
      (fun v hv z' => by
        have hvS : v ∈ softTimeInterval T0 := ⟨le_trans ht0 hv.1, le_trans hv.2 hTauS.2⟩
        exact SoftGrad.rightCompKernel_bound (μ := vlasovMeasure f 0) hCK0 hCPd0
          hKc_full hPfam_cont_joint hKb_full
          (fun r hr z1 z2 => hPb_full r hr Tau hTauS z1 z2) hvS z z')
    have hBA : AEMeasurable (fun z' : Phase => Bint z z') (vlasovMeasure f 0) := by
      simpa [Bint] using hBsec.1
    have hBI : Integrable (fun z' : Phase => (Bint z z') ^ 2) (vlasovMeasure f 0) := by
      simpa [Bint] using hBsec.2
    have hC1A : AEMeasurable (fun z' : Phase => C1int z z') (vlasovMeasure f 0) := by
      simpa [C1int] using hC1sec.1
    have hC1I : Integrable (fun z' : Phase => (C1int z z') ^ 2) (vlasovMeasure f 0) := by
      simpa [C1int] using hC1sec.2
    have hC2A : AEMeasurable (fun z' : Phase => C2int z z') (vlasovMeasure f 0) := by
      simpa [C2int] using hC2sec.1
    have hC2I : Integrable (fun z' : Phase => (C2int z z') ^ 2) (vlasovMeasure f 0) := by
      simpa [C2int] using hC2sec.2
    have hD1A : AEMeasurable (fun z' : Phase => D1int z z') (vlasovMeasure f 0) := by
      simpa [D1int] using hD1sec.1
    have hD1I : Integrable (fun z' : Phase => (D1int z z') ^ 2) (vlasovMeasure f 0) := by
      simpa [D1int] using hD1sec.2
    have hD2A : AEMeasurable (fun z' : Phase => D2int z z') (vlasovMeasure f 0) := by
      simpa [D2int] using hD2sec.1
    have hD2I : Integrable (fun z' : Phase => (D2int z z') ^ 2) (vlasovMeasure f 0) := by
      simpa [D2int] using hD2sec.2
    -- bounds on the five terms
    have hBM : ∀ z' : Phase, |Bint z z'| ≤ 2 * CK * (Tau - t) := by
      intro z'
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := t) (b := Tau) (C := 2 * CK)
        (f := fun v => SoftGrad.bSourceKernel χ d f Φ v z z')
        (fun v hv => by
          rw [Set.uIoc_of_le htTau] at hv
          have hvS : v ∈ softTimeInterval T0 :=
            ⟨le_trans ht0 (le_of_lt hv.1), le_trans hv.2 hTauS.2⟩
          rw [Real.norm_eq_abs]
          dsimp [SoftGrad.bSourceKernel]
          calc |_| ≤ |regularisedPulledBackKernel 2 χ d f Φ v z z'| +
                |regularisedPulledBackKernel 2 χ d f Φ v z' z| := abs_add_le _ _
            _ ≤ CK + CK := add_le_add (hKb_full v hvS z z') (hKb_full v hvS z' z)
            _ = 2 * CK := by ring)
      rw [Real.norm_eq_abs] at hb
      have hbma : |Tau - t| = Tau - t := abs_of_nonneg (sub_nonneg.mpr htTau)
      rw [hbma] at hb
      exact hb
    have hC1M : ∀ z' : Phase, |C1int z z'| ≤ CK * (2 * CP / d) * (t - u) := by
      intro z'
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := u) (b := t) (C := CK * (2 * CP / d))
        (f := fun v => SoftGrad.adjCompKernel (vlasovMeasure f 0) Kfun
          (fun r z z' => Qk r z z') v z z')
        (fun v hv => by
          rw [Set.uIoc_of_le hut] at hv
          have hvS : v ∈ softTimeInterval T0 :=
            ⟨le_trans (le_trans hs0 hu.1) (le_of_lt hv.1), le_trans hv.2 htS.2⟩
          rw [Real.norm_eq_abs]
          exact SoftGrad.adjCompKernel_bound (μ := vlasovMeasure f 0) hCK0
            (by positivity : 0 ≤ 2 * CP / d) hKc_full hQcont_joint hKb_full
            (fun r hr z1 z2 => hQb r hr z1 z2) hvS z z')
      rw [Real.norm_eq_abs] at hb
      have hbma : |t - u| = t - u := abs_of_nonneg (sub_nonneg.mpr hut)
      rw [hbma] at hb
      exact hb
    have hC2M : ∀ z' : Phase, |C2int z z'| ≤ (2 * CP / d) * CK * (t - u) := by
      intro z'
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := u) (b := t) (C := (2 * CP / d) * CK)
        (f := fun v => SoftGrad.rightCompKernel (vlasovMeasure f 0) Kfun
          (fun r z z' => Qk r z z') v z z')
        (fun v hv => by
          rw [Set.uIoc_of_le hut] at hv
          have hvS : v ∈ softTimeInterval T0 :=
            ⟨le_trans (le_trans hs0 hu.1) (le_of_lt hv.1), le_trans hv.2 htS.2⟩
          rw [Real.norm_eq_abs]
          exact SoftGrad.rightCompKernel_bound (μ := vlasovMeasure f 0) hCK0
            (by positivity : 0 ≤ 2 * CP / d) hKc_full hQcont_joint hKb_full
            (fun r hr z1 z2 => hQb r hr z1 z2) hvS z z')
      rw [Real.norm_eq_abs] at hb
      have hbma : |t - u| = t - u := abs_of_nonneg (sub_nonneg.mpr hut)
      rw [hbma] at hb
      exact hb
    have hD1M : ∀ z' : Phase, |D1int z z'| ≤ CK * (CP / d) * (Tau - t) := by
      intro z'
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := t) (b := Tau) (C := CK * (CP / d))
        (f := fun v => SoftGrad.adjCompKernel (vlasovMeasure f 0) Kfun
          (fun r z z' => Pk r Tau z z') v z z')
        (fun v hv => by
          rw [Set.uIoc_of_le htTau] at hv
          have hvS : v ∈ softTimeInterval T0 :=
            ⟨le_trans ht0 (le_of_lt hv.1), le_trans hv.2 hTauS.2⟩
          rw [Real.norm_eq_abs]
          exact SoftGrad.adjCompKernel_bound (μ := vlasovMeasure f 0) hCK0 hCPd0
            hKc_full hPfam_cont_joint hKb_full
            (fun r hr z1 z2 => hPb_full r hr Tau hTauS z1 z2) hvS z z')
      rw [Real.norm_eq_abs] at hb
      have hbma : |Tau - t| = Tau - t := abs_of_nonneg (sub_nonneg.mpr htTau)
      rw [hbma] at hb
      exact hb
    have hD2M : ∀ z' : Phase, |D2int z z'| ≤ (CP / d) * CK * (Tau - t) := by
      intro z'
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := t) (b := Tau) (C := (CP / d) * CK)
        (f := fun v => SoftGrad.rightCompKernel (vlasovMeasure f 0) Kfun
          (fun r z z' => Pk r Tau z z') v z z')
        (fun v hv => by
          rw [Set.uIoc_of_le htTau] at hv
          have hvS : v ∈ softTimeInterval T0 :=
            ⟨le_trans ht0 (le_of_lt hv.1), le_trans hv.2 hTauS.2⟩
          rw [Real.norm_eq_abs]
          exact SoftGrad.rightCompKernel_bound (μ := vlasovMeasure f 0) hCK0 hCPd0
            hKc_full hPfam_cont_joint hKb_full
            (fun r hr z1 z2 => hPb_full r hr Tau hTauS z1 z2) hvS z z')
      rw [Real.norm_eq_abs] at hb
      have hbma : |Tau - t| = Tau - t := abs_of_nonneg (sub_nonneg.mpr htTau)
      rw [hbma] at hb
      exact hb
    have hBA1 : AEMeasurable (fun z' : Phase => Bint z z' - C1int z z') (vlasovMeasure f 0) :=
      aemeasurable_fun_sub' _ _ hBA hC1A
    have hBA2 : AEMeasurable (fun z' : Phase => Bint z z' - C1int z z' - C2int z z')
        (vlasovMeasure f 0) :=
      aemeasurable_fun_sub' (fun z' => Bint z z' - C1int z z') (fun z' => C2int z z') hBA1 hC2A
    have hBA3 : AEMeasurable (fun z' : Phase => Bint z z' - C1int z z' - C2int z z' - D1int z z')
        (vlasovMeasure f 0) :=
      aemeasurable_fun_sub' (fun z' => Bint z z' - C1int z z' - C2int z z')
        (fun z' => D1int z z') hBA2 hD1A
    have hBA4 : AEMeasurable (fun z' : Phase =>
        Bint z z' - C1int z z' - C2int z z' - D1int z z' - D2int z z')
        (vlasovMeasure f 0) :=
      aemeasurable_fun_sub' (fun z' => Bint z z' - C1int z z' - C2int z z' - D1int z z')
        (fun z' => D2int z z') hBA3 hD2A
    -- the chain of triangle inequalities
    have hsum1 : SoftGrad.rowL2 (vlasovMeasure f 0)
          (fun z z' => Bint z z' - C1int z z') z ≤
        SoftGrad.rowL2 (vlasovMeasure f 0) Bint z + SoftGrad.rowL2 (vlasovMeasure f 0) C1int z := by
      refine SoftGrad.rowL2_sub_le_of_bounded (μ := vlasovMeasure f 0) (z := z)
        (by positivity : 0 ≤ 2 * CK * (Tau - t))
        (by positivity : 0 ≤ CK * (2 * CP / d) * (t - u))
        hBA hC1A hBM hC1M
    have hbdc1 : ∀ z' : Phase, |Bint z z' - C1int z z'| ≤
        2 * CK * (Tau - t) + CK * (2 * CP / d) * (t - u) := by
      intro z'
      refine le_trans (abs_sub _ _) ?_
      exact add_le_add (hBM z') (hC1M z')
    have hsum2 : SoftGrad.rowL2 (vlasovMeasure f 0)
          (fun z z' => Bint z z' - C1int z z' - C2int z z') z ≤
        SoftGrad.rowL2 (vlasovMeasure f 0) (fun z z' => Bint z z' - C1int z z') z +
          SoftGrad.rowL2 (vlasovMeasure f 0) C2int z := by
      refine SoftGrad.rowL2_sub_le_of_bounded (μ := vlasovMeasure f 0) (z := z)
        (by positivity : 0 ≤ 2 * CK * (Tau - t) + CK * (2 * CP / d) * (t - u))
        (by positivity : 0 ≤ (2 * CP / d) * CK * (t - u))
        hBA1 hC2A hbdc1 hC2M
    have hbdc2 : ∀ z' : Phase, |Bint z z' - C1int z z' - C2int z z'| ≤
        2 * CK * (Tau - t) + CK * (2 * CP / d) * (t - u) + (2 * CP / d) * CK * (t - u) := by
      intro z'
      refine le_trans (abs_sub _ _) ?_
      exact add_le_add (hbdc1 z') (hC2M z')
    have hsum3 : SoftGrad.rowL2 (vlasovMeasure f 0)
          (fun z z' => Bint z z' - C1int z z' - C2int z z' - D1int z z') z ≤
        SoftGrad.rowL2 (vlasovMeasure f 0)
            (fun z z' => Bint z z' - C1int z z' - C2int z z') z +
          SoftGrad.rowL2 (vlasovMeasure f 0) D1int z := by
      refine SoftGrad.rowL2_sub_le_of_bounded (μ := vlasovMeasure f 0) (z := z)
        (by positivity : 0 ≤ 2 * CK * (Tau - t) + CK * (2 * CP / d) * (t - u) +
          (2 * CP / d) * CK * (t - u))
        (by positivity : 0 ≤ CK * (CP / d) * (Tau - t))
        hBA2 hD1A hbdc2 hD1M
    have hbdc3 : ∀ z' : Phase, |Bint z z' - C1int z z' - C2int z z' - D1int z z'| ≤
        2 * CK * (Tau - t) + CK * (2 * CP / d) * (t - u) +
          (2 * CP / d) * CK * (t - u) + CK * (CP / d) * (Tau - t) := by
      intro z'
      refine le_trans (abs_sub _ _) ?_
      exact add_le_add (hbdc2 z') (hD1M z')
    have hsum4 : SoftGrad.rowL2 (vlasovMeasure f 0)
          (fun z z' => Bint z z' - C1int z z' - C2int z z' - D1int z z' - D2int z z') z ≤
        SoftGrad.rowL2 (vlasovMeasure f 0)
            (fun z z' => Bint z z' - C1int z z' - C2int z z' - D1int z z') z +
          SoftGrad.rowL2 (vlasovMeasure f 0) D2int z := by
      refine SoftGrad.rowL2_sub_le_of_bounded (μ := vlasovMeasure f 0) (z := z)
        (by positivity : 0 ≤ 2 * CK * (Tau - t) + CK * (2 * CP / d) * (t - u) +
          (2 * CP / d) * CK * (t - u) + CK * (CP / d) * (Tau - t))
        (by positivity : 0 ≤ (CP / d) * CK * (Tau - t))
        hBA3 hD2A
        hbdc3 hD2M
    -- individual term estimates
    have hBrow : SoftGrad.rowL2 (vlasovMeasure f 0) Bint z ≤ Csrc * A0 := by
      have h := hCsrc d hd0 hd1 t Tau ht0 htTau hTauS.2 z
      have hA0eq : min (Real.sqrt ((Tau - t) * (1 + Real.log (1 / d)))) ((Tau - t) / Real.sqrt d)
          = A0 := rfl
      rw [← hA0eq]
      exact h
    have hC1row : SoftGrad.rowL2 (vlasovMeasure f 0) C1int z ≤ CR * ∫ v in u..t, G v := by
      have hsub : Set.Icc u t ⊆ softTimeInterval T0 := fun v hv =>
        ⟨le_trans (le_trans hs0 hu.1) hv.1, le_trans hv.2 htS.2⟩
      have hjoint : ContinuousOn (fun q : ℝ × Phase =>
          SoftGrad.adjCompKernel (vlasovMeasure f 0) Kfun (fun r z z' => Qk r z z') q.1 z q.2)
          (Set.Icc u t ×ˢ (Set.univ : Set Phase)) :=
        (hC1cont_z z).mono (Set.prod_mono hsub (subset_univ _))
      have hmeas_int : AEStronglyMeasurable (fun q : ℝ × Phase =>
          SoftGrad.adjCompKernel (vlasovMeasure f 0) Kfun (fun r z z' => Qk r z z') q.1 z q.2)
          ((volume.restrict (Set.uIoc u t)).prod (vlasovMeasure f 0)) :=
        SoftGrad.aeStronglyMeasurable_interval_prod_gen (T0 := T0) (ν := vlasovMeasure f 0)
          (hC1cont_z z) (le_trans hs0 hu.1) htS.2 hut
      have hbound_int : ∃ M : ℝ, ∀ v ∈ Set.Icc u t, ∀ z1 z2 : Phase,
          |SoftGrad.adjCompKernel (vlasovMeasure f 0) Kfun (fun r z z' => Qk r z z') v z1 z2| ≤ M :=
        ⟨CK * (2 * CP / d), fun v hv z1 z2 => by
          have hvS : v ∈ softTimeInterval T0 := hsub hv
          exact SoftGrad.adjCompKernel_bound (μ := vlasovMeasure f 0) hCK0
            (by positivity : 0 ≤ 2 * CP / d) hKc_full hQcont_joint hKb_full
            (fun r hr z1 z2 => hQb r hr z1 z2) hvS z1 z2⟩
      have hti := SoftGrad.rowL2_timeIntegral_le_integral (μ := vlasovMeasure f 0)
        (K := fun v z z' => SoftGrad.adjCompKernel (vlasovMeasure f 0) Kfun
          (fun r z z' => Qk r z z') v z z') hut z hjoint hmeas_int hbound_int
      refine hti.trans ?_
      have hboundv : ∀ v ∈ Set.Icc u t,
          SoftGrad.rowL2 (vlasovMeasure f 0) (fun z z' =>
            SoftGrad.adjCompKernel (vlasovMeasure f 0) Kfun (fun r z z' => Qk r z z') v z z') z ≤
            CR * G v := by
        intro v hv
        have hvS : v ∈ softTimeInterval T0 := hsub hv
        have hKc_v : Continuous (fun p : Phase × Phase => Kfun v p.1 p.2) := by
          have hmap : Set.MapsTo (fun p : Phase × Phase => ((v, p) : ℝ × (Phase × Phase)))
              (Set.univ : Set (Phase × Phase))
              (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
            fun p _ => ⟨hvS, mem_univ _⟩
          have hmapfn : Continuous (fun p : Phase × Phase => ((v, p) : ℝ × (Phase × Phase))) :=
            continuous_const.prodMk continuous_id
          have hc := hKc_full.comp hmapfn.continuousOn hmap
          exact continuousOn_univ.mp (by simpa [Function.comp_def] using hc)
        have h := SoftGrad.rowL2_adj_comp_le (μ := vlasovMeasure f 0)
          (K := fun w z' => Kfun v w z') (Q := fun w z' => Qk v w z')
          (CR := CR) (M := G v)
          hCR0 (hG_nonneg v hvS) hKc_v ⟨CK, hKb_full v hvS⟩ (hQcont_phase v)
          ⟨2 * CP / d, hQb v hvS⟩ (fun z1 => (hKrowcol v hvS).2 z1)
          (fun w => hQrow_le_sup v hvS w) z
        simpa [SoftGrad.adjCompKernel] using h
      have hcont_row : ContinuousOn (fun v => SoftGrad.rowL2 (vlasovMeasure f 0)
          (fun z z' => SoftGrad.adjCompKernel (vlasovMeasure f 0) Kfun
            (fun r z z' => Qk r z z') v z z') z) (Set.Icc u t) :=
        SoftGrad.rowL2_continuousOn_of_joint (μ := vlasovMeasure f 0) z hjoint hbound_int
      have hint1 : IntervalIntegrable (fun v => SoftGrad.rowL2 (vlasovMeasure f 0)
          (fun z z' => SoftGrad.adjCompKernel (vlasovMeasure f 0) Kfun
            (fun r z z' => Qk r z z') v z z') z) volume u t := by
        have hcont_u : ContinuousOn (fun v => SoftGrad.rowL2 (vlasovMeasure f 0)
            (fun z z' => SoftGrad.adjCompKernel (vlasovMeasure f 0) Kfun
              (fun r z z' => Qk r z z') v z z') z) (Set.uIcc u t) := by
          rwa [Set.uIcc_of_le hut]
        exact hcont_u.intervalIntegrable
      have hint2 : IntervalIntegrable (fun v => CR * G v) volume u t :=
        (hG_int u t (le_trans hs0 hu.1) htS.2 hut).const_mul CR
      calc ∫ v in u..t, SoftGrad.rowL2 (vlasovMeasure f 0)
            (fun z z' => SoftGrad.adjCompKernel (vlasovMeasure f 0) Kfun
              (fun r z z' => Qk r z z') v z z') z
          ≤ ∫ v in u..t, CR * G v :=
            intervalIntegral.integral_mono_on hut hint1 hint2 hboundv
        _ = CR * ∫ v in u..t, G v := intervalIntegral.integral_const_mul _ _
    have hC2row : SoftGrad.rowL2 (vlasovMeasure f 0) C2int z ≤ CR * ∫ v in u..t, G v := by
      have hsub : Set.Icc u t ⊆ softTimeInterval T0 := fun v hv =>
        ⟨le_trans (le_trans hs0 hu.1) hv.1, le_trans hv.2 htS.2⟩
      have hjoint : ContinuousOn (fun q : ℝ × Phase =>
          SoftGrad.rightCompKernel (vlasovMeasure f 0) Kfun (fun r z z' => Qk r z z') q.1 z q.2)
          (Set.Icc u t ×ˢ (Set.univ : Set Phase)) :=
        (hC2cont_z z).mono (Set.prod_mono hsub (subset_univ _))
      have hmeas_int : AEStronglyMeasurable (fun q : ℝ × Phase =>
          SoftGrad.rightCompKernel (vlasovMeasure f 0) Kfun (fun r z z' => Qk r z z') q.1 z q.2)
          ((volume.restrict (Set.uIoc u t)).prod (vlasovMeasure f 0)) :=
        SoftGrad.aeStronglyMeasurable_interval_prod_gen (T0 := T0) (ν := vlasovMeasure f 0)
          (hC2cont_z z) (le_trans hs0 hu.1) htS.2 hut
      have hbound_int : ∃ M : ℝ, ∀ v ∈ Set.Icc u t, ∀ z1 z2 : Phase,
          |SoftGrad.rightCompKernel (vlasovMeasure f 0) Kfun (fun r z z' => Qk r z z') v z1 z2| ≤ M :=
        ⟨(2 * CP / d) * CK, fun v hv z1 z2 => by
          have hvS : v ∈ softTimeInterval T0 := hsub hv
          exact SoftGrad.rightCompKernel_bound (μ := vlasovMeasure f 0) hCK0
            (by positivity : 0 ≤ 2 * CP / d) hKc_full hQcont_joint hKb_full
            (fun r hr z1 z2 => hQb r hr z1 z2) hvS z1 z2⟩
      have hti := SoftGrad.rowL2_timeIntegral_le_integral (μ := vlasovMeasure f 0)
        (K := fun v z z' => SoftGrad.rightCompKernel (vlasovMeasure f 0) Kfun
          (fun r z z' => Qk r z z') v z z') hut z hjoint hmeas_int hbound_int
      refine hti.trans ?_
      have hboundv : ∀ v ∈ Set.Icc u t,
          SoftGrad.rowL2 (vlasovMeasure f 0) (fun z z' =>
            SoftGrad.rightCompKernel (vlasovMeasure f 0) Kfun (fun r z z' => Qk r z z') v z z') z ≤
            CR * G v := by
        intro v hv
        have hvS : v ∈ softTimeInterval T0 := hsub hv
        have hKc_v : Continuous (fun p : Phase × Phase => Kfun v p.1 p.2) := by
          have hmap : Set.MapsTo (fun p : Phase × Phase => ((v, p) : ℝ × (Phase × Phase)))
              (Set.univ : Set (Phase × Phase))
              (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
            fun p _ => ⟨hvS, mem_univ _⟩
          have hmapfn : Continuous (fun p : Phase × Phase => ((v, p) : ℝ × (Phase × Phase))) :=
            continuous_const.prodMk continuous_id
          have hc := hKc_full.comp hmapfn.continuousOn hmap
          exact continuousOn_univ.mp (by simpa [Function.comp_def] using hc)
        have h := SoftGrad.rowL2_comp_right_le (μ := vlasovMeasure f 0)
          (K := fun w z' => Kfun v w z') (Q := fun w z' => Qk v w z')
          (CR := CR) (M := G v)
          hCR0 (hG_nonneg v hvS) hKc_v ⟨CK, hKb_full v hvS⟩ (hQcont_phase v)
          ⟨2 * CP / d, hQb v hvS⟩
          (fun z1 => (hKrowcol v hvS).1 z1) (fun z1 => (hKrowcol v hvS).2 z1)
          (fun w => hQrow_le_sup v hvS w) z
        simpa [SoftGrad.rightCompKernel] using h
      have hcont_row : ContinuousOn (fun v => SoftGrad.rowL2 (vlasovMeasure f 0)
          (fun z z' => SoftGrad.rightCompKernel (vlasovMeasure f 0) Kfun
            (fun r z z' => Qk r z z') v z z') z) (Set.Icc u t) :=
        SoftGrad.rowL2_continuousOn_of_joint (μ := vlasovMeasure f 0) z hjoint hbound_int
      have hint1 : IntervalIntegrable (fun v => SoftGrad.rowL2 (vlasovMeasure f 0)
          (fun z z' => SoftGrad.rightCompKernel (vlasovMeasure f 0) Kfun
            (fun r z z' => Qk r z z') v z z') z) volume u t := by
        have hcont_u : ContinuousOn (fun v => SoftGrad.rowL2 (vlasovMeasure f 0)
            (fun z z' => SoftGrad.rightCompKernel (vlasovMeasure f 0) Kfun
              (fun r z z' => Qk r z z') v z z') z) (Set.uIcc u t) := by
          rwa [Set.uIcc_of_le hut]
        exact hcont_u.intervalIntegrable
      have hint2 : IntervalIntegrable (fun v => CR * G v) volume u t :=
        (hG_int u t (le_trans hs0 hu.1) htS.2 hut).const_mul CR
      calc ∫ v in u..t, SoftGrad.rowL2 (vlasovMeasure f 0)
            (fun z z' => SoftGrad.rightCompKernel (vlasovMeasure f 0) Kfun
              (fun r z z' => Qk r z z') v z z') z
          ≤ ∫ v in u..t, CR * G v :=
            intervalIntegral.integral_mono_on hut hint1 hint2 hboundv
        _ = CR * ∫ v in u..t, G v := intervalIntegral.integral_const_mul _ _
    have hD1row : SoftGrad.rowL2 (vlasovMeasure f 0) D1int z ≤
        CR * Crow * A0 * (Tau - t) := by
      have hsub : Set.Icc t Tau ⊆ softTimeInterval T0 := fun v hv =>
        ⟨le_trans ht0 hv.1, le_trans hv.2 hTauS.2⟩
      have hjoint : ContinuousOn (fun q : ℝ × Phase =>
          SoftGrad.adjCompKernel (vlasovMeasure f 0) Kfun (fun r z z' => Pk r Tau z z') q.1 z q.2)
          (Set.Icc t Tau ×ˢ (Set.univ : Set Phase)) :=
        (hD1cont_z z).mono (Set.prod_mono hsub (subset_univ _))
      have hmeas_int : AEStronglyMeasurable (fun q : ℝ × Phase =>
          SoftGrad.adjCompKernel (vlasovMeasure f 0) Kfun (fun r z z' => Pk r Tau z z') q.1 z q.2)
          ((volume.restrict (Set.uIoc t Tau)).prod (vlasovMeasure f 0)) :=
        SoftGrad.aeStronglyMeasurable_interval_prod_gen (T0 := T0) (ν := vlasovMeasure f 0)
          (hD1cont_z z) ht0 hTauS.2 htTau
      have hbound_int : ∃ M : ℝ, ∀ v ∈ Set.Icc t Tau, ∀ z1 z2 : Phase,
          |SoftGrad.adjCompKernel (vlasovMeasure f 0) Kfun (fun r z z' => Pk r Tau z z') v z1 z2| ≤ M :=
        ⟨CK * (CP / d), fun v hv z1 z2 => by
          have hvS : v ∈ softTimeInterval T0 := hsub hv
          exact SoftGrad.adjCompKernel_bound (μ := vlasovMeasure f 0) hCK0 hCPd0
            hKc_full hPfam_cont_joint hKb_full
            (fun r hr z1 z2 => hPb_full r hr Tau hTauS z1 z2) hvS z1 z2⟩
      have hti := SoftGrad.rowL2_timeIntegral_le_integral (μ := vlasovMeasure f 0)
        (K := fun v z z' => SoftGrad.adjCompKernel (vlasovMeasure f 0) Kfun
          (fun r z z' => Pk r Tau z z') v z z') htTau z hjoint hmeas_int hbound_int
      refine hti.trans ?_
      have hboundv : ∀ v ∈ Set.Icc t Tau,
          SoftGrad.rowL2 (vlasovMeasure f 0) (fun z z' =>
            SoftGrad.adjCompKernel (vlasovMeasure f 0) Kfun (fun r z z' => Pk r Tau z z') v z z') z ≤
            CR * (Crow * A0) := by
        intro v hv
        have hvS : v ∈ softTimeInterval T0 := hsub hv
        have hKc_v : Continuous (fun p : Phase × Phase => Kfun v p.1 p.2) := by
          have hmap : Set.MapsTo (fun p : Phase × Phase => ((v, p) : ℝ × (Phase × Phase)))
              (Set.univ : Set (Phase × Phase))
              (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
            fun p _ => ⟨hvS, mem_univ _⟩
          have hmapfn : Continuous (fun p : Phase × Phase => ((v, p) : ℝ × (Phase × Phase))) :=
            continuous_const.prodMk continuous_id
          have hc := hKc_full.comp hmapfn.continuousOn hmap
          exact continuousOn_univ.mp (by simpa [Function.comp_def] using hc)
        have hrow_sup : SoftGrad.rowSupD (vlasovMeasure f 0)
            (fun z z' => Pk v Tau z z') ≤ Crow * A0 := by
          have hsingle := hCrow hN2 Tau hTauS v (le_trans ht0 hv.1) hv.2
          have hv0 : 0 ≤ Tau - v := sub_nonneg.mpr hv.2
          have hle : Tau - v ≤ Tau - t := by linarith [hv.1]
          have hmono := SoftGrad.sourceMin_mono (c := 1 + Real.log (1 / d)) (d := d)
            hlog1d hd0 hv0 hle
          have h1 : Crow * min (Real.sqrt ((Tau - v) * (1 + Real.log (1 / d))))
              ((Tau - v) / Real.sqrt d) ≤ Crow * A0 :=
            mul_le_mul_of_nonneg_left hmono hCrow0
          exact hsingle.trans h1
        have hQrow_sup : ∀ w, SoftGrad.rowL2 (vlasovMeasure f 0)
            (fun z z' => Pk v Tau z z') w ≤ Crow * A0 := by
          intro w
          have hbdd : BddAbove (Set.range fun n : ℕ => SoftGrad.rowL2 (vlasovMeasure f 0)
              (fun z z' => Pk v Tau z z') (TopologicalSpace.denseSeq Phase n)) := by
            refine ⟨CP / d, ?_⟩
            rintro _ ⟨n, rfl⟩
            exact SoftGrad.rowL2_le_of_abs_bound (μ := vlasovMeasure f 0) hCPd0
              (hPcont_phase v Tau) (fun z z' => hPb_full v hvS Tau hTauS z z') _
          have hcontz : Continuous (fun w : Phase => SoftGrad.rowL2 (vlasovMeasure f 0)
              (fun z z' => Pk v Tau z z') w) :=
            SoftGrad.continuous_rowL2_of_continuous_bounded (μ := vlasovMeasure f 0)
              (hPcont_phase v Tau) (fun z z' => hPb_full v hvS Tau hTauS z z')
          exact SoftGrad.rowL2_le_rowSupD hbdd hcontz w |>.trans hrow_sup
        have h := SoftGrad.rowL2_adj_comp_le (μ := vlasovMeasure f 0)
          (K := fun w z' => Kfun v w z') (Q := fun w z' => Pk v Tau w z')
          (CR := CR) (M := Crow * A0)
          hCR0 (by positivity) hKc_v ⟨CK, hKb_full v hvS⟩ (hPcont_phase v Tau)
          ⟨CP / d, fun z z' => hPb_full v hvS Tau hTauS z z'⟩
          (fun z1 => (hKrowcol v hvS).2 z1) hQrow_sup z
        simpa [SoftGrad.adjCompKernel] using h
      have hcont_row : ContinuousOn (fun v => SoftGrad.rowL2 (vlasovMeasure f 0)
          (fun z z' => SoftGrad.adjCompKernel (vlasovMeasure f 0) Kfun
            (fun r z z' => Pk r Tau z z') v z z') z) (Set.Icc t Tau) :=
        SoftGrad.rowL2_continuousOn_of_joint (μ := vlasovMeasure f 0) z hjoint hbound_int
      have hint1 : IntervalIntegrable (fun v => SoftGrad.rowL2 (vlasovMeasure f 0)
          (fun z z' => SoftGrad.adjCompKernel (vlasovMeasure f 0) Kfun
            (fun r z z' => Pk r Tau z z') v z z') z) volume t Tau := by
        have hcont_u : ContinuousOn (fun v => SoftGrad.rowL2 (vlasovMeasure f 0)
            (fun z z' => SoftGrad.adjCompKernel (vlasovMeasure f 0) Kfun
              (fun r z z' => Pk r Tau z z') v z z') z) (Set.uIcc t Tau) := by
          rwa [Set.uIcc_of_le htTau]
        exact hcont_u.intervalIntegrable
      have hint2 : IntervalIntegrable (fun v => CR * (Crow * A0)) volume t Tau :=
        intervalIntegrable_const
      calc ∫ v in t..Tau, SoftGrad.rowL2 (vlasovMeasure f 0)
            (fun z z' => SoftGrad.adjCompKernel (vlasovMeasure f 0) Kfun
              (fun r z z' => Pk r Tau z z') v z z') z
          ≤ ∫ v in t..Tau, CR * (Crow * A0) :=
            intervalIntegral.integral_mono_on htTau hint1 hint2 hboundv
        _ = CR * Crow * A0 * (Tau - t) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hD2row : SoftGrad.rowL2 (vlasovMeasure f 0) D2int z ≤
        CR * Crow * A0 * (Tau - t) := by
      have hsub : Set.Icc t Tau ⊆ softTimeInterval T0 := fun v hv =>
        ⟨le_trans ht0 hv.1, le_trans hv.2 hTauS.2⟩
      have hjoint : ContinuousOn (fun q : ℝ × Phase =>
          SoftGrad.rightCompKernel (vlasovMeasure f 0) Kfun (fun r z z' => Pk r Tau z z') q.1 z q.2)
          (Set.Icc t Tau ×ˢ (Set.univ : Set Phase)) :=
        (hD2cont_z z).mono (Set.prod_mono hsub (subset_univ _))
      have hmeas_int : AEStronglyMeasurable (fun q : ℝ × Phase =>
          SoftGrad.rightCompKernel (vlasovMeasure f 0) Kfun (fun r z z' => Pk r Tau z z') q.1 z q.2)
          ((volume.restrict (Set.uIoc t Tau)).prod (vlasovMeasure f 0)) :=
        SoftGrad.aeStronglyMeasurable_interval_prod_gen (T0 := T0) (ν := vlasovMeasure f 0)
          (hD2cont_z z) ht0 hTauS.2 htTau
      have hbound_int : ∃ M : ℝ, ∀ v ∈ Set.Icc t Tau, ∀ z1 z2 : Phase,
          |SoftGrad.rightCompKernel (vlasovMeasure f 0) Kfun (fun r z z' => Pk r Tau z z') v z1 z2| ≤ M :=
        ⟨(CP / d) * CK, fun v hv z1 z2 => by
          have hvS : v ∈ softTimeInterval T0 := hsub hv
          exact SoftGrad.rightCompKernel_bound (μ := vlasovMeasure f 0) hCK0 hCPd0
            hKc_full hPfam_cont_joint hKb_full
            (fun r hr z1 z2 => hPb_full r hr Tau hTauS z1 z2) hvS z1 z2⟩
      have hti := SoftGrad.rowL2_timeIntegral_le_integral (μ := vlasovMeasure f 0)
        (K := fun v z z' => SoftGrad.rightCompKernel (vlasovMeasure f 0) Kfun
          (fun r z z' => Pk r Tau z z') v z z') htTau z hjoint hmeas_int hbound_int
      refine hti.trans ?_
      have hboundv : ∀ v ∈ Set.Icc t Tau,
          SoftGrad.rowL2 (vlasovMeasure f 0) (fun z z' =>
            SoftGrad.rightCompKernel (vlasovMeasure f 0) Kfun (fun r z z' => Pk r Tau z z') v z z') z ≤
            CR * (Crow * A0) := by
        intro v hv
        have hvS : v ∈ softTimeInterval T0 := hsub hv
        have hKc_v : Continuous (fun p : Phase × Phase => Kfun v p.1 p.2) := by
          have hmap : Set.MapsTo (fun p : Phase × Phase => ((v, p) : ℝ × (Phase × Phase)))
              (Set.univ : Set (Phase × Phase))
              (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
            fun p _ => ⟨hvS, mem_univ _⟩
          have hmapfn : Continuous (fun p : Phase × Phase => ((v, p) : ℝ × (Phase × Phase))) :=
            continuous_const.prodMk continuous_id
          have hc := hKc_full.comp hmapfn.continuousOn hmap
          exact continuousOn_univ.mp (by simpa [Function.comp_def] using hc)
        have hrow_sup : SoftGrad.rowSupD (vlasovMeasure f 0)
            (fun z z' => Pk v Tau z z') ≤ Crow * A0 := by
          have hsingle := hCrow hN2 Tau hTauS v (le_trans ht0 hv.1) hv.2
          have hv0 : 0 ≤ Tau - v := sub_nonneg.mpr hv.2
          have hle : Tau - v ≤ Tau - t := by linarith [hv.1]
          have hmono := SoftGrad.sourceMin_mono (c := 1 + Real.log (1 / d)) (d := d)
            hlog1d hd0 hv0 hle
          have h1 : Crow * min (Real.sqrt ((Tau - v) * (1 + Real.log (1 / d))))
              ((Tau - v) / Real.sqrt d) ≤ Crow * A0 :=
            mul_le_mul_of_nonneg_left hmono hCrow0
          exact hsingle.trans h1
        have hQrow_sup : ∀ w, SoftGrad.rowL2 (vlasovMeasure f 0)
            (fun z z' => Pk v Tau z z') w ≤ Crow * A0 := by
          intro w
          have hbdd : BddAbove (Set.range fun n : ℕ => SoftGrad.rowL2 (vlasovMeasure f 0)
              (fun z z' => Pk v Tau z z') (TopologicalSpace.denseSeq Phase n)) := by
            refine ⟨CP / d, ?_⟩
            rintro _ ⟨n, rfl⟩
            exact SoftGrad.rowL2_le_of_abs_bound (μ := vlasovMeasure f 0) hCPd0
              (hPcont_phase v Tau) (fun z z' => hPb_full v hvS Tau hTauS z z') _
          have hcontz : Continuous (fun w : Phase => SoftGrad.rowL2 (vlasovMeasure f 0)
              (fun z z' => Pk v Tau z z') w) :=
            SoftGrad.continuous_rowL2_of_continuous_bounded (μ := vlasovMeasure f 0)
              (hPcont_phase v Tau) (fun z z' => hPb_full v hvS Tau hTauS z z')
          exact SoftGrad.rowL2_le_rowSupD hbdd hcontz w |>.trans hrow_sup
        have h := SoftGrad.rowL2_comp_right_le (μ := vlasovMeasure f 0)
          (K := fun w z' => Kfun v w z') (Q := fun w z' => Pk v Tau w z')
          (CR := CR) (M := Crow * A0)
          hCR0 (by positivity) hKc_v ⟨CK, hKb_full v hvS⟩ (hPcont_phase v Tau)
          ⟨CP / d, fun z z' => hPb_full v hvS Tau hTauS z z'⟩
          (fun z1 => (hKrowcol v hvS).1 z1) (fun z1 => (hKrowcol v hvS).2 z1)
          hQrow_sup z
        simpa [SoftGrad.rightCompKernel] using h
      have hcont_row : ContinuousOn (fun v => SoftGrad.rowL2 (vlasovMeasure f 0)
          (fun z z' => SoftGrad.rightCompKernel (vlasovMeasure f 0) Kfun
            (fun r z z' => Pk r Tau z z') v z z') z) (Set.Icc t Tau) :=
        SoftGrad.rowL2_continuousOn_of_joint (μ := vlasovMeasure f 0) z hjoint hbound_int
      have hint1 : IntervalIntegrable (fun v => SoftGrad.rowL2 (vlasovMeasure f 0)
          (fun z z' => SoftGrad.rightCompKernel (vlasovMeasure f 0) Kfun
            (fun r z z' => Pk r Tau z z') v z z') z) volume t Tau := by
        have hcont_u : ContinuousOn (fun v => SoftGrad.rowL2 (vlasovMeasure f 0)
            (fun z z' => SoftGrad.rightCompKernel (vlasovMeasure f 0) Kfun
              (fun r z z' => Pk r Tau z z') v z z') z) (Set.uIcc t Tau) := by
          rwa [Set.uIcc_of_le htTau]
        exact hcont_u.intervalIntegrable
      have hint2 : IntervalIntegrable (fun v => CR * (Crow * A0)) volume t Tau :=
        intervalIntegrable_const
      calc ∫ v in t..Tau, SoftGrad.rowL2 (vlasovMeasure f 0)
            (fun z z' => SoftGrad.rightCompKernel (vlasovMeasure f 0) Kfun
              (fun r z z' => Pk r Tau z z') v z z') z
          ≤ ∫ v in t..Tau, CR * (Crow * A0) :=
            intervalIntegral.integral_mono_on htTau hint1 hint2 hboundv
        _ = CR * Crow * A0 * (Tau - t) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    -- combine
    have hcomb := hsum4.trans (add_le_add hsum3 (le_refl _))
    refine le_trans ?_ (le_refl _)
    rw [hPeq]
    calc SoftGrad.rowL2 (vlasovMeasure f 0)
          (fun z z' => Bint z z' - C1int z z' - C2int z z' - D1int z z' - D2int z z') z
        ≤ SoftGrad.rowL2 (vlasovMeasure f 0)
              (fun z z' => Bint z z' - C1int z z' - C2int z z' - D1int z z') z +
            SoftGrad.rowL2 (vlasovMeasure f 0) D2int z := hsum4
      _ ≤ (SoftGrad.rowL2 (vlasovMeasure f 0)
              (fun z z' => Bint z z' - C1int z z' - C2int z z') z +
            SoftGrad.rowL2 (vlasovMeasure f 0) D1int z) +
            SoftGrad.rowL2 (vlasovMeasure f 0) D2int z :=
          add_le_add hsum3 (le_refl _)
      _ ≤ ((SoftGrad.rowL2 (vlasovMeasure f 0)
              (fun z z' => Bint z z' - C1int z z') z +
            SoftGrad.rowL2 (vlasovMeasure f 0) C2int z) +
            SoftGrad.rowL2 (vlasovMeasure f 0) D1int z) +
            SoftGrad.rowL2 (vlasovMeasure f 0) D2int z :=
          add_le_add (add_le_add hsum2 (le_refl _)) (le_refl _)
      _ ≤ (((SoftGrad.rowL2 (vlasovMeasure f 0) Bint z +
              SoftGrad.rowL2 (vlasovMeasure f 0) C1int z) +
            SoftGrad.rowL2 (vlasovMeasure f 0) C2int z) +
            SoftGrad.rowL2 (vlasovMeasure f 0) D1int z) +
            SoftGrad.rowL2 (vlasovMeasure f 0) D2int z :=
          add_le_add (add_le_add (add_le_add hsum1 (le_refl _)) (le_refl _)) (le_refl _)
      _ ≤ (((Csrc * A0 + CR * ∫ v in u..t, G v) + CR * ∫ v in u..t, G v) +
            CR * Crow * A0 * (Tau - t)) + CR * Crow * A0 * (Tau - t) := by
          linarith [hBrow, hC1row, hC2row, hD1row, hD2row]
      _ ≤ (Csrc + 2 * CR * Crow * T0) * A0 + Kfac * ∫ v in u..t, G v := by
          have hdt : Tau - t ≤ T0 := by linarith [hTauS.2, ht0]
          have hA0nn : 0 ≤ A0 := hA00
          have h1 : CR * Crow * A0 * (Tau - t) ≤ CR * Crow * A0 * T0 := by
            apply mul_le_mul_of_nonneg_left hdt
            positivity
          have h2 : CR * Crow * A0 * (Tau - t) ≤ CR * Crow * A0 * T0 := h1
          have hKdef : Kfac = 2 * CR := rfl
          linarith [h1, h2, hA0nn, hKdef, hCsrc0, hCR0, hCrow0]
  -- Grönwall
  have hgr_bound : ∀ u ∈ Set.Icc s t, G u ≤
      (Csrc + 2 * CR * Crow * T0) * A0 + Kfac * ∫ v in u..t, G v := by
    intro u hu
    exact SoftGrad.rowSupD_le (fun z => hpoint_u u hu z)
  have hGnonneg_s : ∀ u ∈ Set.Icc s t, 0 ≤ G u := fun u hu =>
    hG_nonneg u ⟨le_trans hs0 hu.1, le_trans hu.2 htS.2⟩
  have hGint_s : IntervalIntegrable G volume s t := hG_int s t hs0 htS.2 hst
  have hAcoef0 : 0 ≤ (Csrc + 2 * CR * Crow * T0) * A0 := by
    have : 0 ≤ Csrc + 2 * CR * Crow * T0 := by
      have : 0 ≤ 2 * CR * Crow * T0 := by positivity
      linarith
    exact mul_nonneg this hA00
  have hgr := SoftGrad.volterra_gronwall_integrable (G := G)
    (A := (Csrc + 2 * CR * Crow * T0) * A0) (K := Kfac)
    hst hAcoef0 hKfac0 hGnonneg_s hGint_s hgr_bound (s := s) ⟨le_rfl, hst⟩
  have hfactor : 1 + Kfac * (t - s) * Real.exp (Kfac * (t - s)) ≤ Cfac := by
    have hdts0 : 0 ≤ t - s := sub_nonneg.mpr hst
    have hdtsT : t - s ≤ T0 := by linarith [htS.2, hs0]
    have hexp_le : Real.exp (Kfac * (t - s)) ≤ Real.exp (Kfac * T0) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdtsT hKfac0)
    have hmul : (t - s) * Real.exp (Kfac * (t - s)) ≤
        T0 * Real.exp (Kfac * T0) :=
      mul_le_mul hdtsT hexp_le (Real.exp_pos _).le hT0.le
    have hmul2 := mul_le_mul_of_nonneg_left hmul hKfac0
    dsimp [Cfac]
    linarith
  have hfin := hgr.trans (mul_le_mul_of_nonneg_left hfactor hAcoef0)
  have hdef : rowSupL2 (vlasovMeasure f 0) (qKernel hb hΦ N s t Tau) = G s := rfl
  rw [hdef]
  have heqC : (Csrc + 2 * CR * Crow * T0) * A0 * Cfac =
      (Csrc + 2 * CR * Crow * T0) * Cfac *
        min (Real.sqrt ((Tau - t) * (1 + Real.log (1 / d))))
          ((Tau - t) / Real.sqrt d) := by
    dsimp [A0]; ring
  rw [← heqC]
  exact hfin

end RieszChaos.ProofsB.E3
