module

public import RieszChaos.ProofsB.E3.RowMain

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

lemma m6CanonP_rowSup_single_le
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 2 ≤ N → ∀ (Tau : ℝ) (hTau : Tau ∈ softTimeInterval T0)
      (s : ℝ) (hs0 : 0 ≤ s) (hsTau : s ≤ Tau),
        rowSupD (vlasovMeasure f 0)
          (fun z z' => m6CanonP hb hΦ N s Tau z z') ≤
          C * min (Real.sqrt ((Tau - s) * (1 + Real.log (1 / softCutoffScale σ N))))
            ((Tau - s) / Real.sqrt (softCutoffScale σ N)) := by
  classical
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hσ0 : 0 < σ := hb.hσ0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hΦfields : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  obtain ⟨CP, hCP0, hCPb⟩ := canonP_uniform_bound hb hΦ
  obtain ⟨CR, hCR0, hCRrowcol⟩ := K_rowcol_real_uniform hb hΦ
  obtain ⟨L, hL0, hTaylor⟩ := svb_trajectory_position_taylor hf hΦfields
  obtain ⟨Csrc, hCsrc0, hCsrc⟩ := rowL2_bSource_min_le (T0 := T0) (f := f) (Φ := Φ)
    hf hΦfields hT0 hχ L hL0 hTaylor
  let Kfac : ℝ := 2 * CR
  have hKfac0 : 0 ≤ Kfac := by dsimp [Kfac]; positivity
  let Cfac : ℝ := 1 + Kfac * T0 * Real.exp (Kfac * T0)
  have hCfac0 : 0 ≤ Cfac := by
    dsimp [Cfac]
    have : 0 ≤ Kfac * T0 * Real.exp (Kfac * T0) := by positivity
    linarith
  refine ⟨Csrc * Cfac, mul_nonneg hCsrc0 hCfac0, ?_⟩
  intro N hN Tau hTau s hs0 hsTau
  have hN1 : 1 ≤ N := le_trans (by norm_num) hN
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega)
  have hd1 : softCutoffScale σ N < 1 := softCutoffScale_lt_one hσ0 (by omega)
  have hCPd0 : 0 ≤ CP / softCutoffScale σ N := div_nonneg hCP0 hd0.le
  obtain ⟨CK, hCK0, hCKb⟩ := canonK_bound hb hΦ hN1
  let d : ℝ := softCutoffScale σ N
  let Kfun : ℝ → Phase → Phase → ℝ := fun r z z' =>
    regularisedPulledBackKernel 2 χ d f Φ r z z'
  let Pk : ℝ → ℝ → Phase → Phase → ℝ := fun u u' z z' => m6CanonP hb hΦ N u u' z z'
  let Pfam : ℝ → Phase → Phase → ℝ := fun r z z' => Pk r Tau z z'
  have hKc_full : ContinuousOn (fun q : ℝ × (Phase × Phase) => Kfun q.1 q.2.1 q.2.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) := by
    simpa [Kfun, d] using
      (regPulled_continuousOn_joint (T0 := T0) (f := f) (Φ := Φ) hf hΦfields hT0 hχ
        (R := softCutoffScale σ N) hd0)
  have hPc_full : ContinuousOn (fun q : ℝ × (Phase × Phase) => Pfam q.1 q.2.1 q.2.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
    (m6CanonP_continuous_fixed_t hb hΦ hN1 Tau).continuousOn
  have hKb_full : ∀ u ∈ softTimeInterval T0, ∀ z z' : Phase, |Kfun u z z'| ≤ CK := by
    intro u hu z z'
    simpa [Kfun, d, canonK] using hCKb u hu z z'
  have hPb_full : ∀ u ∈ softTimeInterval T0, ∀ z z' : Phase, |Pfam u z z'| ≤ CP / d := by
    intro u hu z z'
    exact hCPb N hN1 u hu Tau hTau z z'
  have hC1_full : ContinuousOn (fun q : ℝ × (Phase × Phase) =>
      adjCompKernel (vlasovMeasure f 0) Kfun Pfam q.1 q.2.1 q.2.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
    adjCompKernel_continuousOn (μ := vlasovMeasure f 0) hCK0 hCPd0 hKc_full hPc_full
      hKb_full hPb_full
  have hC2_full : ContinuousOn (fun q : ℝ × (Phase × Phase) =>
      rightCompKernel (vlasovMeasure f 0) Kfun Pfam q.1 q.2.1 q.2.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
    rightCompKernel_continuousOn (μ := vlasovMeasure f 0) hCK0 hCPd0 hKc_full hPc_full
      hKb_full hPb_full
  -- phase continuity and row bounds for P
  have hPcont_phase : ∀ u u' : ℝ,
      Continuous (fun p : Phase × Phase => Pk u u' p.1 p.2) := by
    intro u u'
    have h := (m6CanonP_continuous_joint hb hΦ hN1).comp
      (f := fun p : Phase × Phase => (((u, u'), p) : (ℝ × ℝ) × (Phase × Phase)))
      (by fun_prop)
    simpa [Pk, Function.comp_def] using h
  have hProw_le : ∀ u ∈ softTimeInterval T0, ∀ z : Phase,
      rowL2 (vlasovMeasure f 0) (Pk u Tau) z ≤ CP / d := by
    intro u hu z
    exact rowL2_le_of_abs_bound (μ := vlasovMeasure f 0) hCPd0 (hPcont_phase u Tau)
      (fun z z' => hPb_full u hu z z') z
  have hProw_sup_le : ∀ u ∈ softTimeInterval T0,
      rowSupD (vlasovMeasure f 0) (Pk u Tau) ≤ CP / d := by
    intro u hu
    exact rowSupD_le (fun z => hProw_le u hu z)
  have hPbdd : ∀ u ∈ softTimeInterval T0,
      BddAbove (Set.range fun n : ℕ =>
        rowL2 (vlasovMeasure f 0) (Pk u Tau) (TopologicalSpace.denseSeq Phase n)) := by
    intro u hu
    exact ⟨CP / d, by rintro _ ⟨n, rfl⟩; exact hProw_le u hu _⟩
  have hProw_le_sup : ∀ u ∈ softTimeInterval T0, ∀ z : Phase,
      rowL2 (vlasovMeasure f 0) (Pk u Tau) z ≤ rowSupD (vlasovMeasure f 0) (Pk u Tau) := by
    intro u hu z
    refine rowL2_le_rowSupD (hPbdd u hu) ?_ z
    exact continuous_rowL2_of_continuous_bounded (μ := vlasovMeasure f 0)
      (hPcont_phase u Tau) (fun z z' => hPb_full u hu z z')
  -- row L^2 composition bounds for C1 and C2 at each time
  have hKrowcol_u : ∀ u ∈ softTimeInterval T0,
      (∀ z : Phase, ∫ w : Phase, |Kfun u z w| ∂(vlasovMeasure f 0) ≤ CR) ∧
      (∀ z' : Phase, ∫ w : Phase, |Kfun u w z'| ∂(vlasovMeasure f 0) ≤ CR) := by
    intro u hu
    simpa [Kfun, d] using hCRrowcol (softCutoffScale σ N) hd0 u hu
  have hC1_row : ∀ u ∈ softTimeInterval T0, ∀ z : Phase,
      rowL2 (vlasovMeasure f 0)
        (adjCompKernel (vlasovMeasure f 0) Kfun Pfam u) z ≤
        CR * rowSupD (vlasovMeasure f 0) (Pk u Tau) := by
    intro u hu z
    have hKc_u : Continuous fun p : Phase × Phase => Kfun u p.1 p.2 := by
      have hmap : Set.MapsTo (fun p : Phase × Phase => (u, p)) (Set.univ : Set (Phase × Phase))
          (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
        fun p _ => ⟨hu, mem_univ _⟩
      have hc := hKc_full.comp (continuous_const.prodMk continuous_id).continuousOn hmap
      exact continuousOn_univ.mp (by simpa [Function.comp_def] using hc)
    have h := rowL2_adj_comp_le (μ := vlasovMeasure f 0)
      (K := Kfun u) (Q := Pfam u) (CR := CR)
      (M := rowSupD (vlasovMeasure f 0) (Pk u Tau))
      hCR0 (rowSupD_nonneg _ _ (hPbdd u hu)) hKc_u ⟨CK, hKb_full u hu⟩
      (hPcont_phase u Tau) ⟨CP / d, hPb_full u hu⟩ (hKrowcol_u u hu).2
      (hProw_le_sup u hu) z
    exact h
  have hC2_row : ∀ u ∈ softTimeInterval T0, ∀ z : Phase,
      rowL2 (vlasovMeasure f 0)
        (rightCompKernel (vlasovMeasure f 0) Kfun Pfam u) z ≤
        CR * rowSupD (vlasovMeasure f 0) (Pk u Tau) := by
    intro u hu z
    have hKc_u : Continuous fun p : Phase × Phase => Kfun u p.1 p.2 := by
      have hmap : Set.MapsTo (fun p : Phase × Phase => (u, p)) (Set.univ : Set (Phase × Phase))
          (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
        fun p _ => ⟨hu, mem_univ _⟩
      have hc := hKc_full.comp (continuous_const.prodMk continuous_id).continuousOn hmap
      exact continuousOn_univ.mp (by simpa [Function.comp_def] using hc)
    have h := rowL2_comp_right_le (μ := vlasovMeasure f 0)
      (K := Kfun u) (Q := Pfam u) (CR := CR)
      (M := rowSupD (vlasovMeasure f 0) (Pk u Tau))
      hCR0 (rowSupD_nonneg _ _ (hPbdd u hu)) hKc_u ⟨CK, hKb_full u hu⟩
      (hPcont_phase u Tau) ⟨CP / d, hPb_full u hu⟩
      (hKrowcol_u u hu).1 (hKrowcol_u u hu).2 (hProw_le_sup u hu) z
    exact h
  -- the function G and its integrability
  let G : ℝ → ℝ := fun u => rowSupD (vlasovMeasure f 0) (Pk u Tau)
  have hGmeas : Measurable G := by
    have h := Measurable.sSup (δ := ℝ) (mδ := borel ℝ) (s := Set.univ)
      (f := fun n : ℕ => fun u : ℝ =>
        rowL2 (vlasovMeasure f 0) (Pk u Tau) (TopologicalSpace.denseSeq Phase n))
      Set.countable_univ ?_
    · simpa [G, rowSupD, Set.image_univ] using h
    · intro n _
      have hcont := m6CanonP_rowL2_continuous_s hb hΦ hN1 Tau
        (TopologicalSpace.denseSeq Phase n)
      simpa [Pk] using hcont.measurable
  have hG_le : ∀ u ∈ softTimeInterval T0, G u ≤ CP / d := by
    intro u hu
    exact hProw_sup_le u hu
  have hG_nonneg : ∀ u ∈ softTimeInterval T0, 0 ≤ G u := by
    intro u hu
    exact rowSupD_nonneg _ _ (hPbdd u hu)
  have hG_int : ∀ a b : ℝ, 0 ≤ a → b ≤ T0 → a ≤ b →
      IntervalIntegrable G volume a b := by
    intro a b ha hbT hab
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hvolfin : volume (Set.Ioc a b) ≠ ⊤ := by
      rw [Real.volume_Ioc]; simp
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
      isFiniteMeasure_restrict.2 hvolfin
    haveI := hfin
    refine Integrable.of_bound
      (hGmeas.aestronglyMeasurable.mono_measure (Measure.restrict_le_self)) (CP / d) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have huI : u ∈ Set.Icc a b := ⟨le_of_lt hu.1, hu.2⟩
    have huS : u ∈ softTimeInterval T0 := ⟨le_trans ha huI.1, le_trans huI.2 hbT⟩
    have hGu0 : 0 ≤ G u := hG_nonneg u huS
    rw [Real.norm_eq_abs, abs_of_nonneg hGu0]
    exact hG_le u huS
  -- main inequality for every terminal start time
  have hineq : ∀ u ∈ Set.Icc (0 : ℝ) Tau,
      G u ≤ Csrc * min (Real.sqrt ((Tau - u) * (1 + Real.log (1 / d))))
          ((Tau - u) / Real.sqrt d) + Kfac * ∫ v in u..Tau, G v := by
    intro u huI
    have huS : u ∈ softTimeInterval T0 := ⟨huI.1, le_trans huI.2 hTau.2⟩
    have hub : u ≤ Tau := huI.2
    let Bint : Phase → Phase → ℝ := fun z z' =>
      ∫ v in u..Tau, bSourceKernel χ d f Φ v z z'
    let C1int : Phase → Phase → ℝ := fun z z' =>
      ∫ v in u..Tau, adjCompKernel (vlasovMeasure f 0) Kfun Pfam v z z'
    let C2int : Phase → Phase → ℝ := fun z z' =>
      ∫ v in u..Tau, rightCompKernel (vlasovMeasure f 0) Kfun Pfam v z z'
    -- global continuity in (time, z') at fixed z for integrands
    have hBcont_z : ∀ z : Phase, ContinuousOn (fun q : ℝ × Phase =>
        bSourceKernel χ d f Φ q.1 z q.2) (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) := by
      intro z
      have h := bSource_continuousOn_joint_fixed_z (T0 := T0) (f := f) (Φ := Φ)
        hf hΦfields hT0 hχ (d := softCutoffScale σ N) hd0 z
      simpa [d] using h
    have hC1cont_z : ∀ z : Phase, ContinuousOn (fun q : ℝ × Phase =>
        adjCompKernel (vlasovMeasure f 0) Kfun Pfam q.1 z q.2)
        (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) := by
      intro z
      have hmap : Set.MapsTo (fun q : ℝ × Phase => (q.1, (z, q.2)))
          (softTimeInterval T0 ×ˢ (Set.univ : Set Phase))
          (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
        fun q hq => ⟨hq.1, mem_univ _⟩
      have hc := hC1_full.comp
        (continuous_fst.continuousOn.prodMk (continuous_const.prodMk continuous_snd).continuousOn) hmap
      simpa [Function.comp_def] using hc
    have hC2cont_z : ∀ z : Phase, ContinuousOn (fun q : ℝ × Phase =>
        rightCompKernel (vlasovMeasure f 0) Kfun Pfam q.1 z q.2)
        (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) := by
      intro z
      have hmap : Set.MapsTo (fun q : ℝ × Phase => (q.1, (z, q.2)))
          (softTimeInterval T0 ×ˢ (Set.univ : Set Phase))
          (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
        fun q hq => ⟨hq.1, mem_univ _⟩
      have hc := hC2_full.comp
        (continuous_fst.continuousOn.prodMk (continuous_const.prodMk continuous_snd).continuousOn) hmap
      simpa [Function.comp_def] using hc
    have hC1b : ∀ v ∈ softTimeInterval T0, ∀ z z' : Phase,
        |adjCompKernel (vlasovMeasure f 0) Kfun Pfam v z z'| ≤ CK * (CP / d) := by
      intro v hv z z'
      exact adjCompKernel_bound (μ := vlasovMeasure f 0) hCK0 hCPd0
        hKc_full hPc_full hKb_full hPb_full hv z z'
    have hC2b : ∀ v ∈ softTimeInterval T0, ∀ z z' : Phase,
        |rightCompKernel (vlasovMeasure f 0) Kfun Pfam v z z'| ≤ (CP / d) * CK := by
      intro v hv z z'
      exact rightCompKernel_bound (μ := vlasovMeasure f 0) hCK0 hCPd0
        hKc_full hPc_full hKb_full hPb_full hv z z'
    have hBbound : ∀ v ∈ softTimeInterval T0, ∀ z z' : Phase,
        |bSourceKernel χ d f Φ v z z'| ≤ 2 * CK := by
      intro v hv z z'
      dsimp [bSourceKernel]
      calc |regularisedPulledBackKernel 2 χ d f Φ v z z' +
            regularisedPulledBackKernel 2 χ d f Φ v z' z|
          ≤ |regularisedPulledBackKernel 2 χ d f Φ v z z'| +
            |regularisedPulledBackKernel 2 χ d f Φ v z' z| := abs_add_le _ _
        _ ≤ CK + CK := add_le_add (hKb_full v hv z z') (hKb_full v hv z' z)
        _ = 2 * CK := by ring
    have hBint_meas : ∀ z : Phase,
        AEMeasurable (fun z' : Phase => Bint z z') (vlasovMeasure f 0) ∧
        Integrable (fun z' : Phase => (Bint z z') ^ 2) (vlasovMeasure f 0) := by
      intro z
      have h := timeIntegral_kernel_measurable_integrable (μ := vlasovMeasure f 0)
        (K := fun v z z' => bSourceKernel χ d f Φ v z z') (a := u) (b := Tau) z (T0 := T0)
        (hBcont_z z) huI.1 hTau.2 hub (M := 2 * CK) (by positivity)
        (fun v hv z' => hBbound v ⟨le_trans huS.1 hv.1, le_trans hv.2 hTau.2⟩ z z')
      simpa [Bint] using h
    have hC1int_meas : ∀ z : Phase,
        AEMeasurable (fun z' : Phase => C1int z z') (vlasovMeasure f 0) ∧
        Integrable (fun z' : Phase => (C1int z z') ^ 2) (vlasovMeasure f 0) := by
      intro z
      have h := timeIntegral_kernel_measurable_integrable (μ := vlasovMeasure f 0)
        (K := adjCompKernel (vlasovMeasure f 0) Kfun Pfam) (a := u) (b := Tau) z (T0 := T0)
        (hC1cont_z z) huI.1 hTau.2 hub (M := CK * (CP / d)) (mul_nonneg hCK0 hCPd0)
        (fun v hv z' => hC1b v ⟨le_trans huS.1 hv.1, le_trans hv.2 hTau.2⟩ z z')
      simpa [C1int] using h
    have hC2int_meas : ∀ z : Phase,
        AEMeasurable (fun z' : Phase => C2int z z') (vlasovMeasure f 0) ∧
        Integrable (fun z' : Phase => (C2int z z') ^ 2) (vlasovMeasure f 0) := by
      intro z
      have h := timeIntegral_kernel_measurable_integrable (μ := vlasovMeasure f 0)
        (K := rightCompKernel (vlasovMeasure f 0) Kfun Pfam) (a := u) (b := Tau) z (T0 := T0)
        (hC2cont_z z) huI.1 hTau.2 hub (M := (CP / d) * CK) (mul_nonneg hCPd0 hCK0)
        (fun v hv z' => hC2b v ⟨le_trans huS.1 hv.1, le_trans hv.2 hTau.2⟩ z z')
      simpa [C2int] using h
    -- pointwise bound at arbitrary z
    have hpoint : ∀ z : Phase,
        rowL2 (vlasovMeasure f 0) (Pk u Tau) z ≤
          Csrc * min (Real.sqrt ((Tau - u) * (1 + Real.log (1 / d))))
            ((Tau - u) / Real.sqrt d) + Kfac * ∫ v in u..Tau, G v := by
      intro z
      have hPeq : Pk u Tau = fun z z' => Bint z z' - C1int z z' - C2int z z' := by
        funext z z'
        exact m6CanonP_volterra_decomp hb hΦ hN1 huS hTau hub z z'
      have hBM := (hBint_meas z).1
      have hBI := (hBint_meas z).2
      have hC1M := (hC1int_meas z).1
      have hC1I := (hC1int_meas z).2
      have hC2M := (hC2int_meas z).1
      have hC2I := (hC2int_meas z).2
      have hstep1 := rowL2_sub_le (μ := vlasovMeasure f 0) (Q1 := Bint)
        (Q2 := fun z z' => C1int z z') (z := z) hBM hC1M hBI hC1I
      -- Wait Q1 must be binary Bint; Q1 z z' = Bint z z'. okay
      have hstep2 := rowL2_sub_le (μ := vlasovMeasure f 0)
        (Q1 := fun z z' => Bint z z' - C1int z z')
        (Q2 := C2int) (z := z) (hBM.sub hC1M)
        hC2M (by
          -- need integrable square of Bint - C1int
          have h := Integrable.of_bound
            (((hBM.sub hC1M).pow_const 2).aestronglyMeasurable)
            ((2 * CK * (Tau - u) + CK * (CP / d) * (Tau - u)) ^ 2) ?_
          · exact h
          · filter_upwards with z'
            have hbm : |Bint z z'| ≤ 2 * CK * (Tau - u) := by
              have hb := intervalIntegral.norm_integral_le_of_norm_le_const
                (a := u) (b := Tau) (C := 2 * CK)
                (f := fun v => bSourceKernel χ d f Φ v z z')
                (fun v hv => by
                  rw [Set.uIoc_of_le hub] at hv
                  rw [Real.norm_eq_abs]
                  exact hBbound v ⟨le_trans huS.1 (le_of_lt hv.1), le_trans hv.2 hTau.2⟩ z z')
              rw [Real.norm_eq_abs] at hb
              have hbma : |Tau - u| = Tau - u := abs_of_nonneg (sub_nonneg.mpr hub)
              rwa [hbma] at hb
            have hc1 : |C1int z z'| ≤ CK * (CP / d) * (Tau - u) := by
              have hb := intervalIntegral.norm_integral_le_of_norm_le_const
                (a := u) (b := Tau) (C := CK * (CP / d))
                (f := fun v => adjCompKernel (vlasovMeasure f 0) Kfun Pfam v z z')
                (fun v hv => by
                  rw [Set.uIoc_of_le hub] at hv
                  rw [Real.norm_eq_abs]
                  exact hC1b v ⟨le_trans huS.1 (le_of_lt hv.1), le_trans hv.2 hTau.2⟩ z z')
              rw [Real.norm_eq_abs] at hb
              have hbma : |Tau - u| = Tau - u := abs_of_nonneg (sub_nonneg.mpr hub)
              rwa [hbma] at hb
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            have hB0 : 0 ≤ 2 * CK * (Tau - u) := by positivity
            have hC0 : 0 ≤ CK * (CP / d) * (Tau - u) := by positivity
            have habs : |Bint z z' - C1int z z'| ≤
                2 * CK * (Tau - u) + CK * (CP / d) * (Tau - u) := by
              refine le_trans (abs_sub _ _) ?_
              exact add_le_add hbm hc1
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2)
        hC2I
      -- Need rewrite Pk = (Bint - C1int) - C2int
      have hPexpr : rowL2 (vlasovMeasure f 0) (Pk u Tau) z =
          rowL2 (vlasovMeasure f 0)
            (fun z z' => Bint z z' - C1int z z' - C2int z z') z := by
        rw [hPeq]
      rw [hPexpr]
      -- bound each term
      have hBrow : rowL2 (vlasovMeasure f 0) Bint z ≤
          Csrc * min (Real.sqrt ((Tau - u) * (1 + Real.log (1 / d))))
            ((Tau - u) / Real.sqrt d) := by
        exact hCsrc d hd0 hd1 u Tau huI.1 hub hTau.2 z
      have hC1row : rowL2 (vlasovMeasure f 0) C1int z ≤ CR * ∫ v in u..Tau, G v := by
        have hsub : Set.Icc u Tau ⊆ softTimeInterval T0 := fun v hv =>
          ⟨le_trans huS.1 hv.1, le_trans hv.2 hTau.2⟩
        have hjoint : ContinuousOn (fun q : ℝ × Phase =>
            adjCompKernel (vlasovMeasure f 0) Kfun Pfam q.1 z q.2)
            (Set.Icc u Tau ×ˢ (Set.univ : Set Phase)) :=
          (hC1cont_z z).mono (Set.prod_mono hsub (subset_univ _))
        have hmeas_int : AEStronglyMeasurable (fun q : ℝ × Phase =>
            adjCompKernel (vlasovMeasure f 0) Kfun Pfam q.1 z q.2)
            ((volume.restrict (Set.uIoc u Tau)).prod (vlasovMeasure f 0)) :=
          aeStronglyMeasurable_interval_prod_gen (T0 := T0) (ν := vlasovMeasure f 0)
            (hC1cont_z z) huI.1 hTau.2 hub
        have hbound_int : ∃ M : ℝ, ∀ v ∈ Set.Icc u Tau, ∀ z1 z2 : Phase,
            |adjCompKernel (vlasovMeasure f 0) Kfun Pfam v z1 z2| ≤ M :=
          ⟨CK * (CP / d), fun v hv z1 z2 => hC1b v (hsub hv) z1 z2⟩
        have hti := rowL2_timeIntegral_le_integral (μ := vlasovMeasure f 0)
          (K := adjCompKernel (vlasovMeasure f 0) Kfun Pfam) hub z
          hjoint hmeas_int hbound_int
        refine hti.trans ?_
        have hboundv : ∀ v ∈ Set.Icc u Tau,
            rowL2 (vlasovMeasure f 0) (adjCompKernel (vlasovMeasure f 0) Kfun Pfam v) z ≤
              CR * G v := by
          intro v hv
          exact hC1_row v (hsub hv) z
        have hcont_row : ContinuousOn (fun v => rowL2 (vlasovMeasure f 0)
            (adjCompKernel (vlasovMeasure f 0) Kfun Pfam v) z) (Set.Icc u Tau) :=
          rowL2_continuousOn_of_joint (μ := vlasovMeasure f 0) z hjoint hbound_int
        have hint1 : IntervalIntegrable (fun v => rowL2 (vlasovMeasure f 0)
            (adjCompKernel (vlasovMeasure f 0) Kfun Pfam v) z) volume u Tau := by
          have hcont_u : ContinuousOn (fun v => rowL2 (vlasovMeasure f 0)
              (adjCompKernel (vlasovMeasure f 0) Kfun Pfam v) z) (Set.uIcc u Tau) := by
            rwa [Set.uIcc_of_le hub]
          exact hcont_u.intervalIntegrable
        have hint2 : IntervalIntegrable (fun v => CR * G v) volume u Tau :=
          (hG_int u Tau huI.1 hTau.2 hub).const_mul CR
        calc ∫ v in u..Tau, rowL2 (vlasovMeasure f 0)
              (adjCompKernel (vlasovMeasure f 0) Kfun Pfam v) z
            ≤ ∫ v in u..Tau, CR * G v :=
              intervalIntegral.integral_mono_on hub hint1 hint2 hboundv
          _ = CR * ∫ v in u..Tau, G v := intervalIntegral.integral_const_mul _ _
      have hC2row : rowL2 (vlasovMeasure f 0) C2int z ≤ CR * ∫ v in u..Tau, G v := by
        have hsub : Set.Icc u Tau ⊆ softTimeInterval T0 := fun v hv =>
          ⟨le_trans huS.1 hv.1, le_trans hv.2 hTau.2⟩
        have hjoint : ContinuousOn (fun q : ℝ × Phase =>
            rightCompKernel (vlasovMeasure f 0) Kfun Pfam q.1 z q.2)
            (Set.Icc u Tau ×ˢ (Set.univ : Set Phase)) :=
          (hC2cont_z z).mono (Set.prod_mono hsub (subset_univ _))
        have hmeas_int : AEStronglyMeasurable (fun q : ℝ × Phase =>
            rightCompKernel (vlasovMeasure f 0) Kfun Pfam q.1 z q.2)
            ((volume.restrict (Set.uIoc u Tau)).prod (vlasovMeasure f 0)) :=
          aeStronglyMeasurable_interval_prod_gen (T0 := T0) (ν := vlasovMeasure f 0)
            (hC2cont_z z) huI.1 hTau.2 hub
        have hbound_int : ∃ M : ℝ, ∀ v ∈ Set.Icc u Tau, ∀ z1 z2 : Phase,
            |rightCompKernel (vlasovMeasure f 0) Kfun Pfam v z1 z2| ≤ M :=
          ⟨(CP / d) * CK, fun v hv z1 z2 => hC2b v (hsub hv) z1 z2⟩
        have hti := rowL2_timeIntegral_le_integral (μ := vlasovMeasure f 0)
          (K := rightCompKernel (vlasovMeasure f 0) Kfun Pfam) hub z
          hjoint hmeas_int hbound_int
        refine hti.trans ?_
        have hboundv : ∀ v ∈ Set.Icc u Tau,
            rowL2 (vlasovMeasure f 0) (rightCompKernel (vlasovMeasure f 0) Kfun Pfam v) z ≤
              CR * G v := by
          intro v hv
          exact hC2_row v (hsub hv) z
        have hcont_row : ContinuousOn (fun v => rowL2 (vlasovMeasure f 0)
            (rightCompKernel (vlasovMeasure f 0) Kfun Pfam v) z) (Set.Icc u Tau) :=
          rowL2_continuousOn_of_joint (μ := vlasovMeasure f 0) z hjoint hbound_int
        have hint1 : IntervalIntegrable (fun v => rowL2 (vlasovMeasure f 0)
            (rightCompKernel (vlasovMeasure f 0) Kfun Pfam v) z) volume u Tau := by
          have hcont_u : ContinuousOn (fun v => rowL2 (vlasovMeasure f 0)
              (rightCompKernel (vlasovMeasure f 0) Kfun Pfam v) z) (Set.uIcc u Tau) := by
            rwa [Set.uIcc_of_le hub]
          exact hcont_u.intervalIntegrable
        have hint2 : IntervalIntegrable (fun v => CR * G v) volume u Tau :=
          (hG_int u Tau huI.1 hTau.2 hub).const_mul CR
        calc ∫ v in u..Tau, rowL2 (vlasovMeasure f 0)
              (rightCompKernel (vlasovMeasure f 0) Kfun Pfam v) z
            ≤ ∫ v in u..Tau, CR * G v :=
              intervalIntegral.integral_mono_on hub hint1 hint2 hboundv
          _ = CR * ∫ v in u..Tau, G v := intervalIntegral.integral_const_mul _ _
      have hcombine : rowL2 (vlasovMeasure f 0)
            (fun z z' => Bint z z' - C1int z z' - C2int z z') z ≤
            (rowL2 (vlasovMeasure f 0) Bint z +
              rowL2 (vlasovMeasure f 0) C1int z) +
              rowL2 (vlasovMeasure f 0) C2int z := by
        calc rowL2 (vlasovMeasure f 0)
              (fun z z' => Bint z z' - C1int z z' - C2int z z') z
            ≤ rowL2 (vlasovMeasure f 0)
                (fun z z' => Bint z z' - C1int z z') z +
              rowL2 (vlasovMeasure f 0) C2int z := hstep2
          _ ≤ (rowL2 (vlasovMeasure f 0) Bint z +
                rowL2 (vlasovMeasure f 0) C1int z) +
              rowL2 (vlasovMeasure f 0) C2int z :=
              add_le_add hstep1 (le_refl _)
      refine hcombine.trans ?_
      calc (rowL2 (vlasovMeasure f 0) Bint z +
            rowL2 (vlasovMeasure f 0) C1int z) +
            rowL2 (vlasovMeasure f 0) C2int z
          ≤ ((Csrc * min (Real.sqrt ((Tau - u) * (1 + Real.log (1 / d))))
              ((Tau - u) / Real.sqrt d)) + CR * ∫ v in u..Tau, G v) +
              CR * ∫ v in u..Tau, G v := add_le_add (add_le_add hBrow hC1row) hC2row
        _ = Csrc * min (Real.sqrt ((Tau - u) * (1 + Real.log (1 / d))))
              ((Tau - u) / Real.sqrt d) + Kfac * ∫ v in u..Tau, G v := by
              dsimp [Kfac]; ring
    -- take rowSupD
    have hGineq := rowSupD_le (fun z => hpoint z)
    simpa [G] using hGineq
  -- now conclude using Gronwall on [s, Tau]
  let A : ℝ := Csrc * min (Real.sqrt ((Tau - s) * (1 + Real.log (1 / d))))
    ((Tau - s) / Real.sqrt d)
  have hA0 : 0 ≤ A := by
    dsimp [A]
    refine mul_nonneg hCsrc0 (le_min (Real.sqrt_nonneg _) ?_)
    have hts0 : 0 ≤ Tau - s := sub_nonneg.mpr hsTau
    positivity
  have hGnonneg_s : ∀ u ∈ Set.Icc s Tau, 0 ≤ G u := by
    intro u hu
    have huS : u ∈ softTimeInterval T0 := ⟨le_trans hs0 hu.1, le_trans hu.2 hTau.2⟩
    exact hG_nonneg u huS
  have hGint_s : IntervalIntegrable G volume s Tau := hG_int s Tau hs0 hTau.2 hsTau
  have hGbound_s : ∀ u ∈ Set.Icc s Tau,
      G u ≤ A + Kfac * ∫ v in u..Tau, G v := by
    intro u hu
    have huI0 : u ∈ Set.Icc (0 : ℝ) Tau := ⟨le_trans hs0 hu.1, hu.2⟩
    have hsource_le : Csrc * min (Real.sqrt ((Tau - u) * (1 + Real.log (1 / d))))
        ((Tau - u) / Real.sqrt d) ≤ A := by
      have hc0 : 0 ≤ 1 + Real.log (1 / d) := by
        have hlog0 : 0 ≤ Real.log (1 / d) := by
          refine Real.log_nonneg ?_
          rw [le_div_iff₀ hd0]
          linarith [hd1]
        linarith
      have hdiff : Tau - u ≤ Tau - s := by linarith [hu.1]
      have hmono := sourceMin_mono (c := 1 + Real.log (1 / d)) (d := d)
        hc0 hd0 (by linarith [hu.2]) hdiff
      dsimp [A]
      exact mul_le_mul_of_nonneg_left hmono hCsrc0
    exact (hineq u huI0).trans (add_le_add hsource_le (le_refl _))
  have hgr := volterra_gronwall_integrable (G := G) (A := A) (K := Kfac)
    hsTau hA0 hKfac0 hGnonneg_s hGint_s hGbound_s (s := s) (by constructor <;> linarith)
  have hfactor : 1 + Kfac * (Tau - s) * Real.exp (Kfac * (Tau - s)) ≤ Cfac := by
    have hdts0 : 0 ≤ Tau - s := sub_nonneg.mpr hsTau
    have hdtsT : Tau - s ≤ T0 := by linarith [hTau.2, hs0]
    have hexp_le : Real.exp (Kfac * (Tau - s)) ≤ Real.exp (Kfac * T0) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdtsT hKfac0)
    have hmul : (Tau - s) * Real.exp (Kfac * (Tau - s)) ≤
        T0 * Real.exp (Kfac * T0) :=
      mul_le_mul hdtsT hexp_le (Real.exp_pos _).le hT0.le
    have hmul2 := mul_le_mul_of_nonneg_left hmul hKfac0
    dsimp [Cfac]
    linarith
  calc G s ≤ A * (1 + Kfac * (Tau - s) * Real.exp (Kfac * (Tau - s))) := hgr
    _ ≤ A * Cfac := mul_le_mul_of_nonneg_left hfactor hA0
    _ = (Csrc * Cfac) * min (Real.sqrt ((Tau - s) * (1 + Real.log (1 / d))))
        ((Tau - s) / Real.sqrt d) := by
        dsimp [A]; ring

end RieszChaos.ProofsB.SoftGrad
