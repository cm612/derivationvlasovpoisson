module

public import RieszChaos.ProofsB.E3Grad.SG25Core

public import RieszChaos.ProofsB.E3Grad.SG24
public import RieszChaos.ProofsB.E3Grad.M5SchurLog
public import RieszChaos.ProofsB.E3.GronwallProof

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

set_option maxHeartbeats 790000 in
lemma gradL2_Pglob_le (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 2 ≤ N →
      ∀ (Tau r : ℝ), Tau ∈ softTimeInterval T0 → 0 ≤ r → r ≤ Tau →
        gradL2 (vlasovMeasure f 0) (fun z z' => Pglob hb hΦ N Tau r z z') ≤
          C * (1 / softCutoffScale σ N) *
            min (Real.sqrt (Tau - r))
              ((Tau - r) / Real.sqrt (softCutoffScale σ N)) := by
  classical
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hσ0 : 0 < σ := hb.hσ0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hΦfields : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  obtain ⟨Csrc, hCsrc0, hCsrc⟩ := eq_softgrad_source_grad hb hΦ
  obtain ⟨Csh, hCsh0, hCsh⟩ := eq_softgrad_schur_log hb hΦ
  obtain ⟨Crow, hCrow0, hCrow⟩ := SoftGrad.m6CanonP_rowSup_single_le hb hΦ
  obtain ⟨CP0, hCP00, hCP0b⟩ := SoftGrad.canonP_uniform_bound hb hΦ
  obtain ⟨CD0, hCD00, hCD0⟩ := m2_canonP_fderiv_all hb hΦ
  let Kfac : ℝ := Csh
  let Cfac : ℝ := 1 + Kfac * T0 * Real.exp (Kfac * T0)
  have hKfac0 : 0 ≤ Kfac := hCsh0
  have hCfac0 : 0 ≤ Cfac := by
    dsimp [Cfac]
    have : 0 ≤ Kfac * T0 * Real.exp (Kfac * T0) := by positivity
    linarith
  let Cbase : ℝ := Csrc + Csh * Crow * (6 * (1 + T0))
  have hCbase0 : 0 ≤ Cbase := by
    dsimp [Cbase]
    have h6 : 0 ≤ 6 * (1 + T0) := by positivity
    positivity
  refine ⟨Cbase * Cfac, mul_nonneg hCbase0 hCfac0, ?_⟩
  intro N hN Tau r hTau hr0 hrTau
  have hN1 : 1 ≤ N := by omega
  let d : ℝ := softCutoffScale σ N
  have hd0 : 0 < d := softCutoffScale_pos (σ := σ) (by omega)
  have hd1 : d < 1 := softCutoffScale_lt_one hσ0 (by omega)
  have hlog0 : 0 ≤ 1 + Real.log (1 / d) := by
    have hlog : 0 ≤ Real.log (1 / d) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hd0]
      linarith
    linarith
  let μ : Measure Phase := vlasovMeasure f 0
  let K : ℝ → Phase → Phase → ℝ := fun u z z' => Kglob T0 χ d f Φ u z z'
  let Q : ℝ → Phase → Phase → ℝ := fun u z z' => Pglob hb hΦ N Tau u z z'
  have hPglob_eq_soft : ∀ u ∈ softTimeInterval T0, ∀ z z',
      Pglob hb hΦ N Tau u z z' = m6CanonP hb hΦ N u Tau z z' := by
    intro u hu z z'
    exact Pglob_eq_on_soft hb hΦ hu z z'
  obtain ⟨CK, hCK0, hCKb_raw⟩ := Kglob_bound (T0 := T0) (χ := χ) (f := f)
    (Φ := Φ) hb hΦ (N := N) hN1
  obtain ⟨CP, hCP0, hCPb_raw⟩ := Pglob_bound (T0 := T0) (χ := χ) (f := f)
    (Φ := Φ) hb hΦ hN1 hTau
  obtain ⟨Dk, hDk0, hDk_raw⟩ := Kglob_deriv_bound (T0 := T0) (χ := χ) (f := f)
    (Φ := Φ) hb hΦ (N := N) hN1
  obtain ⟨Dp, hDp0, hDp_raw⟩ := Pglob_deriv_bound hb hΦ hN1 hTau
  let CQ : ℝ := CP / d
  have hCQ0 : 0 ≤ CQ := div_nonneg hCP0 hd0.le
  let DK : ℝ := Dk / d ^ 3
  have hDK0 : 0 ≤ DK := by dsimp [DK]; positivity
  let DQ : ℝ := Dp / d ^ 3
  have hDQ0 : 0 ≤ DQ := by dsimp [DQ]; positivity
  have hKb : ∀ u z z', |K u z z'| ≤ CK := fun u z z' => hCKb_raw u z z'
  have hQb : ∀ u z z', |Q u z z'| ≤ CQ := fun u z z' => hCPb_raw u z z'
  have hKdiff : ∀ u : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase => K u p.1 p.2) :=
    fun u => Kglob_contDiff_phase hb hΦ hd0 u
  have hQdiff : ∀ u : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase => Q u p.1 p.2) :=
    fun u => Pglob_contDiff_phase hb hΦ hN1 Tau u
  have hKD : ∀ u (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => K u q.1 q.2) p‖ ≤ DK :=
    fun u p => hDk_raw u p
  have hQD : ∀ u (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => Q u q.1 q.2) p‖ ≤ DQ :=
    fun u p => hDp_raw u p
  have hKcont : Continuous (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2) :=
    Kglob_continuous hb hΦ hd0
  have hQcont : Continuous (fun q : ℝ × (Phase × Phase) => Q q.1 q.2.1 q.2.2) :=
    Pglob_continuous hb hΦ hN1 Tau
  -- global bound on G
  obtain ⟨Dglob, hDglob0, hDglob⟩ := Pglob_gradL2_le_global hb hΦ hN1 hTau
  let G : ℝ → ℝ := fun u => gradL2 μ (fun z z' => Pglob hb hΦ N Tau u z z')
  have hG_bound : ∀ u : ℝ, G u ≤ Dglob := by intro u; exact hDglob u
  have hGmeas : Measurable G := by
    have h := Pglob_gradL2_measurable (T0 := T0) (χ := χ) (f := f) (Φ := Φ)
      hb hΦ hN1 hTau
    simpa [G, μ] using h
  have hGnonneg : ∀ u ∈ Set.Icc r Tau, 0 ≤ G u := fun _ _ => Real.sqrt_nonneg _
  have hGint : IntervalIntegrable G volume r Tau := by
    refine intervalIntegrable_of_aestronglyMeasurable_bound hrTau hDglob0
      hGmeas.aestronglyMeasurable ?_
    filter_upwards with u
    have h0 : 0 ≤ G u := Real.sqrt_nonneg _
    rw [abs_of_nonneg h0]
    exact hG_bound u
  let δ : ℝ := Tau - r
  let mval : ℝ := min (Real.sqrt δ) (δ / Real.sqrt d)
  have hδ0 : 0 ≤ δ := by dsimp [δ]; linarith
  have hδT : δ ≤ T0 := by dsimp [δ]; linarith [hTau.2, hr0]
  have hmval0 : 0 ≤ mval := by
    dsimp [mval]
    refine le_min (Real.sqrt_nonneg _) ?_
    positivity
  let A : ℝ := Cbase * (1 / d) * mval
  have hA0 : 0 ≤ A := by
    dsimp [A]
    have : 0 ≤ 1 / d := by positivity
    positivity
  -- step inequality for Gronwall
  have hstep : ∀ s ∈ Set.Icc r Tau, G s ≤ A + Csh * ∫ u in s..Tau, G u := by
    intro s hs
    have hs0 : 0 ≤ s := le_trans hr0 hs.1
    have hsTau : s ≤ Tau := hs.2
    have hsSoft : s ∈ softTimeInterval T0 := ⟨hs0, le_trans hsTau hTau.2⟩
    let Sfun : Phase → Phase → ℝ := fun z z' =>
      ∫ v in s..Tau, SoftGrad.bSourceKernel χ d f Φ v z z'
    let Cfun : Phase → Phase → ℝ :=
      timeIntegratedKernel (compKernel μ K Q) s Tau
    -- decomposition
    have hsub_pt : ∀ z z', Pglob hb hΦ N Tau s z z' = Sfun z z' - Cfun z z' := by
      intro z z'
      have hdec := canonP_eq_bSource_sub_comp hb hΦ hN1 hTau hs0 hsTau z z'
      have hp : Pglob hb hΦ N Tau s z z' = m6CanonP hb hΦ N s Tau z z' :=
        Pglob_eq_on_soft hb hΦ (N := N) (Tau := Tau) hsSoft z z'
      rw [hp, hdec]
    -- derivatives for triangle inequality
    have h1 : ∀ z z', HasFDerivAt (fun w : Phase => Sfun w z')
        (fderiv ℝ (fun w : Phase => Sfun w z') z) z := by
      intro z z'
      have hd := bSource_timeIntegral_hasFDerivAt hb hΦ hd0 hd1 hs0 hTau.2 hsTau z z'
      rw [hd.fderiv]
      exact hd
    have h2 : ∀ z z', HasFDerivAt (fun w : Phase => Cfun w z')
        (fderiv ℝ (fun w : Phase => Cfun w z') z) z := by
      intro z z'
      have hd := hasFDerivAt_timeIntegrated_comp (μ := μ)
        hCK0 hCQ0 hDK0 hDQ0 hKcont hQcont hKdiff hQdiff hKb hQb hKD hQD hsTau z z'
      rw [hd.fderiv]
      exact hd
    have hm1 : AEMeasurable (fun p : Phase × Phase =>
        (gradNormKernel Sfun p.1 p.2) ^ 2) (μ.prod μ) := by
      have h := gradNorm_bSource_timeIntegral_aemeasurable hb hΦ hd0 hd1 hs0 hTau.2 hsTau
      simpa [Sfun, μ] using h
    have hm2 : AEMeasurable (fun p : Phase × Phase =>
        (gradNormKernel Cfun p.1 p.2) ^ 2) (μ.prod μ) := by
      have hsm := gradNormKernel_timeIntegrated_comp_eq_integral (μ := μ)
        hCK0 hCQ0 hDK0 hDQ0 hKcont hQcont hKdiff hQdiff hKb hQb hKD hQD hsTau
      have h := gradNorm_sq_aemeasurable_of_fderiv_stronglyMeasurable (μ := μ)
        (Q := Cfun) hsm
      exact h
    have hmsub : AEMeasurable (fun p : Phase × Phase =>
        (gradNormKernel (fun z z' => Pglob hb hΦ N Tau s z z') p.1 p.2) ^ 2)
        (μ.prod μ) := by
      have h := gradNorm_sq_aemeasurable_of_contDiff (μ := μ)
        (Q := fun z z' => Pglob hb hΦ N Tau s z z')
        (Pglob_contDiff_phase hb hΦ hN1 Tau s)
      exact h
    obtain ⟨B1, hB10, hB1⟩ := gradNorm_bSource_timeIntegral_le_const hb hΦ hd0 hd1
      hs0 hTau.2 hsTau
    let B2 : ℝ := (CQ * DK + CK * DQ) * (Tau - s)
    have hB20 : 0 ≤ B2 := by
      dsimp [B2]
      have hCs : 0 ≤ CQ * DK + CK * DQ := by
        have : 0 ≤ CQ * DK := mul_nonneg hCQ0 hDK0
        have : 0 ≤ CK * DQ := mul_nonneg hCK0 hDQ0
        linarith
      exact mul_nonneg hCs (sub_nonneg.mpr hsTau)
    have hB2 : ∀ p : Phase × Phase,
        gradNormKernel Cfun p.1 p.2 ≤ B2 := by
      intro p
      exact gradNorm_timeIntegrated_comp_le_const (μ := μ)
        hCK0 hCQ0 hDK0 hDQ0 hKcont hQcont hKdiff hQdiff hKb hQb hKD hQD
        hsTau p.1 p.2
    have htri := gradL2_sub_le_of_hasFDerivAt (μ := μ)
      (Q1 := Sfun) (Q2 := Cfun)
      (Qsub := fun z z' => Pglob hb hΦ N Tau s z z')
      hsub_pt h1 h2 hm1 hm2 hmsub hB10 hB20 (fun p => hB1 p.1 p.2) hB2
    -- bound gradL2 Sfun
    have hSbound : gradL2 μ Sfun ≤ Csrc * (1 / d) * mval := by
      have hs_bound := hCsrc d hd0 hd1 s Tau hs0 hTau.2 hsTau
      have hmin_le : min (Real.sqrt (Tau - s)) ((Tau - s) / Real.sqrt d) ≤ mval := by
        dsimp [mval, δ]
        exact min_sqrt_div_monotone' hd0 (by linarith [hs.1])
      calc gradL2 μ Sfun ≤ Csrc * (1 / d) *
            min (Real.sqrt (Tau - s)) ((Tau - s) / Real.sqrt d) := hs_bound
        _ ≤ Csrc * (1 / d) * mval := by
            refine mul_le_mul_of_nonneg_left hmin_le ?_
            exact mul_nonneg hCsrc0 (by positivity)
    -- Schur bound pointwise for compKernel K Q
    have hschur : ∀ u ∈ Set.Icc s Tau,
        gradL2 μ (compKernel μ K Q u) ≤
          Csh * ((1 + Real.log (1 / d)) * rowSupL2 μ (Q u) +
            gradL2 μ (Q u)) := by
      intro u hu
      have huSoft : u ∈ softTimeInterval T0 :=
        ⟨le_trans hs0 hu.1, le_trans hu.2 hTau.2⟩
      let Qstat : Phase → Phase → ℝ := fun w x => m6CanonP hb hΦ N u Tau w x
      have hQstat_diff : ContDiff ℝ 1 (fun p : Phase × Phase => Qstat p.1 p.2) :=
        m6CanonP_contDiff_phase hb hΦ hN1 u Tau
      have hQstat_bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ z z', |Qstat z z'| ≤ B := by
        refine ⟨CP0 / d, div_nonneg hCP00 hd0.le, fun z z' => ?_⟩
        exact hCP0b N hN1 u huSoft Tau hTau z z'
      have hQstat_D : ∃ D : ℝ, 0 ≤ D ∧ ∀ p : Phase × Phase,
          ‖fderiv ℝ (fun q : Phase × Phase => Qstat q.1 q.2) p‖ ≤ D := by
        refine ⟨CD0 / d ^ 3, div_nonneg hCD00 (by positivity), fun p => ?_⟩
        exact hCD0 N hN1 u huSoft Tau hTau p.1 p.2
      have hsch := hCsh d hd0 hd1 u huSoft Qstat hQstat_diff hQstat_bd hQstat_D
      have hcomp_eq : compKernel μ K Q u =
          fun z z' =>
            SoftGrad.adjCompKernel μ
              (fun _ w x => regularisedPulledBackKernel 2 χ d f Φ u w x)
              (fun _ w x => Qstat w x) u z z' +
            SoftGrad.rightCompKernel μ
              (fun _ w x => regularisedPulledBackKernel 2 χ d f Φ u w x)
              (fun _ w x => Qstat w x) u z z' := by
        funext z z'
        rw [compKernel_eq_adj_add_right]
        have hKfun : (fun (_ : ℝ) (w x : Phase) => K u w x) =
            fun (_ : ℝ) (w x : Phase) =>
              regularisedPulledBackKernel 2 χ d f Φ u w x := by
          funext _ w x
          exact Kglob_eq_on_soft hb huSoft w x
        have hPfun : (fun (_ : ℝ) (w x : Phase) => Q u w x) =
            fun (_ : ℝ) (w x : Phase) => Qstat w x := by
          funext _ w x
          exact hPglob_eq_soft u huSoft w x
        simp only [hKfun, hPfun]
      rw [hcomp_eq]
      have hQ_u : Q u = Qstat := by
        funext w x
        exact hPglob_eq_soft u huSoft w x
      have hlog1 : Real.log (1 / d) = -Real.log d := by
        rw [Real.log_div one_ne_zero hd0.ne', Real.log_one]
        ring
      rw [hQ_u]
      simpa [hlog1, μ] using hsch
    -- measurability and boundedness for SG16
    have hrowmeas : AEStronglyMeasurable
        (fun u : ℝ => rowSupL2 μ (Q u))
        (volume.restrict (Set.uIoc s Tau)) := by
      have h := Pglob_rowSup_measurable (T0 := T0) (χ := χ) (f := f) (Φ := Φ)
        hb hΦ hN1 Tau
      simpa [Q, μ] using h.aestronglyMeasurable
    have hgradmeas : AEStronglyMeasurable
        (fun u : ℝ => gradL2 μ (Q u))
        (volume.restrict (Set.uIoc s Tau)) := by
      have h := Pglob_gradL2_measurable (T0 := T0) (χ := χ) (f := f) (Φ := Φ)
        hb hΦ hN1 hTau
      simpa [Q, μ] using h.aestronglyMeasurable
    let CRbVal : ℝ := Crow * min (Real.sqrt (T0 * (1 + Real.log (1 / d))))
      (T0 / Real.sqrt d)
    have hCRbVal0 : 0 ≤ CRbVal := by
      dsimp [CRbVal]
      have hL0 : 0 ≤ 1 + Real.log (1 / d) := hlog0
      refine mul_nonneg hCrow0 (le_min (Real.sqrt_nonneg _) ?_)
      positivity
    have hrowbdd_le : ∀ u ∈ Set.Icc s Tau, rowSupL2 μ (Q u) ≤ CRbVal := by
      intro u hu
      have hL0 : 0 ≤ 1 + Real.log (1 / d) := hlog0
      have huSoft : u ∈ softTimeInterval T0 :=
        ⟨le_trans hs0 hu.1, le_trans hu.2 hTau.2⟩
      have hu0 : 0 ≤ u := le_trans hs0 hu.1
      have huTau : u ≤ Tau := hu.2
      have hrowu : rowSupL2 μ (Q u) ≤
          Crow * min (Real.sqrt ((Tau - u) * (1 + Real.log (1 / d))))
            ((Tau - u) / Real.sqrt d) := by
        dsimp [Q]
        rw [show (fun z z' => Pglob hb hΦ N Tau u z z') =
            fun z z' => m6CanonP hb hΦ N u Tau z z' from by
              funext z z'; exact hPglob_eq_soft u huSoft z z']
        exact hCrow hN Tau hTau u hu0 huTau
      have hδle : Tau - u ≤ T0 := by linarith [hTau.2, hu0]
      have hmono := min_sqrt_div_monotone (d := d) hd0 (L := 1 + Real.log (1 / d))
        hL0 hδle
      calc rowSupL2 μ (Q u)
          ≤ Crow * min (Real.sqrt ((Tau - u) * (1 + Real.log (1 / d))))
              ((Tau - u) / Real.sqrt d) := hrowu
        _ ≤ Crow * min (Real.sqrt (T0 * (1 + Real.log (1 / d))))
              (T0 / Real.sqrt d) := by
            refine mul_le_mul_of_nonneg_left hmono hCrow0
        _ = CRbVal := rfl
    have hrowbdd : ∃ CRb : ℝ, ∀ u ∈ Set.Icc s Tau, rowSupL2 μ (Q u) ≤ CRb :=
      ⟨CRbVal, hrowbdd_le⟩
    have hgradbdd : ∃ CG : ℝ, ∀ u ∈ Set.Icc s Tau, gradL2 μ (Q u) ≤ CG := by
      refine ⟨Dglob, fun u hu => ?_⟩
      exact hDglob u
    have hCbound : gradL2 μ Cfun ≤
        Csh * ∫ u in s..Tau,
          ((1 + Real.log (1 / d)) * rowSupL2 μ (Q u) + gradL2 μ (Q u)) := by
      exact gradL2_timeIntegrated_comp_le (μ := μ)
        hCK0 hCQ0 hDK0 hDQ0 hKcont hQcont hKdiff hQdiff hKb hQb hKD hQD
        hsTau hCsh0 hlog0 hschur hrowmeas hgradmeas hrowbdd hgradbdd
    -- integrability of the two integral pieces
    have hRowInt : IntervalIntegrable
        (fun u : ℝ => (1 + Real.log (1 / d)) * rowSupL2 μ (Q u)) volume s Tau := by
      refine intervalIntegrable_of_aestronglyMeasurable_bound hsTau
        (mul_nonneg hlog0 hCRbVal0) (hrowmeas.const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      rw [Set.uIoc_of_le hsTau] at hu
      have huI : u ∈ Set.Icc s Tau := ⟨le_of_lt hu.1, hu.2⟩
      have h0 : 0 ≤ rowSupL2 μ (Q u) :=
        rowSupL2_nonneg_of_abs_bound hCQ0 (hQdiff u).continuous (hQb u)
      have hle := hrowbdd_le u huI
      rw [abs_of_nonneg (mul_nonneg hlog0 h0)]
      exact mul_le_mul_of_nonneg_left hle hlog0
    have hGint_s : IntervalIntegrable G volume s Tau := by
      refine intervalIntegrable_of_aestronglyMeasurable_bound hsTau hDglob0
        hGmeas.aestronglyMeasurable ?_
      filter_upwards with u
      have h0 : 0 ≤ G u := Real.sqrt_nonneg _
      rw [abs_of_nonneg h0]
      exact hG_bound u
    -- row integral bound
    have hrow_int_bound :
        ∫ u in s..Tau, (1 + Real.log (1 / d)) * rowSupL2 μ (Q u) ≤
          Crow * (6 * (1 + T0)) * (1 / d) * mval := by
      have hL0 : 0 ≤ 1 + Real.log (1 / d) := hlog0
      let g : ℝ → ℝ := fun v =>
        (1 + Real.log (1 / d)) *
          min (Real.sqrt (v * (1 + Real.log (1 / d)))) (v / Real.sqrt d)
      have hgcont : Continuous g := by
        dsimp [g]
        have h1 : Continuous (fun v : ℝ =>
            Real.sqrt (v * (1 + Real.log (1 / d)))) :=
          Real.continuous_sqrt.comp (continuous_id.mul continuous_const)
        have h2 : Continuous (fun v : ℝ => v / Real.sqrt d) :=
          continuous_id.div_const _
        exact continuous_const.mul (h1.min h2)
      have hgint : IntervalIntegrable g volume s Tau := hgcont.intervalIntegrable s Tau
      have hpt : ∀ u ∈ Set.Icc s Tau,
          (1 + Real.log (1 / d)) * rowSupL2 μ (Q u) ≤
            Crow * g (Tau - u) := by
        intro u hu
        have huSoft : u ∈ softTimeInterval T0 :=
          ⟨le_trans hs0 hu.1, le_trans hu.2 hTau.2⟩
        have hu0 : 0 ≤ u := le_trans hs0 hu.1
        have huTau : u ≤ Tau := hu.2
        have hrowu : rowSupL2 μ (Q u) ≤
            Crow * min (Real.sqrt ((Tau - u) * (1 + Real.log (1 / d))))
              ((Tau - u) / Real.sqrt d) := by
          dsimp [Q]
          rw [show (fun z z' => Pglob hb hΦ N Tau u z z') =
              fun z z' => m6CanonP hb hΦ N u Tau z z' from by
                funext z z'; exact hPglob_eq_soft u huSoft z z']
          exact hCrow hN Tau hTau u hu0 huTau
        calc (1 + Real.log (1 / d)) * rowSupL2 μ (Q u)
            ≤ (1 + Real.log (1 / d)) *
                (Crow * min (Real.sqrt ((Tau - u) * (1 + Real.log (1 / d))))
                  ((Tau - u) / Real.sqrt d)) :=
              mul_le_mul_of_nonneg_left hrowu hL0
          _ = Crow * g (Tau - u) := by dsimp [g]; ring
      have hCrowg_int : IntervalIntegrable (fun u => Crow * g (Tau - u)) volume s Tau := by
        have hshift : Continuous (fun u : ℝ => Crow * g (Tau - u)) := by
          have hsub : Continuous (fun u : ℝ => Tau - u) := continuous_const.sub continuous_id
          exact continuous_const.mul (hgcont.comp hsub)
        exact hshift.intervalIntegrable s Tau
      have hmono := intervalIntegral.integral_mono_on hsTau hRowInt hCrowg_int hpt
      have hshiftInt : (∫ u in s..Tau, Crow * g (Tau - u)) =
          Crow * ∫ v in (0 : ℝ)..(Tau - s), g v := by
        rw [intervalIntegral.integral_const_mul]
        have h := row_integral_shift_eq g s Tau
        rw [h]
      have hg_bound : ∫ v in (0 : ℝ)..(Tau - s), g v ≤
          (6 * (1 + T0)) * (1 / d) *
            min (Real.sqrt (Tau - s)) ((Tau - s) / Real.sqrt d) := by
        have hδs0 : 0 ≤ Tau - s := sub_nonneg.mpr hsTau
        have hδsT : Tau - s ≤ T0 := by linarith [hTau.2, hs0]
        have hrow := row_forcing_bound (T0 := T0) (d := d) (δ := Tau - s)
          hT0 hd0 hd1 hδs0 hδsT
        have hint_eq : ∫ v in (0 : ℝ)..(Tau - s), g v =
            (1 + Real.log (1 / d)) *
              ∫ v in (0 : ℝ)..(Tau - s),
                min (Real.sqrt (v * (1 + Real.log (1 / d)))) (v / Real.sqrt d) := by
          dsimp [g]
          rw [intervalIntegral.integral_const_mul]
        rw [hint_eq]
        exact hrow
      have hminmono : min (Real.sqrt (Tau - s)) ((Tau - s) / Real.sqrt d) ≤ mval := by
        dsimp [mval, δ]
        exact min_sqrt_div_monotone' hd0 (by linarith [hs.1])
      calc ∫ u in s..Tau, (1 + Real.log (1 / d)) * rowSupL2 μ (Q u)
          ≤ ∫ u in s..Tau, Crow * g (Tau - u) := hmono
        _ = Crow * ∫ v in (0 : ℝ)..(Tau - s), g v := hshiftInt
        _ ≤ Crow * ((6 * (1 + T0)) * (1 / d) *
              min (Real.sqrt (Tau - s)) ((Tau - s) / Real.sqrt d)) := by
            refine mul_le_mul_of_nonneg_left hg_bound hCrow0
        _ ≤ Crow * ((6 * (1 + T0)) * (1 / d) * mval) := by
            refine mul_le_mul_of_nonneg_left ?_ hCrow0
            have hfac0 : 0 ≤ (6 * (1 + T0)) * (1 / d) := by positivity
            exact mul_le_mul_of_nonneg_left hminmono hfac0
        _ = Crow * (6 * (1 + T0)) * (1 / d) * mval := by ring
    -- combine
    have hCsplit : gradL2 μ Cfun ≤
        Csh * (∫ u in s..Tau, (1 + Real.log (1 / d)) * rowSupL2 μ (Q u)) +
        Csh * ∫ u in s..Tau, G u := by
      have hIntEq : ∫ u in s..Tau,
          ((1 + Real.log (1 / d)) * rowSupL2 μ (Q u) + gradL2 μ (Q u)) =
          (∫ u in s..Tau, (1 + Real.log (1 / d)) * rowSupL2 μ (Q u)) +
          (∫ u in s..Tau, G u) := by
        rw [intervalIntegral.integral_add hRowInt hGint_s]
      calc gradL2 μ Cfun
          ≤ Csh * ∫ u in s..Tau,
              ((1 + Real.log (1 / d)) * rowSupL2 μ (Q u) + gradL2 μ (Q u)) := hCbound
        _ = Csh * ((∫ u in s..Tau, (1 + Real.log (1 / d)) * rowSupL2 μ (Q u)) +
              ∫ u in s..Tau, G u) := by rw [hIntEq]
        _ = Csh * (∫ u in s..Tau, (1 + Real.log (1 / d)) * rowSupL2 μ (Q u)) +
              Csh * ∫ u in s..Tau, G u := by ring
    have hCrowTerm : Csh * (∫ u in s..Tau,
        (1 + Real.log (1 / d)) * rowSupL2 μ (Q u)) ≤
        Csh * (Crow * (6 * (1 + T0)) * (1 / d) * mval) :=
      mul_le_mul_of_nonneg_left hrow_int_bound hCsh0
    have hGs : G s ≤ A + Csh * ∫ u in s..Tau, G u := by
      have hGs_eq : G s = gradL2 μ (fun z z' => Pglob hb hΦ N Tau s z z') := rfl
      calc G s ≤ gradL2 μ Sfun + gradL2 μ Cfun := htri
        _ ≤ Csrc * (1 / d) * mval +
              (Csh * (∫ u in s..Tau, (1 + Real.log (1 / d)) * rowSupL2 μ (Q u)) +
                Csh * ∫ u in s..Tau, G u) := by
            have hA := hSbound
            have hB := hCsplit
            linarith
        _ ≤ Csrc * (1 / d) * mval +
              (Csh * (Crow * (6 * (1 + T0)) * (1 / d) * mval) +
                Csh * ∫ u in s..Tau, G u) := by
            have h := hCrowTerm
            linarith
        _ = A + Csh * ∫ u in s..Tau, G u := by
            dsimp [A, Cbase]
            ring
    exact hGs
  -- Gronwall
  have hgw := eq_softgrad_gronwall (G := G) (A := A) (K := Csh)
    (a := r) (b := Tau) hrTau hA0 hCsh0 hGnonneg hGint hstep
    (s := r) ⟨le_rfl, hrTau⟩
  -- final factor comparison
  have hexp_le : 1 + Csh * (Tau - r) * Real.exp (Csh * (Tau - r)) ≤ Cfac := by
    have hδr0 : 0 ≤ Tau - r := hδ0
    have hδrT : Tau - r ≤ T0 := hδT
    have hmul : Csh * (Tau - r) ≤ Csh * T0 :=
      mul_le_mul_of_nonneg_left hδrT hCsh0
    have hexp : Real.exp (Csh * (Tau - r)) ≤ Real.exp (Csh * T0) :=
      Real.exp_le_exp.mpr hmul
    have hprod : (Tau - r) * Real.exp (Csh * (Tau - r)) ≤
        T0 * Real.exp (Csh * T0) :=
      mul_le_mul hδrT hexp (Real.exp_pos _).le hb.hT0.le
    have hmul2 : Csh * ((Tau - r) * Real.exp (Csh * (Tau - r))) ≤
        Csh * (T0 * Real.exp (Csh * T0)) :=
      mul_le_mul_of_nonneg_left hprod hCsh0
    dsimp [Cfac, Kfac]
    linarith
  have hfinal : G r ≤ A * Cfac := by
    have := mul_le_mul_of_nonneg_left hexp_le hA0
    linarith
  have hfinal' : G r ≤ (Cbase * Cfac) * (1 / d) * mval := by
    calc G r ≤ A * Cfac := hfinal
      _ = (Cbase * Cfac) * (1 / d) * mval := by dsimp [A]; ring
  have hfin2 : gradL2 (vlasovMeasure f 0)
      (fun z z' => Pglob hb hΦ N Tau r z z') ≤
      (Cbase * Cfac) * (1 / softCutoffScale σ N) *
        min (Real.sqrt (Tau - r)) ((Tau - r) / Real.sqrt (softCutoffScale σ N)) := by
    simpa [G, mval, δ, d, μ] using hfinal'
  exact hfin2


end RieszChaos.ProofsB.E3
