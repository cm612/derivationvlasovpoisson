module

public import RieszChaos.ProofsB.E3Grad.SG27
public import RieszChaos.ProofsB.E3.RowProof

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

lemma rowSupPglob_le (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ Crow : ℝ, 0 ≤ Crow ∧ ∀ {N : ℕ}, 2 ≤ N →
      ∀ {Tau : ℝ}, Tau ∈ softTimeInterval T0 →
      ∀ {u : ℝ}, 0 ≤ u → u ≤ Tau →
        rowSupL2 (vlasovMeasure f 0)
            (fun z z' => Pglob hb hΦ N Tau u z z') ≤
          Crow * min (Real.sqrt ((Tau - u) * (1 + Real.log (1 / softCutoffScale σ N))))
            ((Tau - u) / Real.sqrt (softCutoffScale σ N)) := by
  obtain ⟨Crow, hCrow0, hCrow⟩ := SoftGrad.m6CanonP_rowSup_single_le hb hΦ
  refine ⟨Crow, hCrow0, ?_⟩
  intro N hN Tau hTau u hu0 huTau
  have hPfun : (fun z z' => Pglob hb hΦ N Tau u z z') =
      fun z z' => m6CanonP hb hΦ N u Tau z z' := by
    funext z z'
    exact Pglob_eq_on_soft hb hΦ (N := N) (Tau := Tau)
      ⟨hu0, le_trans huTau hTau.2⟩ z z'
  rw [hPfun]
  exact hCrow hN Tau hTau u hu0 huTau

set_option maxHeartbeats 790000 in
lemma gradL2_Pglob_via_mix_le (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ CB : ℝ, 0 ≤ CB ∧ ∀ (N : ℕ), 2 ≤ N →
      ∀ (Tau t : ℝ), Tau ∈ softTimeInterval T0 → 0 ≤ t → t ≤ Tau →
        gradL2 (vlasovMeasure f 0)
            (fun z z' => Pglob hb hΦ N Tau t z z') ≤
          CB * (1 / softCutoffScale σ N) *
            min (Real.sqrt (Tau - t))
              ((Tau - t) / Real.sqrt (softCutoffScale σ N)) := by
  classical
  have hT0 : 0 < T0 := hb.hT0
  have hσ0 : 0 < σ := hb.hσ0
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hb.limiting hb.hT0
  obtain ⟨Csrc, hCsrc0, hCsrc⟩ := eq_softgrad_source_grad hb hΦ
  obtain ⟨Cg, hCg0, hCg⟩ := gradL2_Pglob_le hb hΦ
  obtain ⟨CrowP, hCrowP0, hCrowP⟩ := rowSupPglob_le hb hΦ
  obtain ⟨Csh, hCsh0, hCsh⟩ := eq_softgrad_schur_log hb hΦ
  obtain ⟨CP0, hCP00, hCP0b⟩ := SoftGrad.canonP_uniform_bound hb hΦ
  obtain ⟨CD0, hCD00, hCD0⟩ := m2_canonP_fderiv_all hb hΦ
  let CB : ℝ := Csrc + Csh * (CrowP * (6 * (1 + T0)) + Cg * T0)
  have hCB0 : 0 ≤ CB := by
    dsimp [CB]
    have h1 : 0 ≤ 6 * (1 + T0) := by positivity
    have h2 : 0 ≤ CrowP * (6 * (1 + T0)) := mul_nonneg hCrowP0 h1
    have h3 : 0 ≤ Cg * T0 := mul_nonneg hCg0 hT0.le
    have h4 : 0 ≤ CrowP * (6 * (1 + T0)) + Cg * T0 := add_nonneg h2 h3
    have h5 : 0 ≤ Csh * (CrowP * (6 * (1 + T0)) + Cg * T0) := mul_nonneg hCsh0 h4
    linarith
  refine ⟨CB, hCB0, ?_⟩
  intro N hN Tau t hTau ht0 htTau
  have hN1 : 1 ≤ N := by omega
  set d : ℝ := softCutoffScale σ N with hddef
  have hd0 : 0 < d := softCutoffScale_pos (σ := σ) (by omega)
  have hd1 : d < 1 := softCutoffScale_lt_one hσ0 (by omega)
  have hL0 : 0 ≤ 1 + Real.log (1 / d) := by
    have hlog : 0 ≤ Real.log (1 / d) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hd0]
      linarith
    linarith
  set μ : Measure Phase := vlasovMeasure f 0 with hμdef
  haveI hprobμ : IsProbabilityMeasure μ := by simpa [μ] using hprob0
  let K : ℝ → Phase → Phase → ℝ := fun u z z' =>
    Kglob T0 χ d f Φ u z z'
  let P : ℝ → Phase → Phase → ℝ := fun u z z' =>
    Pglob hb hΦ N Tau u z z'
  let A : Phase → Phase → ℝ := fun z z' =>
    ∫ v in t..Tau, SoftGrad.bSourceKernel χ d f Φ v z z'
  let B : Phase → Phase → ℝ := timeIntegratedKernel (compKernel μ K P) t Tau
  have hmval0 : 0 ≤ min (Real.sqrt (Tau - t)) ((Tau - t) / Real.sqrt d) := by
    refine le_min (Real.sqrt_nonneg _) ?_
    positivity
  -- pointwise decomposition
  let Qsub : Phase → Phase → ℝ := fun z z' => Pglob hb hΦ N Tau t z z'
  have hsub : ∀ z z', Qsub z z' = A z z' - B z z' := by
    intro z z'
    dsimp [Qsub]
    have h23 := canonP_eq_bSource_sub_comp (hb := hb) (hΦ := hΦ)
      (N := N) hN1 hTau ht0 htTau z z'
    have hp : Pglob hb hΦ N Tau t z z' = m6CanonP hb hΦ N t Tau z z' :=
      Pglob_eq_on_soft hb hΦ (N := N) (Tau := Tau)
        ⟨ht0, le_trans htTau hTau.2⟩ z z'
    rw [hp]
    dsimp [A, B, K, P, μ, d]
    exact h23
  -- bounds for K and P
  obtain ⟨CK, hCK0, hCKb_raw⟩ := Kglob_bound (T0 := T0) (χ := χ) (f := f)
    (Φ := Φ) hb hΦ hN1
  obtain ⟨CP, hCP0, hCPb_raw⟩ := Pglob_bound (T0 := T0) (χ := χ) (f := f)
    (Φ := Φ) hb hΦ hN1 hTau
  obtain ⟨Dk, hDk0, hDk_raw⟩ := Kglob_deriv_bound (T0 := T0) (χ := χ) (f := f)
    (Φ := Φ) hb hΦ hN1
  obtain ⟨Dp, hDp0, hDp_raw⟩ := Pglob_deriv_bound hb hΦ hN1 hTau
  let CQ : ℝ := CP / d
  have hCQ0 : 0 ≤ CQ := div_nonneg hCP0 hd0.le
  let DK : ℝ := Dk / d ^ 3
  have hDK0 : 0 ≤ DK := by dsimp [DK]; positivity
  let DQ : ℝ := Dp / d ^ 3
  have hDQ0 : 0 ≤ DQ := by dsimp [DQ]; positivity
  have hKcont : Continuous (fun q : ℝ × (Phase × Phase) =>
      K q.1 q.2.1 q.2.2) := by
    simpa [K, d] using Kglob_continuous hb hΦ hd0
  have hQcont : Continuous (fun q : ℝ × (Phase × Phase) =>
      P q.1 q.2.1 q.2.2) := by
    simpa [P, μ, d] using Pglob_continuous hb hΦ hN1 Tau
  have hKdiff : ∀ u : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase => K u p.1 p.2) := by
    intro u
    simpa [K, d] using Kglob_contDiff_phase hb hΦ hd0 u
  have hQdiff : ∀ u : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase => P u p.1 p.2) := by
    intro u
    simpa [P, d] using Pglob_contDiff_phase hb hΦ hN1 Tau u
  have hKb : ∀ u z z', |K u z z'| ≤ CK := fun u z z' => hCKb_raw u z z'
  have hQb : ∀ u z z', |P u z z'| ≤ CQ := by
    intro u z z'
    simpa [P, CQ, d] using hCPb_raw u z z'
  have hKD : ∀ u (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => K u q.1 q.2) p‖ ≤ DK := by
    intro u p
    simpa [K, DK, d] using hDk_raw u p
  have hQD : ∀ u (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => P u q.1 q.2) p‖ ≤ DQ := by
    intro u p
    simpa [P, DQ, d] using hDp_raw u p
  -- Schur core
  have hschur : ∀ u ∈ Set.Icc t Tau,
      gradL2 μ (compKernel μ K P u) ≤
        Csh * ((1 + Real.log (1 / d)) * rowSupL2 μ (P u) +
          gradL2 μ (P u)) := by
    intro u hu
    have huSoft : u ∈ softTimeInterval T0 :=
      ⟨le_trans ht0 hu.1, le_trans hu.2 hTau.2⟩
    let Qstat : Phase → Phase → ℝ := fun w x => m6CanonP hb hΦ N u Tau w x
    have hQstat_diff : ContDiff ℝ 1 (fun p : Phase × Phase => Qstat p.1 p.2) :=
      m6CanonP_contDiff_phase hb hΦ hN1 u Tau
    have hQstat_bd : ∃ B0 : ℝ, 0 ≤ B0 ∧ ∀ z z', |Qstat z z'| ≤ B0 := by
      refine ⟨CP0 / d, div_nonneg hCP00 hd0.le, fun z z' => ?_⟩
      exact hCP0b N hN1 u huSoft Tau hTau z z'
    have hQstat_D : ∃ D0 : ℝ, 0 ≤ D0 ∧ ∀ p : Phase × Phase,
        ‖fderiv ℝ (fun q : Phase × Phase => Qstat q.1 q.2) p‖ ≤ D0 := by
      refine ⟨CD0 / d ^ 3, div_nonneg hCD00 (by positivity), fun p => ?_⟩
      exact hCD0 N hN1 u huSoft Tau hTau p.1 p.2
    have hsch := hCsh d hd0 hd1 u huSoft Qstat hQstat_diff hQstat_bd hQstat_D
    have hcomp_eq : compKernel μ K P u =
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
        dsimp [K, d]
        exact Kglob_eq_on_soft hb huSoft w x
      have hPfun : (fun (_ : ℝ) (w x : Phase) => P u w x) =
          fun (_ : ℝ) (w x : Phase) => Qstat w x := by
        funext _ w x
        dsimp [P, Qstat]
        exact Pglob_eq_on_soft hb hΦ huSoft w x
      simp only [hKfun, hPfun]
    rw [hcomp_eq]
    have hP_u : P u = Qstat := by
      funext w x
      dsimp [P, Qstat]
      exact Pglob_eq_on_soft hb hΦ huSoft w x
    have hlog1 : Real.log (1 / d) = -Real.log d := by
      rw [Real.log_div one_ne_zero hd0.ne', Real.log_one]
      ring
    rw [hP_u]
    simpa [hlog1, μ] using hsch
  -- measurability and boundedness for SG16
  have hrowmeas : AEStronglyMeasurable (fun u : ℝ => rowSupL2 μ (P u))
      (volume.restrict (Set.uIoc t Tau)) := by
    have h := Pglob_rowSup_measurable (T0 := T0) (χ := χ) (f := f) (Φ := Φ)
      hb hΦ hN1 Tau
    simpa [P, μ] using h.aestronglyMeasurable
  have hgradmeas : AEStronglyMeasurable (fun u : ℝ => gradL2 μ (P u))
      (volume.restrict (Set.uIoc t Tau)) := by
    have h := Pglob_gradL2_measurable (T0 := T0) (χ := χ) (f := f) (Φ := Φ)
      hb hΦ hN1 hTau
    simpa [P, μ] using h.aestronglyMeasurable
  have hrowbdd : ∃ CR : ℝ, ∀ u ∈ Set.Icc t Tau, rowSupL2 μ (P u) ≤ CR := by
    refine ⟨CrowP * min (Real.sqrt ((Tau - t) * (1 + Real.log (1 / d))))
        ((Tau - t) / Real.sqrt d), fun u hu => ?_⟩
    have hu0 : 0 ≤ u := le_trans ht0 hu.1
    have huTau : u ≤ Tau := hu.2
    have hrowu := hCrowP hN hTau hu0 huTau
    have hmono := min_sqrt_div_monotone (d := d) hd0
      (L := 1 + Real.log (1 / d)) hL0 (show Tau - u ≤ Tau - t by linarith [hu.1])
    calc rowSupL2 μ (P u)
        ≤ CrowP * min (Real.sqrt ((Tau - u) * (1 + Real.log (1 / d))))
            ((Tau - u) / Real.sqrt d) := by
          simpa [P, μ, d] using hrowu
      _ ≤ CrowP * min (Real.sqrt ((Tau - t) * (1 + Real.log (1 / d))))
            ((Tau - t) / Real.sqrt d) :=
          mul_le_mul_of_nonneg_left hmono hCrowP0
  obtain ⟨Dglob, hDglob0, hDglob⟩ := Pglob_gradL2_le_global hb hΦ hN1 hTau
  have hgradbdd : ∃ CG : ℝ, ∀ u ∈ Set.Icc t Tau, gradL2 μ (P u) ≤ CG :=
    ⟨Dglob, fun u hu => by simpa [P, μ] using hDglob u⟩
  have hCbound : gradL2 μ B ≤
      Csh * ∫ u in t..Tau,
        ((1 + Real.log (1 / d)) * rowSupL2 μ (P u) +
          gradL2 μ (P u)) := by
    simpa [B, μ] using gradL2_timeIntegrated_comp_le (μ := μ)
      hCK0 hCQ0 hDK0 hDQ0 hKcont hQcont hKdiff hQdiff hKb hQb hKD hQD
      htTau hCsh0 hL0 hschur hrowmeas hgradmeas hrowbdd hgradbdd
  -- integral bound via SG27
  have hmix := integral_Pglob_mix_le (hb := hb) (hΦ := hΦ) (N := N) hN
    (Tau := Tau) (a := t) hTau ht0 htTau hCg0 hCrowP0
    (fun u hu => hCg N hN Tau u hTau (le_trans ht0 hu.1) hu.2)
    (fun u hu => hCrowP hN hTau (le_trans ht0 hu.1) hu.2)
  have hB_le : gradL2 μ B ≤
      Csh * (CrowP * (6 * (1 + T0)) + Cg * T0) * (1 / d) *
        min (Real.sqrt (Tau - t)) ((Tau - t) / Real.sqrt d) := by
    calc gradL2 μ B
        ≤ Csh * ∫ u in t..Tau,
            ((1 + Real.log (1 / d)) * rowSupL2 μ (P u) +
              gradL2 μ (P u)) := hCbound
      _ ≤ Csh * ((CrowP * (6 * (1 + T0)) + Cg * T0) * (1 / d) *
            min (Real.sqrt (Tau - t)) ((Tau - t) / Real.sqrt d)) := by
          refine mul_le_mul_of_nonneg_left ?_ hCsh0
          simpa [P, μ, d] using hmix
      _ = Csh * (CrowP * (6 * (1 + T0)) + Cg * T0) * (1 / d) *
            min (Real.sqrt (Tau - t)) ((Tau - t) / Real.sqrt d) := by ring
  have hA_le : gradL2 μ A ≤
      Csrc * (1 / d) * min (Real.sqrt (Tau - t)) ((Tau - t) / Real.sqrt d) := by
    have h := hCsrc d hd0 hd1 t Tau ht0 hTau.2 htTau
    simpa [A, μ, d] using h
  -- triangle inequality for Qsub = A - B
  have h1 : ∀ z z', HasFDerivAt (fun w : Phase => A w z')
      (fderiv ℝ (fun w : Phase => A w z') z) z := by
    intro z z'
    have hd := bSource_timeIntegral_hasFDerivAt hb hΦ hd0 hd1 ht0
      hTau.2 htTau z z'
    have hfun : (fun w : Phase => A w z') =
        fun x : Phase => ∫ v in t..Tau,
          SoftGrad.bSourceKernel χ d f Φ v x z' := rfl
    rw [hfun, hd.fderiv]
    exact hd
  have h2 : ∀ z z', HasFDerivAt (fun w : Phase => B w z')
      (fderiv ℝ (fun w : Phase => B w z') z) z := by
    intro z z'
    have hd := hasFDerivAt_timeIntegrated_comp (μ := μ)
      hCK0 hCQ0 hDK0 hDQ0 hKcont hQcont hKdiff hQdiff hKb hQb hKD hQD
      htTau z z'
    have hfun : (fun w : Phase => B w z') =
        fun x : Phase => timeIntegratedKernel (compKernel μ K P) t Tau x z' := rfl
    rw [hfun, hd.fderiv]
    exact hd
  have hm1 : AEMeasurable (fun p : Phase × Phase =>
      (gradNormKernel A p.1 p.2) ^ 2) (μ.prod μ) := by
    have h := gradNorm_bSource_timeIntegral_aemeasurable hb hΦ hd0 hd1 ht0
      hTau.2 htTau
    simpa [A, μ, d] using h
  have hm2 : AEMeasurable (fun p : Phase × Phase =>
      (gradNormKernel B p.1 p.2) ^ 2) (μ.prod μ) := by
    have hsm := gradNormKernel_timeIntegrated_comp_eq_integral (μ := μ)
      hCK0 hCQ0 hDK0 hDQ0 hKcont hQcont hKdiff hQdiff hKb hQb hKD hQD htTau
    have hsm' : StronglyMeasurable (fun p : Phase × Phase =>
        fderiv ℝ (fun w : Phase => B w p.2) p.1) := by
      simpa [B] using hsm
    exact gradNorm_sq_aemeasurable_of_fderiv_stronglyMeasurable (μ := μ)
      (Q := B) hsm'
  have hmsub : AEMeasurable (fun p : Phase × Phase =>
      (gradNormKernel Qsub p.1 p.2) ^ 2) (μ.prod μ) :=
    gradNorm_sq_aemeasurable_of_contDiff (μ := μ) (Q := Qsub)
      (Pglob_contDiff_phase hb hΦ hN1 Tau t)
  obtain ⟨BA, hBA0, hBA⟩ := gradNorm_bSource_timeIntegral_le_const hb hΦ
    hd0 hd1 ht0 hTau.2 htTau
  have hb1 : ∀ p : Phase × Phase, gradNormKernel A p.1 p.2 ≤ BA := by
    intro p
    simpa [A, d] using hBA p.1 p.2
  have hB20 : 0 ≤ (CQ * DK + CK * DQ) * (Tau - t) := by
    have hc : 0 ≤ CQ * DK + CK * DQ := by
      have h1' : 0 ≤ CQ * DK := mul_nonneg hCQ0 hDK0
      have h2' : 0 ≤ CK * DQ := mul_nonneg hCK0 hDQ0
      linarith
    exact mul_nonneg hc (sub_nonneg.mpr htTau)
  have hb2 : ∀ p : Phase × Phase,
      gradNormKernel B p.1 p.2 ≤ (CQ * DK + CK * DQ) * (Tau - t) := by
    intro p
    simpa [B, μ] using gradNorm_timeIntegrated_comp_le_const (μ := μ)
      hCK0 hCQ0 hDK0 hDQ0 hKcont hQcont hKdiff hQdiff hKb hQb hKD hQD
      htTau p.1 p.2
  have htri := gradL2_sub_le_of_hasFDerivAt (μ := μ)
    (Q1 := A) (Q2 := B) (Qsub := Qsub) hsub h1 h2 hm1 hm2 hmsub
    hBA0 hB20 hb1 hb2
  calc gradL2 μ Qsub
      ≤ gradL2 μ A + gradL2 μ B := htri
    _ ≤ Csrc * (1 / d) * min (Real.sqrt (Tau - t)) ((Tau - t) / Real.sqrt d) +
          Csh * (CrowP * (6 * (1 + T0)) + Cg * T0) * (1 / d) *
            min (Real.sqrt (Tau - t)) ((Tau - t) / Real.sqrt d) :=
        add_le_add hA_le hB_le
    _ = CB * (1 / d) * min (Real.sqrt (Tau - t)) ((Tau - t) / Real.sqrt d) := by
        dsimp [CB]
        ring

lemma gradL2_le_of_fderiv_bound {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Q : Phase → Phase → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hQdiff : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2))
    (hQD : ∀ p : Phase × Phase,
      ‖fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p‖ ≤ B) :
    gradL2 μ Q ≤ B := by
  have hmeas : AEMeasurable (fun p : Phase × Phase =>
      (gradNormKernel Q p.1 p.2) ^ 2) (μ.prod μ) :=
    gradNorm_sq_aemeasurable_of_contDiff (μ := μ) hQdiff
  refine gradL2_le_of_gradNorm_bound_const hB0 hmeas ?_
  intro z z'
  unfold gradNormKernel
  rw [fderiv_section_fst z z' (hQdiff.differentiable one_ne_zero (z, z'))]
  exact (fstDeriv_norm_le z z').trans (hQD (z, z'))

lemma log_row_const_le {d Δ : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hΔ0 : 0 ≤ Δ) :
    (1 + Real.log (1 / d)) *
      min (Real.sqrt (Δ * (1 + Real.log (1 / d)))) (Δ / Real.sqrt d) ≤
      6 * (1 / d) * min (Real.sqrt Δ) (Δ / Real.sqrt d) := by
  set L : ℝ := 1 + Real.log (1 / d) with hLdef
  have hlog0 : 0 ≤ Real.log (1 / d) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hd0]
    linarith
  have hL0 : 0 ≤ L := by dsimp [L]; linarith
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hLle : L ≤ 3 / Real.sqrt d := by
    dsimp [L]
    exact one_add_log_inv_le_three_inv_sqrt hd0 hd1
  have hsqrtd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hsqrtd_le_one : Real.sqrt d ≤ 1 := Real.sqrt_le_one.mpr (le_of_lt hd1)
  by_cases hcase : Δ ≤ d
  · have hmin1 : min (Real.sqrt (Δ * L)) (Δ / Real.sqrt d) = Δ / Real.sqrt d := by
      apply min_eq_right
      calc Δ / Real.sqrt d ≤ Real.sqrt Δ := div_sqrt_le_sqrt_of_le hd0 hΔ0 hcase
        _ ≤ Real.sqrt (Δ * L) := by
            refine Real.sqrt_le_sqrt ?_
            nlinarith [hΔ0, hL1]
    have hmin2 : min (Real.sqrt Δ) (Δ / Real.sqrt d) = Δ / Real.sqrt d :=
      min_eq_right (div_sqrt_le_sqrt_of_le hd0 hΔ0 hcase)
    rw [hmin1, hmin2]
    have hcoef : (3 / Real.sqrt d) ≤ 6 * (1 / d) := by
      have h6d : 6 * (1 / d) = 6 / (Real.sqrt d ^ 2) := by
        rw [Real.sq_sqrt hd0.le]
        ring
      rw [h6d]
      have hpowpos : 0 < Real.sqrt d ^ 2 := by positivity
      rw [div_le_div_iff₀ hsqrtd_pos hpowpos]
      have hr2 : Real.sqrt d ^ 2 ≤ Real.sqrt d := by
        rw [sq]
        exact mul_le_of_le_one_right hsqrtd_pos.le hsqrtd_le_one
      nlinarith [hsqrtd_pos]
    calc L * (Δ / Real.sqrt d)
        ≤ (3 / Real.sqrt d) * (Δ / Real.sqrt d) :=
          mul_le_mul_of_nonneg_right hLle (by positivity)
      _ ≤ (6 * (1 / d)) * (Δ / Real.sqrt d) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
  · have hdlt : d < Δ := lt_of_not_ge hcase
    have hmin2 : min (Real.sqrt Δ) (Δ / Real.sqrt d) = Real.sqrt Δ :=
      min_eq_left (sqrt_le_div_sqrt_of_le hd0 hΔ0 hdlt.le)
    rw [hmin2]
    set q : ℝ := Real.sqrt (Real.sqrt d) with hqdef
    have hqpos : 0 < q := by
      dsimp [q]
      exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hd0)
    have hq1 : q ≤ 1 := by
      dsimp [q]
      exact Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr (le_of_lt hd1))
    have hq2 : q ^ 2 = Real.sqrt d := by
      dsimp [q]
      rw [Real.sq_sqrt (Real.sqrt_nonneg d)]
    have hq4 : q ^ 4 = d := by
      calc q ^ 4 = (q ^ 2) ^ 2 := by ring
        _ = (Real.sqrt d) ^ 2 := by rw [hq2]
        _ = d := Real.sq_sqrt hd0.le
    have hLle' : L ≤ 3 / q ^ 2 := by simpa [hq2] using hLle
    have hsqrtL_le : Real.sqrt L ≤ Real.sqrt 3 / q := by
      have h1 : Real.sqrt L ≤ Real.sqrt (3 / q ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        simpa [hq2] using hLle
      have h2 : Real.sqrt (3 / q ^ 2) = Real.sqrt 3 / q := by
        rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq hqpos.le]
      rwa [h2] at h1
    have hLsqrt_le : L * Real.sqrt L ≤ 3 * Real.sqrt 3 / q ^ 3 := by
      calc L * Real.sqrt L ≤ (3 / q ^ 2) * (Real.sqrt 3 / q) :=
            mul_le_mul hLle' hsqrtL_le (Real.sqrt_nonneg L) (by positivity)
        _ = 3 * Real.sqrt 3 / q ^ 3 := by field_simp [hqpos.ne']
    have hq3pos : 0 < q ^ 3 := by positivity
    have h3sqrt3_le : 3 * Real.sqrt 3 ≤ 6 := by
      have hsqrt3 : Real.sqrt 3 ≤ 2 := by
        rw [Real.sqrt_le_iff]; norm_num
      nlinarith
    have hcoef_le : 3 * Real.sqrt 3 / q ^ 3 ≤ 6 / d := by
      rw [← hq4]
      have hq4pos : 0 < q ^ 4 := by positivity
      rw [div_le_div_iff₀ hq3pos hq4pos]
      have hle : 3 * Real.sqrt 3 * q ^ 4 ≤ 6 * q ^ 3 := by
        have hq3le : q ^ 3 ≤ 1 := by
          calc q ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hqpos.le hq1 3
            _ = 1 := by norm_num
        have h1 : 3 * Real.sqrt 3 * q ^ 4 ≤ 6 * q ^ 4 :=
          mul_le_mul_of_nonneg_right h3sqrt3_le (by positivity)
        have h2 : q ^ 4 ≤ q ^ 3 := by
          calc q ^ 4 = q ^ 3 * q := by ring
            _ ≤ q ^ 3 * 1 := mul_le_mul_of_nonneg_left hq1 (by positivity)
            _ = q ^ 3 := by ring
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 6) (sub_nonneg.mpr h2)]
      nlinarith [hle]
    have hLmin : L * min (Real.sqrt (Δ * L)) (Δ / Real.sqrt d) ≤
        L * Real.sqrt (Δ * L) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hL0
    have hsqrt_mul : Real.sqrt (Δ * L) = Real.sqrt Δ * Real.sqrt L :=
      Real.sqrt_mul hΔ0 L
    calc L * min (Real.sqrt (Δ * L)) (Δ / Real.sqrt d)
        ≤ L * Real.sqrt (Δ * L) := hLmin
      _ = Real.sqrt Δ * (L * Real.sqrt L) := by rw [hsqrt_mul]; ring
      _ ≤ Real.sqrt Δ * (6 / d) :=
          mul_le_mul_of_nonneg_left (hLsqrt_le.trans hcoef_le) (Real.sqrt_nonneg Δ)
      _ = 6 * (1 / d) * Real.sqrt Δ := by field_simp [hd0.ne']
