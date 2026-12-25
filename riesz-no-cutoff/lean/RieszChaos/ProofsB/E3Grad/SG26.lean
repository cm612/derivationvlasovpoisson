module

public import RieszChaos.ProofsB.E3Grad.SG25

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
lemma bSource_timeIntegral_fderiv_aestronglyMeasurable (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    {a0 b0 : ℝ} (ha0 : 0 ≤ a0) (hbT : b0 ≤ T0) (hab : a0 ≤ b0) :
    AEStronglyMeasurable (fun p : Phase × Phase =>
      fderiv ℝ (fun w : Phase =>
        ∫ v in a0..b0, SoftGrad.bSourceKernel χ d f Φ v w p.2) p.1)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  classical
  set μ : Measure Phase := vlasovMeasure f 0 with hμ
  set ρ : Measure (Phase × Phase) := μ.prod μ with hρ
  set ν : Measure ℝ := volume.restrict (Set.uIoc a0 b0) with hν
  have hG := bSource_fderiv_joint_aeStronglyMeasurable hb hΦ hd0 ha0 hab hbT
  have hGswap : AEStronglyMeasurable (fun pv : (Phase × Phase) × ℝ =>
      fderiv ℝ (fun x : Phase => SoftGrad.bSourceKernel χ d f Φ pv.2 x pv.1.2) pv.1.1)
      (ρ.prod ν) := by
    have hcomp := hG.comp_measurePreserving
      (Measure.measurePreserving_swap (μ := ρ) (ν := ν))
    have hfun : (fun q : ℝ × (Phase × Phase) =>
        fderiv ℝ (fun x : Phase => SoftGrad.bSourceKernel χ d f Φ q.1 x q.2.2) q.2.1) ∘
        Prod.swap = fun pv : (Phase × Phase) × ℝ =>
          fderiv ℝ (fun x : Phase => SoftGrad.bSourceKernel χ d f Φ pv.2 x pv.1.2) pv.1.1 := by
      funext pv
      rfl
    rw [hfun] at hcomp
    exact hcomp
  have hint_meas := hGswap.integral_prod_right'
  have hνI : ν = volume.restrict (Set.Ioc a0 b0) := by
    rw [hν, Set.uIoc_of_le hab]
  have hint_meas' : AEStronglyMeasurable (fun p : Phase × Phase =>
      ∫ v in a0..b0,
        fderiv ℝ (fun x : Phase => SoftGrad.bSourceKernel χ d f Φ v x p.2) p.1 ∂volume) ρ := by
    refine hint_meas.congr (Filter.Eventually.of_forall fun p => ?_)
    change (∫ y : ℝ, fderiv ℝ (fun x : Phase =>
      SoftGrad.bSourceKernel χ d f Φ y x p.2) p.1 ∂ν) =
      ∫ v in a0..b0, fderiv ℝ (fun x : Phase =>
        SoftGrad.bSourceKernel χ d f Φ v x p.2) p.1
    rw [intervalIntegral.integral_of_le hab, ← hνI]
  have hderEq : ∀ p : Phase × Phase,
      fderiv ℝ (fun w : Phase =>
        ∫ v in a0..b0, SoftGrad.bSourceKernel χ d f Φ v w p.2) p.1 =
      ∫ v in a0..b0,
        fderiv ℝ (fun x : Phase => SoftGrad.bSourceKernel χ d f Φ v x p.2) p.1 := by
    intro p
    exact (bSource_timeIntegral_hasFDerivAt hb hΦ hd0 hd1 ha0 hbT hab p.1 p.2).fderiv
  exact hint_meas'.congr (Filter.Eventually.of_forall fun p => (hderEq p).symm)

set_option maxHeartbeats 790000 in
lemma canonP_diff_eq_sub_comp (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {N : ℕ} (hN : 1 ≤ N)
    {Tau t s : ℝ} (hTau : Tau ∈ softTimeInterval T0) (hs0 : 0 ≤ s)
    (hst : s ≤ t) (htTau : t ≤ Tau) (z z' : Phase) :
    m6CanonP hb hΦ N s Tau z z' - m6CanonP hb hΦ N s t z z' =
      ((∫ v in t..Tau,
          SoftGrad.bSourceKernel χ (softCutoffScale σ N) f Φ v z z') -
        timeIntegratedKernel (compKernel (vlasovMeasure f 0)
          (fun u z z' => Kglob T0 χ (softCutoffScale σ N) f Φ u z z')
          (fun u z z' => Pglob hb hΦ N Tau u z z')) t Tau z z') -
      timeIntegratedKernel (compKernel (vlasovMeasure f 0)
        (fun u z z' => Kglob T0 χ (softCutoffScale σ N) f Φ u z z')
        (fun u z z' => Pglob hb hΦ N Tau u z z' -
          Pglob hb hΦ N t u z z')) s t z z' := by
  classical
  let d : ℝ := softCutoffScale σ N
  let μ : Measure Phase := vlasovMeasure f 0
  let K : ℝ → Phase → Phase → ℝ := fun u z z' => Kglob T0 χ d f Φ u z z'
  let Q1 : ℝ → Phase → Phase → ℝ := fun u z z' => Pglob hb hΦ N Tau u z z'
  let Q2 : ℝ → Phase → Phase → ℝ := fun u z z' => Pglob hb hΦ N t u z z'
  let Qd : ℝ → Phase → Phase → ℝ := fun u z z' => Q1 u z z' - Q2 u z z'
  haveI hprobμ : IsProbabilityMeasure μ :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero (f := f) hb.limiting hb.hT0
  have hd0 : 0 < d := softCutoffScale_pos (σ := σ) (by omega)
  have ht0 : 0 ≤ t := le_trans hs0 hst
  have htSoft : t ∈ softTimeInterval T0 := ⟨ht0, le_trans htTau hTau.2⟩
  have htT0 : t ≤ T0 := le_trans htTau hTau.2
  have hsTau : s ≤ Tau := le_trans hst htTau
  have hKcont : Continuous (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2) :=
    Kglob_continuous hb hΦ hd0
  have hQ1cont : Continuous (fun q : ℝ × (Phase × Phase) => Q1 q.1 q.2.1 q.2.2) :=
    Pglob_continuous hb hΦ hN Tau
  have hQ2cont : Continuous (fun q : ℝ × (Phase × Phase) => Q2 q.1 q.2.1 q.2.2) :=
    Pglob_continuous hb hΦ hN t
  have hQdcont : Continuous (fun q : ℝ × (Phase × Phase) => Qd q.1 q.2.1 q.2.2) := by
    have h := hQ1cont.sub hQ2cont
    have h' : Continuous (fun q : ℝ × (Phase × Phase) =>
        Q1 q.1 q.2.1 q.2.2 - Q2 q.1 q.2.1 q.2.2) := by
      rw [show (fun q : ℝ × (Phase × Phase) =>
          Q1 q.1 q.2.1 q.2.2 - Q2 q.1 q.2.1 q.2.2) =
          (fun q : ℝ × (Phase × Phase) => Q1 q.1 q.2.1 q.2.2) -
            (fun q : ℝ × (Phase × Phase) => Q2 q.1 q.2.1 q.2.2) from by
        funext q; rfl]
      exact h
    simpa [Qd] using h'
  obtain ⟨CK, hCK0, hCKb_raw⟩ := Kglob_bound (T0 := T0) (χ := χ) (f := f)
    (Φ := Φ) hb hΦ (N := N) hN
  obtain ⟨CP1, hCP10, hCP1b_raw⟩ := Pglob_bound (T0 := T0) (χ := χ) (f := f)
    (Φ := Φ) hb hΦ hN hTau
  obtain ⟨CP2, hCP20, hCP2b_raw⟩ := Pglob_bound (T0 := T0) (χ := χ) (f := f)
    (Φ := Φ) hb hΦ hN htSoft
  let CQ1 : ℝ := CP1 / d
  let CQ2 : ℝ := CP2 / d
  let CQd : ℝ := CQ1 + CQ2
  have hCQ10 : 0 ≤ CQ1 := div_nonneg hCP10 hd0.le
  have hCQ20 : 0 ≤ CQ2 := div_nonneg hCP20 hd0.le
  have hCQd0 : 0 ≤ CQd := by dsimp [CQd]; linarith
  have hKb : ∀ u z z', |K u z z'| ≤ CK := fun u z z' => hCKb_raw u z z'
  have hQ1b : ∀ u z z', |Q1 u z z'| ≤ CQ1 := fun u z z' => hCP1b_raw u z z'
  have hQ2b : ∀ u z z', |Q2 u z z'| ≤ CQ2 := fun u z z' => hCP2b_raw u z z'
  have hQdb : ∀ u z z', |Qd u z z'| ≤ CQd := by
    intro u z z'
    have h1 := hQ1b u z z'
    have h2 := hQ2b u z z'
    calc |Qd u z z'| = |Q1 u z z' - Q2 u z z'| := rfl
      _ ≤ |Q1 u z z'| + |Q2 u z z'| := abs_sub _ _
      _ ≤ CQ1 + CQ2 := add_le_add h1 h2
      _ = CQd := rfl
  have hC1cont : Continuous (fun q : ℝ × (Phase × Phase) =>
      compKernel μ K Q1 q.1 q.2.1 q.2.2) :=
    compKernel_continuous (μ := μ) hKcont hQ1cont hCK0 hCQ10 hKb hQ1b
  have hC2cont : Continuous (fun q : ℝ × (Phase × Phase) =>
      compKernel μ K Q2 q.1 q.2.1 q.2.2) :=
    compKernel_continuous (μ := μ) hKcont hQ2cont hCK0 hCQ20 hKb hQ2b
  have hCdcont : Continuous (fun q : ℝ × (Phase × Phase) =>
      compKernel μ K Qd q.1 q.2.1 q.2.2) :=
    compKernel_continuous (μ := μ) hKcont hQdcont hCK0 hCQd0 hKb hQdb
  have hslice1 : Continuous (fun u : ℝ => compKernel μ K Q1 u z z') := by
    have hm : Continuous (fun u : ℝ => ((u, (z, z')) : ℝ × (Phase × Phase))) := by fun_prop
    have hcomp := hC1cont.comp hm
    convert hcomp using 1
    funext u
    rfl
  have hslice2 : Continuous (fun u : ℝ => compKernel μ K Q2 u z z') := by
    have hm : Continuous (fun u : ℝ => ((u, (z, z')) : ℝ × (Phase × Phase))) := by fun_prop
    have hcomp := hC2cont.comp hm
    convert hcomp using 1
    funext u
    rfl
  have hsliceD : Continuous (fun u : ℝ => compKernel μ K Qd u z z') := by
    have hm : Continuous (fun u : ℝ => ((u, (z, z')) : ℝ × (Phase × Phase))) := by fun_prop
    have hcomp := hCdcont.comp hm
    convert hcomp using 1
    funext u
    rfl
  have hC1_st : IntervalIntegrable (fun u : ℝ => compKernel μ K Q1 u z z') volume s t :=
    hslice1.intervalIntegrable s t
  have hC1_tTau : IntervalIntegrable (fun u : ℝ => compKernel μ K Q1 u z z') volume t Tau :=
    hslice1.intervalIntegrable t Tau
  have hC2_st : IntervalIntegrable (fun u : ℝ => compKernel μ K Q2 u z z') volume s t :=
    hslice2.intervalIntegrable s t
  have hCd_st : IntervalIntegrable (fun u : ℝ => compKernel μ K Qd u z z') volume s t :=
    hsliceD.intervalIntegrable s t
  have hB_meas_st := bSource_aeStronglyMeasurable_time_snd_fixed hb hΦ hd0 hs0 hst htT0 z z'
  have hB_meas_tTau := bSource_aeStronglyMeasurable_time_snd_fixed hb hΦ hd0 ht0 htTau hTau.2 z z'
  have hB_st : IntervalIntegrable
      (fun u : ℝ => SoftGrad.bSourceKernel χ d f Φ u z z') volume s t := by
    refine intervalIntegrable_of_aestronglyMeasurable_bound hst (by positivity : 0 ≤ 2 * CK)
      hB_meas_st ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [Set.uIoc_of_le hst] at hu
    have huI : u ∈ Set.Icc s t := ⟨le_of_lt hu.1, hu.2⟩
    have huSoft : u ∈ softTimeInterval T0 :=
      ⟨le_trans hs0 huI.1, le_trans (le_trans huI.2 htTau) hTau.2⟩
    dsimp [SoftGrad.bSourceKernel]
    rw [← Kglob_eq_on_soft hb huSoft z z', ← Kglob_eq_on_soft hb huSoft z' z]
    calc |Kglob T0 χ d f Φ u z z' + Kglob T0 χ d f Φ u z' z|
        ≤ |Kglob T0 χ d f Φ u z z'| + |Kglob T0 χ d f Φ u z' z| := abs_add_le _ _
      _ ≤ CK + CK := add_le_add (hKb u z z') (hKb u z' z)
      _ = 2 * CK := by ring
  have hB_tTau : IntervalIntegrable
      (fun u : ℝ => SoftGrad.bSourceKernel χ d f Φ u z z') volume t Tau := by
    refine intervalIntegrable_of_aestronglyMeasurable_bound htTau (by positivity : 0 ≤ 2 * CK)
      hB_meas_tTau ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [Set.uIoc_of_le htTau] at hu
    have huI : u ∈ Set.Icc t Tau := ⟨le_of_lt hu.1, hu.2⟩
    have huSoft : u ∈ softTimeInterval T0 :=
      ⟨le_trans ht0 huI.1, le_trans huI.2 hTau.2⟩
    dsimp [SoftGrad.bSourceKernel]
    rw [← Kglob_eq_on_soft hb huSoft z z', ← Kglob_eq_on_soft hb huSoft z' z]
    calc |Kglob T0 χ d f Φ u z z' + Kglob T0 χ d f Φ u z' z|
        ≤ |Kglob T0 χ d f Φ u z z'| + |Kglob T0 χ d f Φ u z' z| := abs_add_le _ _
      _ ≤ CK + CK := add_le_add (hKb u z z') (hKb u z' z)
      _ = 2 * CK := by ring
  have hBsplit : (∫ v in s..Tau, SoftGrad.bSourceKernel χ d f Φ v z z') =
      (∫ v in s..t, SoftGrad.bSourceKernel χ d f Φ v z z') +
        ∫ v in t..Tau, SoftGrad.bSourceKernel χ d f Φ v z z' :=
    (intervalIntegral.integral_add_adjacent_intervals hB_st hB_tTau).symm
  have hC1split : (∫ u in s..Tau, compKernel μ K Q1 u z z') =
      (∫ u in s..t, compKernel μ K Q1 u z z') +
        ∫ u in t..Tau, compKernel μ K Q1 u z z' :=
    (intervalIntegral.integral_add_adjacent_intervals hC1_st hC1_tTau).symm
  have hCsub : (∫ u in s..t, compKernel μ K Qd u z z') =
      (∫ u in s..t, compKernel μ K Q1 u z z') -
        ∫ u in s..t, compKernel μ K Q2 u z z' := by
    rw [← intervalIntegral.integral_sub hC1_st hC2_st]
    apply intervalIntegral.integral_congr
    intro u hu
    exact compKernel_sub_eq (μ := μ) hCK0 hCQ10 hCQ20 hKcont hQ1cont hQ2cont
      hKb hQ1b hQ2b u z z'
  have dec1 := canonP_eq_bSource_sub_comp hb hΦ hN hTau hs0 hsTau z z'
  have dec2 := canonP_eq_bSource_sub_comp hb hΦ hN htSoft hs0 hst z z'
  rw [dec1, dec2]
  simp only [timeIntegratedKernel]
  rw [hBsplit, hC1split, hCsub]
  ring
