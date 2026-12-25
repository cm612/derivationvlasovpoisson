module

public import RieszChaos.ProofsB.E3Grad.SG22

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
lemma canonP_eq_bSource_sub_comp (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {N : ℕ} (hN : 1 ≤ N)
    {Tau : ℝ} (hTau : Tau ∈ softTimeInterval T0)
    {r : ℝ} (hr0 : 0 ≤ r) (hrTau : r ≤ Tau) :
    ∀ z z' : Phase,
      m6CanonP hb hΦ N r Tau z z' =
        (∫ v in r..Tau, SoftGrad.bSourceKernel χ (softCutoffScale σ N) f Φ v z z') -
        timeIntegratedKernel (compKernel (vlasovMeasure f 0)
          (fun u z z' => Kglob T0 χ (softCutoffScale σ N) f Φ u z z')
          (fun u z z' => Pglob hb hΦ N Tau u z z')) r Tau z z' := by
  classical
  set d : ℝ := softCutoffScale σ N with hddef
  set μ : Measure Phase := vlasovMeasure f 0 with hμdef
  have hd0 : 0 < d := softCutoffScale_pos (σ := σ) (by omega)
  have hprob : IsProbabilityMeasure μ :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hb.limiting hb.hT0
  have hrSoft : r ∈ softTimeInterval T0 :=
    ⟨hr0, le_trans hrTau hTau.2⟩
  set Kact : ℝ → Phase → Phase → ℝ := fun u z z' =>
    regularisedPulledBackKernel 2 χ d f Φ u z z' with hKactdef
  set Pact : ℝ → Phase → Phase → ℝ := fun u z z' =>
    m6CanonP hb hΦ N u Tau z z' with hPactdef
  set Kfam : ℝ → Phase → Phase → ℝ := fun u z z' =>
    Kglob T0 χ d f Φ u z z' with hKfamdef
  set Pfam : ℝ → Phase → Phase → ℝ := fun u z z' =>
    Pglob hb hΦ N Tau u z z' with hPfamdef
  obtain ⟨CK, hCK0, hKb⟩ := Kglob_bound hb hΦ hN
  obtain ⟨CP, hCP0, hCP⟩ := SoftGrad.canonP_uniform_bound hb hΦ
  let CQ : ℝ := CP / d
  have hCQ0 : 0 ≤ CQ := by dsimp [CQ]; positivity
  have hKb_soft : ∀ u ∈ softTimeInterval T0, ∀ z z', |Kact u z z'| ≤ CK := by
    intro u hu z z'
    have h := hKb u z z'
    have heq : Kact u z z' = Kglob T0 χ d f Φ u z z' := by
      dsimp [Kact, Kfam]
      exact (Kglob_eq_on_soft hb hu z z').symm
    rwa [heq]
  have hPa_global : ∀ u z z', |Pfam u z z'| ≤ CQ := by
    intro u z z'
    dsimp [Pfam, Pglob, CQ, d]
    exact hCP N hN (kpProj 0 T0 u)
      ⟨(kpProj_mem hb.hT0.le u).1, (kpProj_mem hb.hT0.le u).2⟩ Tau hTau z z'
  have hPa_soft : ∀ u ∈ softTimeInterval T0, ∀ z z', |Pact u z z'| ≤ CQ := by
    intro u hu z z'
    dsimp [Pact, CQ, d]
    exact hCP N hN u hu Tau hTau z z'
  have hKcontOn : ContinuousOn (fun q : ℝ × (Phase × Phase) =>
      Kact q.1 q.2.1 q.2.2) (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
    regPulled_continuousOn_joint (T0 := T0) (f := f) (Φ := Φ)
      hb.limiting (m6_frameFields hΦ) hb.hT0 hb.cutoff (R := d) hd0
  have hPcont_fixed : Continuous (fun q : ℝ × (Phase × Phase) =>
      Pact q.1 q.2.1 q.2.2) := by
    have h := SoftGrad.m6CanonP_continuous_fixed_t hb hΦ hN Tau
    simpa [Pact] using h
  -- interval integrability of the two composition kernels in the first slot
  have hKbound_soft : ∀ u ∈ softTimeInterval T0, ∀ z z', |Kact u z z'| ≤ CK := hKb_soft
  have hPbound_soft : ∀ u ∈ softTimeInterval T0, ∀ z z', |Pact u z z'| ≤ CQ := hPa_soft
  have hcomp_fun_eq : ∀ u ∈ Set.uIcc r Tau, ∀ z z',
      compKernel μ Kfam Pfam u z z' =
        SoftGrad.adjCompKernel μ Kact Pact u z z' +
        SoftGrad.rightCompKernel μ Kact Pact u z z' := by
    intro u hu z z'
    have huSoft : u ∈ softTimeInterval T0 := by
      rw [Set.uIcc_of_le hrTau] at hu
      exact ⟨le_trans hr0 hu.1, le_trans hu.2 hTau.2⟩
    have hKfun_eq : Kfam u = Kact u := by
      funext w x
      dsimp [Kfam, Kact]
      exact Kglob_eq_on_soft hb huSoft w x
    have hPfun_eq : Pfam u = Pact u := by
      funext w x
      dsimp [Pfam, Pact]
      exact Pglob_eq_on_soft hb hΦ huSoft w x
    simp only [compKernel, SoftGrad.adjCompKernel, SoftGrad.rightCompKernel, hKfun_eq, hPfun_eq]
  have hcomp_contOn : ContinuousOn (fun q : ℝ × (Phase × Phase) =>
      compKernel μ Kfam Pfam q.1 q.2.1 q.2.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) := by
    have hKglobal := Kglob_continuous (T0 := T0) (χ := χ) (d := d) (f := f) (Φ := Φ) hb hΦ hd0
    have hPglobal := Pglob_continuous hb hΦ hN Tau
    have hcont := compKernel_continuous (μ := μ) hKglobal hPglobal hCK0 hCQ0 hKb hPa_global
    exact hcont.continuousOn
  -- build the integral of the sum equals sum of integrals for each z,z'
  have hCr_eq : ∀ z z' : Phase,
      timeIntegratedKernel (compKernel μ Kfam Pfam) r Tau z z' =
        (∫ u in r..Tau, SoftGrad.adjCompKernel μ Kact Pact u z z') +
        (∫ u in r..Tau, SoftGrad.rightCompKernel μ Kact Pact u z z') := by
    intro z z'
    have hsub : Set.Icc r Tau ⊆ softTimeInterval T0 := fun u hu =>
      ⟨le_trans hr0 hu.1, le_trans hu.2 hTau.2⟩
    have hAdjContOn := SoftGrad.adjCompKernel_continuousOn (μ := μ)
      (S := softTimeInterval T0) hCK0 hCQ0 hKcontOn hPcont_fixed.continuousOn
      hKb_soft hPa_soft
    have hRightContOn := SoftGrad.rightCompKernel_continuousOn (μ := μ)
      (S := softTimeInterval T0) hCK0 hCQ0 hKcontOn hPcont_fixed.continuousOn
      hKb_soft hPa_soft
    let m : ℝ → ℝ × (Phase × Phase) := fun u => (u, (z, z'))
    have hm : Continuous m := by
      have h1 : Continuous (fun u : ℝ => u) := continuous_id
      exact h1.prodMk continuous_const
    have hmap : Set.MapsTo m (Set.Icc r Tau)
        (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
      fun u hu => ⟨hsub hu, mem_univ _⟩
    have hAdjInt : IntervalIntegrable
        (fun u => SoftGrad.adjCompKernel μ Kact Pact u z z') volume r Tau := by
      have hfun : (fun u : ℝ => SoftGrad.adjCompKernel μ Kact Pact u z z') =
          (fun q : ℝ × (Phase × Phase) =>
            SoftGrad.adjCompKernel μ Kact Pact q.1 q.2.1 q.2.2) ∘ m := by
        funext u; rfl
      have hc : ContinuousOn (fun u : ℝ =>
          SoftGrad.adjCompKernel μ Kact Pact u z z') (Set.Icc r Tau) := by
        rw [hfun]
        exact hAdjContOn.comp hm.continuousOn hmap
      have hc' : ContinuousOn (fun u : ℝ =>
          SoftGrad.adjCompKernel μ Kact Pact u z z') (Set.uIcc r Tau) := by
        rwa [Set.uIcc_of_le hrTau]
      exact hc'.intervalIntegrable
    have hRightInt : IntervalIntegrable
        (fun u => SoftGrad.rightCompKernel μ Kact Pact u z z') volume r Tau := by
      have hfun : (fun u : ℝ => SoftGrad.rightCompKernel μ Kact Pact u z z') =
          (fun q : ℝ × (Phase × Phase) =>
            SoftGrad.rightCompKernel μ Kact Pact q.1 q.2.1 q.2.2) ∘ m := by
        funext u; rfl
      have hc : ContinuousOn (fun u : ℝ =>
          SoftGrad.rightCompKernel μ Kact Pact u z z') (Set.Icc r Tau) := by
        rw [hfun]
        exact hRightContOn.comp hm.continuousOn hmap
      have hc' : ContinuousOn (fun u : ℝ =>
          SoftGrad.rightCompKernel μ Kact Pact u z z') (Set.uIcc r Tau) := by
        rwa [Set.uIcc_of_le hrTau]
      exact hc'.intervalIntegrable
    change (∫ u in r..Tau, compKernel μ Kfam Pfam u z z') =
      (∫ u in r..Tau, SoftGrad.adjCompKernel μ Kact Pact u z z') +
      (∫ u in r..Tau, SoftGrad.rightCompKernel μ Kact Pact u z z')
    rw [intervalIntegral.integral_congr (fun u hu => hcomp_fun_eq u hu z z')]
    exact intervalIntegral.integral_add hAdjInt hRightInt
  intro z z'
  have hvol := SoftGrad.m6CanonP_volterra_decomp hb hΦ hN hrSoft hTau hrTau z z'
  rw [hvol, hCr_eq z z']
  dsimp only [d, μ, Kact, Pact]
  rw [sub_sub]
  unfold SoftGrad.canonK
  rfl
