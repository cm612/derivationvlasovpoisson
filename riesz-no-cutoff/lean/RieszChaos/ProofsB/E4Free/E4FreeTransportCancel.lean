module

public import RieszChaos.ProofsB.E4Free.E4FreeCompIdentity
public import RieszChaos.ProofsB.E4Inc.E4IncPhysDefs
public import RieszChaos.ProofsB.E4Inc.E4QuadBlock
public import RieszChaos.ProofsB.E4Inc.E4IncPhysicalKernelFacts
public import RieszChaos.ProofsB.E4Inc.E4IncIncrementDecompBase
public import RieszChaos.ProofsB.ECSelfZero
public import RieszChaos.ProofsB.M2TruncatedQuadraticPiece
public import RieszChaos.ProofsB.E4Free.E4FreeTransportCancelA

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- Derivative in the initial time of the physical kernel, expressed with the
canonical initial-time derivative plus the canonical phase Fréchet
derivative in the direction of the moving backward characteristic. -/
lemma hasDerivWithinAt_physKernel_e4
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {t s : ℝ} (ht : t ∈ softTimeInterval T0) (hs : s ∈ softTimeInterval T0)
    (z z' : Phase) :
    HasDerivWithinAt (fun r : ℝ => exactCoulombPhysicalKernel D N t r z z')
      (ecPkernelDeriv D hN t s (D.Φ 0 s z) (D.Φ 0 s z') +
        fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2)
          (D.Φ 0 s z, D.Φ 0 s z')
          (fderivWithin ℝ (fun r : ℝ => D.Φ 0 r z) (softTimeInterval T0) s 1,
           fderivWithin ℝ (fun r : ℝ => D.Φ 0 r z') (softTimeInterval T0) s 1))
      (softTimeInterval T0) s := by
  let S : Set ℝ := softTimeInterval T0
  let α : ℝ → Phase × Phase := fun r => (D.Φ 0 r z, D.Φ 0 r z')
  have hT0 : 0 < T0 := D.base.hT0
  have hΦc := D.frame.contDiffOn_backward
  have hcont_z : ContinuousOn (fun r : ℝ => D.Φ 0 r z) S :=
    hΦc.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      (fun r hr => ⟨hr, mem_univ _⟩)
  have hcont_z' : ContinuousOn (fun r : ℝ => D.Φ 0 r z') S :=
    hΦc.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      (fun r hr => ⟨hr, mem_univ _⟩)
  have hα_contOn : ContinuousOn α S := hcont_z.prodMk hcont_z'
  have hα_cont : ContinuousWithinAt α S s := hα_contOn.continuousWithinAt hs
  -- derivative of `α` at `s`
  have hα_deriv : HasDerivWithinAt α
      (fderivWithin ℝ (fun r : ℝ => D.Φ 0 r z) S s 1,
       fderivWithin ℝ (fun r : ℝ => D.Φ 0 r z') S s 1) S s := by
    have h1 : HasDerivWithinAt (fun r : ℝ => D.Φ 0 r z)
        (fderivWithin ℝ (fun r : ℝ => D.Φ 0 r z) S s 1) S s := by
      have hcd : ContDiffOn ℝ 1 (fun r : ℝ => D.Φ 0 r z) S :=
        hΦc.comp (contDiffOn_id.prodMk contDiffOn_const)
          (fun r hr => ⟨hr, mem_univ _⟩)
      exact ((hcd.differentiableOn one_ne_zero) s hs).hasFDerivWithinAt.hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun r : ℝ => D.Φ 0 r z')
        (fderivWithin ℝ (fun r : ℝ => D.Φ 0 r z') S s 1) S s := by
      have hcd : ContDiffOn ℝ 1 (fun r : ℝ => D.Φ 0 r z') S :=
        hΦc.comp (contDiffOn_id.prodMk contDiffOn_const)
          (fun r hr => ⟨hr, mem_univ _⟩)
      exact ((hcd.differentiableOn one_ne_zero) s hs).hasFDerivWithinAt.hasDerivWithinAt
    exact h1.prodMk h2
  -- joint continuity of the derivative at `(t,s,α s)`
  let Gp : ℝ × ℝ → (ℝ × ℝ) × (Phase × Phase) := fun p => ((t, p.2), α p.1)
  have hGp : ContinuousWithinAt Gp (S ×ˢ S) (s, s) := by
    have h1 : ContinuousWithinAt (fun p : ℝ × ℝ => p.2) (S ×ˢ S) (s, s) :=
      continuous_snd.continuousWithinAt
    have hmap01 : Set.MapsTo (fun p : ℝ × ℝ => p.1) (S ×ˢ S) S :=
      fun p hp => hp.1
    have h2' : ContinuousWithinAt (α ∘ fun p : ℝ × ℝ => p.1) (S ×ˢ S) (s, s) :=
      hα_cont.comp (f := fun p : ℝ × ℝ => p.1)
        (continuous_fst.continuousWithinAt (x := (s, s))) hmap01
    have h2 : ContinuousWithinAt (fun p : ℝ × ℝ => α p.1) (S ×ˢ S) (s, s) := by
      simpa [Function.comp_def] using h2'
    exact (continuousWithinAt_const.prodMk h1).prodMk h2
  have hLcont : ContinuousWithinAt
      (fun p : ℝ × ℝ => ecPkernelDeriv D hN t p.2 (α p.1).1 (α p.1).2)
      (S ×ˢ S) (s, s) := by
    have hjoint := continuousOn_ecPkernelDeriv D hN
    have hmem : ((t, s), α s) ∈ ((softTimeInterval T0 ×ˢ softTimeInterval T0) ×ˢ
        (Set.univ : Set (Phase × Phase))) := ⟨⟨ht, hs⟩, mem_univ _⟩
    have hc := hjoint.continuousWithinAt hmem
    have hcomp := ContinuousWithinAt.comp (f := Gp) (x := (s, s)) hc hGp
      (fun p hp => ⟨⟨ht, hp.2⟩, mem_univ _⟩)
    have hfun : ((fun q : (ℝ × ℝ) × (Phase × Phase) =>
        ecPkernelDeriv D hN q.1.1 q.1.2 q.2.1 q.2.2) ∘ Gp) =
        fun p : ℝ × ℝ => ecPkernelDeriv D hN t p.2 (α p.1).1 (α p.1).2 := by
      rfl
    rw [hfun] at hcomp
    exact hcomp
  -- the moving-frame difference of `Pkernel` has derivative `ecPkernelDeriv`
  have hB1 : HasDerivWithinAt
      (fun r : ℝ => D.ops.Pkernel N r t (α r).1 (α r).2 -
        D.ops.Pkernel N s t (α r).1 (α r).2)
      (ecPkernelDeriv D hN t s (α s).1 (α s).2) S s := by
    have hB1_eq : ∀ r ∈ S,
        D.ops.Pkernel N r t (α r).1 (α r).2 -
            D.ops.Pkernel N s t (α r).1 (α r).2 =
          ∫ u in s..r, ecPkernelDeriv D hN t u (α r).1 (α r).2 := by
      intro r hr
      exact ecPkernel_sub_eq_integral D hN hs ht hr (α r).1 (α r).2
    rw [hasDerivWithinAt_iff_isLittleO]
    refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
    let Ldiag := ecPkernelDeriv D hN t s (α s).1 (α s).2
    obtain ⟨δL, hδL, hLbound⟩ := Metric.continuousWithinAt_iff.1 hLcont c hc
    have hmem : ∃ ε > 0, Metric.ball s ε ∩ S ⊆
        {r : ℝ | ‖(D.ops.Pkernel N r t (α r).1 (α r).2 -
            D.ops.Pkernel N s t (α r).1 (α r).2) -
            (D.ops.Pkernel N s t (α s).1 (α s).2 -
              D.ops.Pkernel N s t (α s).1 (α s).2) -
            (r - s) • Ldiag‖ ≤ c * ‖r - s‖} := by
      refine ⟨δL, hδL, ?_⟩
      rintro r ⟨hrball, hr⟩
      rw [Metric.mem_ball, Real.dist_eq] at hrball
      change ‖(D.ops.Pkernel N r t (α r).1 (α r).2 -
          D.ops.Pkernel N s t (α r).1 (α r).2) -
          (D.ops.Pkernel N s t (α s).1 (α s).2 -
            D.ops.Pkernel N s t (α s).1 (α s).2) - (r - s) • Ldiag‖ ≤ c * ‖r - s‖
      rw [show D.ops.Pkernel N r t (α r).1 (α r).2 -
            D.ops.Pkernel N s t (α r).1 (α r).2 =
          ∫ u in s..r, ecPkernelDeriv D hN t u (α r).1 (α r).2 from hB1_eq r hr]
      rw [sub_self, sub_zero]
      have hsub_int : ∀ u ∈ Set.uIoc s r, u ∈ S ∧ |u - s| < δL := by
        intro u hu
        have huIcc : u ∈ Set.uIcc s r := Set.uIoc_subset_uIcc hu
        rcases le_total s r with hsr | hsr
        · rw [Set.uIcc_of_le hsr] at huIcc
          refine ⟨⟨le_trans hs.1 huIcc.1, le_trans huIcc.2 hr.2⟩, ?_⟩
          have : |u - s| ≤ |r - s| := by
            rw [abs_of_nonneg (by linarith [huIcc.1]), abs_of_nonneg (by linarith)]
            linarith [huIcc.2]
          linarith
        · rw [Set.uIcc_of_ge hsr] at huIcc
          refine ⟨⟨le_trans hr.1 huIcc.1, le_trans huIcc.2 hs.2⟩, ?_⟩
          have : |u - s| ≤ |r - s| := by
            rw [abs_of_nonpos (by linarith [huIcc.2]), abs_of_nonpos (by linarith)]
            linarith [huIcc.1]
          linarith
      have hLint : IntervalIntegrable (fun u : ℝ => ecPkernelDeriv D hN t u (α r).1 (α r).2)
          volume s r := by
        have hcont : ContinuousOn (fun u : ℝ => ecPkernelDeriv D hN t u (α r).1 (α r).2)
            (Set.uIcc s r) := by
          have hjoint := continuousOn_ecPkernelDeriv D hN
          have hmap : ContinuousOn (fun u : ℝ => (((t, u), α r) : (ℝ × ℝ) × (Phase × Phase)))
              (Set.uIcc s r) :=
            ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
          have hcomp := hjoint.comp hmap ?_
          · have hfun : ((fun q : (ℝ × ℝ) × (Phase × Phase) =>
                ecPkernelDeriv D hN q.1.1 q.1.2 q.2.1 q.2.2) ∘
                fun u : ℝ => (((t, u), α r) : (ℝ × ℝ) × (Phase × Phase))) =
                fun u : ℝ => ecPkernelDeriv D hN t u (α r).1 (α r).2 := by rfl
            rw [hfun] at hcomp
            exact hcomp
          · intro u hu
            rcases le_total s r with hsr | hsr
            · rw [Set.uIcc_of_le hsr] at hu
              exact ⟨⟨ht, ⟨le_trans hs.1 hu.1, le_trans hu.2 hr.2⟩⟩, mem_univ _⟩
            · rw [Set.uIcc_of_ge hsr] at hu
              exact ⟨⟨ht, ⟨le_trans hr.1 hu.1, le_trans hu.2 hs.2⟩⟩, mem_univ _⟩
        exact hcont.intervalIntegrable
      have hcint : IntervalIntegrable (fun _ : ℝ => Ldiag) volume s r := intervalIntegrable_const
      have hbound_u : ∀ u ∈ Set.uIoc s r,
          ‖ecPkernelDeriv D hN t u (α r).1 (α r).2 - Ldiag‖ ≤ c := by
        intro u hu
        have hmemu := hsub_int u hu
        have hpS : (r, u) ∈ S ×ˢ S := ⟨hr, hmemu.1⟩
        have hdist : dist (r, u) (s, s) < δL := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
          exact ⟨by linarith [abs_lt.1 hrball], by linarith [abs_lt.1 hmemu.2]⟩
        have hclose := hLbound hpS hdist
        rw [Real.dist_eq] at hclose
        exact le_of_lt hclose
      have hconst_int : (r - s) • Ldiag = ∫ u in s..r, Ldiag := by
        rw [intervalIntegral.integral_const]
      rw [hconst_int]
      have heq_int : (∫ u in s..r, ecPkernelDeriv D hN t u (α r).1 (α r).2) -
          (∫ u in s..r, Ldiag) =
          ∫ u in s..r, (ecPkernelDeriv D hN t u (α r).1 (α r).2 - Ldiag) := by
        rw [intervalIntegral.integral_sub hLint hcint]
      rw [heq_int]
      calc ‖∫ u in s..r, (ecPkernelDeriv D hN t u (α r).1 (α r).2 - Ldiag)‖
          ≤ c * |r - s| := intervalIntegral.norm_integral_le_of_norm_le_const hbound_u
        _ = c * ‖r - s‖ := by rw [Real.norm_eq_abs]
    exact Filter.mem_of_superset (Metric.mem_nhdsWithin_iff.2 hmem) (fun r hr => hr)
  -- derivative of the fixed-`s` kernel along `α`
  have hPderiv : HasFDerivAt (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2)
      (fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2)
        (α s)) (α s) :=
    ((D.ops.Pkernel_phase_contDiff N s hs t ht).differentiable one_ne_zero (α s)).hasFDerivAt
  have hmapsα : MapsTo α S (Set.univ : Set (Phase × Phase)) := fun r _ => mem_univ _
  have h2 : HasDerivWithinAt (fun r : ℝ => D.ops.Pkernel N s t (α r).1 (α r).2)
      (fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) (α s)
        (fderivWithin ℝ (fun r : ℝ => D.Φ 0 r z) S s 1,
         fderivWithin ℝ (fun r : ℝ => D.Φ 0 r z') S s 1)) S s := by
    have h := hPderiv.hasFDerivWithinAt.comp_hasDerivWithinAt s hα_deriv hmapsα
    simpa only [Function.comp_def, α] using h
  have hsum := hB1.add h2
  refine (hsum.congr ?_ ?_).congr_deriv ?_
  · intro r hr
    simp only [Pi.add_apply, α, exactCoulombPhysicalKernel]
    ring
  · simp only [Pi.add_apply, α, exactCoulombPhysicalKernel]
    ring
  · simp only [α, S]

end RieszChaos.ProofsB.E4Inc

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- The physical symmetrised composition kernel equals the difference of
the canonical initial-time derivatives, evaluated at the backward
characteristics. -/
lemma physIncCompKernel_eq_deriv_sub
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) (z z' : Phase) :
    physIncCompKernel D N s t t' (softCutoffScale σ N) z z' =
      ecPkernelDeriv D hN t' s (D.Φ 0 s z) (D.Φ 0 s z') -
        ecPkernelDeriv D hN t s (D.Φ 0 s z) (D.Φ 0 s z') := by
  rw [physIncCompKernel_eq_canon D hN hs ht ht' z z']
  exact (ecPkernelDeriv_sub_eq_comp D hN hs ht ht'
    (D.Φ 0 s z) (D.Φ 0 s z')).symm

/-- The phase derivative of the pair map `p ↦ (Φ_{0,s} p₁, Φ_{0,s} p₂)`. -/
lemma fderiv_phiPair_e4
    (D : ExactCoulombSetup σ T0 χ f) {s : ℝ} (hs : s ∈ softTimeInterval T0)
    (z z' : Phase) (c c' : Phase) :
    fderiv ℝ (fun p : Phase × Phase => (D.Φ 0 s p.1, D.Φ 0 s p.2)) (z, z') (c, c') =
      (fderiv ℝ (fun x : Phase => D.Φ 0 s x) z c,
       fderiv ℝ (fun x : Phase => D.Φ 0 s x) z' c') := by
  have hcd : ContDiff ℝ 1 (fun x : Phase => D.Φ 0 s x) := by
    have hf : ContDiffOn ℝ 1 (fun p : Phase => (s, p)) (Set.univ : Set Phase) :=
      contDiffOn_const.prodMk contDiffOn_id
    have h := D.frame.contDiffOn_backward.comp hf (fun p _ => ⟨hs, mem_univ p⟩)
    exact contDiffOn_univ.mp h
  have hd : DifferentiableAt ℝ (fun x : Phase => D.Φ 0 s x) z :=
    hcd.differentiable one_ne_zero z
  have hd' : DifferentiableAt ℝ (fun x : Phase => D.Φ 0 s x) z' :=
    hcd.differentiable one_ne_zero z'
  have h1 : HasFDerivAt (fun p : Phase × Phase => D.Φ 0 s p.1)
      ((fderiv ℝ (fun x : Phase => D.Φ 0 s x) z).comp
        (ContinuousLinearMap.fst ℝ Phase Phase)) (z, z') := by
    have hs1 : HasFDerivAt (fun p : Phase × Phase => p.1)
        (ContinuousLinearMap.fst ℝ Phase Phase) (z, z') := hasFDerivAt_fst
    exact hd.hasFDerivAt.comp (z, z') hs1
  have h2 : HasFDerivAt (fun p : Phase × Phase => D.Φ 0 s p.2)
      ((fderiv ℝ (fun x : Phase => D.Φ 0 s x) z').comp
        (ContinuousLinearMap.snd ℝ Phase Phase)) (z, z') := by
    have hs2 : HasFDerivAt (fun p : Phase × Phase => p.2)
        (ContinuousLinearMap.snd ℝ Phase Phase) (z, z') := hasFDerivAt_snd
    exact hd'.hasFDerivAt.comp (z, z') hs2
  have hpair := h1.prodMk h2
  rw [hpair.fderiv]
  simp [ContinuousLinearMap.prod_apply]

end RieszChaos.ProofsB.E4Inc

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- Smoothness of a backward characteristic slice in the phase variable. -/
lemma contDiff_phiBackward_slice_e4
    (D : ExactCoulombSetup σ T0 χ f) {s : ℝ} (hs : s ∈ softTimeInterval T0) :
    ContDiff ℝ 1 (fun x : Phase => D.Φ 0 s x) := by
  have hf : ContDiffOn ℝ 1 (fun p : Phase => (s, p)) (Set.univ : Set Phase) :=
    contDiffOn_const.prodMk contDiffOn_id
  have h := D.frame.contDiffOn_backward.comp hf (fun p _ => ⟨hs, mem_univ p⟩)
  exact contDiffOn_univ.mp h

/-- Chain rule for the Fréchet derivative of the physical increment kernel
in terms of the canonical difference kernel. -/
lemma fderiv_physIncrementKernel_apply_e4
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) (z z' : Phase) (c c' : Phase) :
    fderiv ℝ (fun p : Phase × Phase => physIncrementKernel D N s t t' p.1 p.2)
        (z, z') (c, c') =
      fderiv ℝ (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2)
        (D.Φ 0 s z, D.Φ 0 s z')
        (fderiv ℝ (fun x : Phase => D.Φ 0 s x) z c,
         fderiv ℝ (fun x : Phase => D.Φ 0 s x) z' c') := by
  have hP1 : ContDiff ℝ 1 (fun p : Phase × Phase => D.ops.Pkernel N s t' p.1 p.2) :=
    D.ops.Pkernel_phase_contDiff N s hs t' ht'
  have hP2 : ContDiff ℝ 1 (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) :=
    D.ops.Pkernel_phase_contDiff N s hs t ht
  have hQcd : ContDiff ℝ 1 (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2) := by
    have h := hP1.sub hP2
    simpa [qKernelD, Pi.sub_apply] using h
  have hφcd := contDiff_phiBackward_slice_e4 D hs
  let H : Phase × Phase → Phase × Phase := fun p => (D.Φ 0 s p.1, D.Φ 0 s p.2)
  have hHcd : ContDiff ℝ 1 H :=
    (hφcd.comp contDiff_fst).prodMk (hφcd.comp contDiff_snd)
  have hHd : DifferentiableAt ℝ H (z, z') := hHcd.differentiable one_ne_zero (z, z')
  have hQd : DifferentiableAt ℝ (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2)
      (H (z, z')) := hQcd.differentiable one_ne_zero _
  have hcomp := fderiv_comp (𝕜 := ℝ) (f := H)
    (g := fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2) (x := (z, z')) hQd hHd
  have hfun : (fun p : Phase × Phase => physIncrementKernel D N s t t' p.1 p.2) =
      (fun p : Phase × Phase => qKernelD D N s t t' p.1 p.2) ∘ H := by
    funext p; rfl
  rw [hfun, hcomp, ContinuousLinearMap.comp_apply, fderiv_phiPair_e4 D hs z z' c c']

end RieszChaos.ProofsB.E4Inc
