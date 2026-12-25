module

public import RieszChaos.ProofsB.ECSelfZero

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- The pulled-back phase path `r ↦ (Φ 0 r z, Φ 0 r z')` is `C¹` on the soft
interval. -/
lemma contDiffOn_phiBackward_pair
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (z z' : Phase) :
    ContDiffOn ℝ 1 (fun r : ℝ => (D.Φ 0 r z, D.Φ 0 r z')) (softTimeInterval T0) := by
  have hframe := D.frame.contDiffOn_backward
  have h1 : ContDiffOn ℝ 1 (fun r : ℝ => D.Φ 0 r z) (softTimeInterval T0) := by
    have hf : ContDiffOn ℝ 1 (fun r : ℝ => (r, z)) (softTimeInterval T0) :=
      contDiffOn_id.prodMk contDiffOn_const
    have h := hframe.comp hf (fun r hr => ⟨hr, mem_univ _⟩)
    exact h
  have h2 : ContDiffOn ℝ 1 (fun r : ℝ => D.Φ 0 r z') (softTimeInterval T0) := by
    have hf : ContDiffOn ℝ 1 (fun r : ℝ => (r, z')) (softTimeInterval T0) :=
      contDiffOn_id.prodMk contDiffOn_const
    have h := hframe.comp hf (fun r hr => ⟨hr, mem_univ _⟩)
    exact h
  exact h1.prodMk h2

set_option maxHeartbeats 790000 in
/-- Differentiability at every soft time of the physical kernel
`r ↦ Pkernel N r t (Φ 0 r z) (Φ 0 r z')`, for terminal time also in the soft
interval.  (No joint `C¹` assumption in the initial time is needed: the
initial-time derivative is handled by the integral representation and the
phase motion by the phase `C¹` regularity of `Pkernel` at the fixed initial
time.) -/
lemma physicalKernel_hasDerivWithinAt
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {t s : ℝ} (ht : t ∈ softTimeInterval T0) (hs : s ∈ softTimeInterval T0)
    (z z' : Phase) :
    ∃ L : ℝ, HasDerivWithinAt
      (fun r : ℝ => D.ops.Pkernel N r t (D.Φ 0 r z) (D.Φ 0 r z')) L
      (softTimeInterval T0) s := by
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  let α : ℝ → Phase × Phase := fun r => (D.Φ 0 r z, D.Φ 0 r z')
  have hα_cd : ContDiffOn ℝ 1 α (softTimeInterval T0) :=
    contDiffOn_phiBackward_pair D z z'
  have hα_deriv : HasFDerivWithinAt α (fderivWithin ℝ α (softTimeInterval T0) s)
      (softTimeInterval T0) s :=
    (hα_cd.differentiableOn one_ne_zero s hs).hasFDerivWithinAt
  have hα_cont : ContinuousWithinAt α (softTimeInterval T0) s :=
    hα_cd.continuousOn.continuousWithinAt hs
  -- the phase motion part: `r ↦ Pkernel N s t (α r)`
  have hPcd : ContDiff ℝ 1 (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) :=
    D.ops.Pkernel_phase_contDiff N s hs t ht
  obtain ⟨L2, hL2⟩ : ∃ L2 : (Phase × Phase) →L[ℝ] ℝ,
      HasFDerivAt (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) L2 (α s) :=
    ⟨fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) (α s),
      (hPcd.differentiable one_ne_zero (α s)).hasFDerivAt⟩
  have h2_comp : HasFDerivWithinAt
      (fun r : ℝ => D.ops.Pkernel N s t (α r).1 (α r).2)
      (L2.comp (fderivWithin ℝ α (softTimeInterval T0) s)) (softTimeInterval T0) s := by
    have h := hL2.comp_hasFDerivWithinAt (x := s) (s := softTimeInterval T0) hα_deriv
    have hfun : (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) ∘ α =
        fun r : ℝ => D.ops.Pkernel N s t (α r).1 (α r).2 := by rfl
    rw [hfun] at h
    exact h
  have h2 : HasDerivWithinAt
      (fun r : ℝ => D.ops.Pkernel N s t (α r).1 (α r).2)
      ((L2.comp (fderivWithin ℝ α (softTimeInterval T0) s)) 1)
      (softTimeInterval T0) s :=
    h2_comp.hasDerivWithinAt
  -- the initial-time part via the integral representation
  have hLcont : ContinuousWithinAt
      (fun p : ℝ × ℝ => ecPkernelDeriv D hN t p.2 (α p.1).1 (α p.1).2)
      (softTimeInterval T0 ×ˢ softTimeInterval T0) (s, s) := by
    have hjoint := continuousOn_ecPkernelDeriv D hN
    let Gp : ℝ × ℝ → (ℝ × ℝ) × (Phase × Phase) := fun p => ((t, p.2), α p.1)
    have hGp : ContinuousWithinAt Gp (softTimeInterval T0 ×ˢ softTimeInterval T0) (s, s) := by
      have h1 : ContinuousWithinAt (fun p : ℝ × ℝ => p.2)
          (softTimeInterval T0 ×ˢ softTimeInterval T0) (s, s) :=
        continuous_snd.continuousWithinAt
      have h2 : ContinuousWithinAt (fun p : ℝ × ℝ => α p.1)
          (softTimeInterval T0 ×ˢ softTimeInterval T0) (s, s) := by
        have hmapα : MapsTo (fun p : ℝ × ℝ => p.1)
            (softTimeInterval T0 ×ˢ softTimeInterval T0) (softTimeInterval T0) :=
          fun p hp => hp.1
        exact (hα_cd.continuousOn.comp continuous_fst.continuousOn hmapα).continuousWithinAt
          ⟨hs, hs⟩
      have ha : ContinuousWithinAt (fun p : ℝ × ℝ => (t, p.2))
          (softTimeInterval T0 ×ˢ softTimeInterval T0) (s, s) :=
        continuousWithinAt_const.prodMk h1
      exact ha.prodMk h2
    have hmem : ((t, s), α s) ∈ ((softTimeInterval T0 ×ˢ softTimeInterval T0) ×ˢ
        (Set.univ : Set (Phase × Phase))) := ⟨⟨ht, hs⟩, mem_univ _⟩
    have hc := hjoint.continuousWithinAt hmem
    have hcomp := ContinuousWithinAt.comp (f := Gp) (x := (s, s)) hc hGp
      (fun p hp => ⟨⟨ht, hp.2⟩, mem_univ _⟩)
    have hfun : ((fun q : (ℝ × ℝ) × (Phase × Phase) =>
        ecPkernelDeriv D hN q.1.1 q.1.2 q.2.1 q.2.2) ∘
        fun p : ℝ × ℝ => ((t, p.2), α p.1)) =
        fun p : ℝ × ℝ => ecPkernelDeriv D hN t p.2 (α p.1).1 (α p.1).2 := by
      rfl
    rw [hfun] at hcomp
    exact hcomp
  -- the difference `Pkernel N r t (α r) - Pkernel N s t (α r)` has the wanted derivative
  have hB1 : HasDerivWithinAt
      (fun r : ℝ => D.ops.Pkernel N r t (α r).1 (α r).2 -
        D.ops.Pkernel N s t (α r).1 (α r).2)
      (ecPkernelDeriv D hN t s (α s).1 (α s).2) (softTimeInterval T0) s := by
    have hB1_eq : ∀ r ∈ softTimeInterval T0,
        D.ops.Pkernel N r t (α r).1 (α r).2 - D.ops.Pkernel N s t (α r).1 (α r).2 =
          ∫ u in s..r, ecPkernelDeriv D hN t u (α r).1 (α r).2 := by
      intro r hr
      exact ecPkernel_sub_eq_integral D hN hs ht hr (α r).1 (α r).2
    rw [hasDerivWithinAt_iff_isLittleO]
    refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
    let Ldiag := ecPkernelDeriv D hN t s (α s).1 (α s).2
    obtain ⟨δL, hδL, hLbound⟩ := Metric.continuousWithinAt_iff.1 hLcont c hc
    have hcontα_at : ContinuousWithinAt α (softTimeInterval T0) s := hα_cont
    -- neighbourhood δε of s in softTimeInterval T0 where both r and intermediate u are close
    have hmem : ∃ ε > 0, Metric.ball s ε ∩ softTimeInterval T0 ⊆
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
      rw [show (D.ops.Pkernel N r t (α r).1 (α r).2 -
            D.ops.Pkernel N s t (α r).1 (α r).2) =
          ∫ u in s..r, ecPkernelDeriv D hN t u (α r).1 (α r).2 from hB1_eq r hr]
      rw [sub_self, sub_zero]
      have hsub_int : ∀ u ∈ Set.uIoc s r, u ∈ softTimeInterval T0 ∧ |u - s| < δL := by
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
              (Set.uIcc s r) := by
            refine ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
          have hcomp := hjoint.comp hmap ?_
          · have hfun : ((fun q : (ℝ × ℝ) × (Phase × Phase) =>
                ecPkernelDeriv D hN q.1.1 q.1.2 q.2.1 q.2.2) ∘
                fun u : ℝ => (((t, u), α r) : (ℝ × ℝ) × (Phase × Phase))) =
                fun u : ℝ => ecPkernelDeriv D hN t u (α r).1 (α r).2 := by
              rfl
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
        have hpS : (r, u) ∈ softTimeInterval T0 ×ˢ softTimeInterval T0 := ⟨hr, hmemu.1⟩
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
  -- combine: F(r) = B1(r) + (Pkernel N s t (α r))
  have hsum := hB1.add h2
  refine ⟨ecPkernelDeriv D hN t s (α s).1 (α s).2 +
      (L2.comp (fderivWithin ℝ α (softTimeInterval T0) s)) 1, ?_⟩
  refine hsum.congr ?_ ?_
  · intro r hr
    simp only [Pi.add_apply, α]
    ring
  · simp only [Pi.add_apply, α]
    ring

end RieszChaos.ProofsB
