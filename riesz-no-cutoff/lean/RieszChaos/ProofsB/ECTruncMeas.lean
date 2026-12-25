module

public import RieszChaos.ProofsB.ECSoftDeriv
public import RieszChaos.ProofsB.M2TruncatedQuadraticPiece

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- Measurability in the configuration of the physical kernel at fixed soft
times. -/
lemma measurable_physKernel_coord
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} {t r : ℝ}
    (ht : t ∈ softTimeInterval T0) (hr : r ∈ softTimeInterval T0) (i j : Fin N) :
    Measurable (fun Z : Config N =>
      exactCoulombPhysicalKernel D N t r (Z i) (Z j)) := by
  have hPcont : Continuous (fun p : Phase × Phase =>
      D.ops.Pkernel N r t p.1 p.2) :=
    (D.ops.Pkernel_phase_contDiff N r hr t ht).continuous
  have hΦz : Continuous (fun z : Phase => D.Φ 0 r z) := by
    have h := D.frame.contDiffOn_backward.continuousOn
    have hmap : Continuous (fun z : Phase => ((r, z) : ℝ × Phase)) :=
      continuous_const.prodMk continuous_id
    have hc : ContinuousOn (fun z : Phase => D.Φ 0 r z) (Set.univ : Set Phase) :=
      ContinuousOn.comp (g := fun p : ℝ × Phase => D.Φ 0 p.1 p.2)
        (f := fun z : Phase => ((r, z) : ℝ × Phase))
        (t := softTimeInterval T0 ×ˢ (Set.univ : Set Phase))
        (s := (Set.univ : Set Phase)) h hmap.continuousOn
        (fun z _ => ⟨hr, mem_univ _⟩)
    exact continuousOn_univ.mp hc
  have hpair : Measurable (fun Z : Config N =>
      (D.Φ 0 r (Z i), D.Φ 0 r (Z j))) :=
    ((hΦz.measurable.comp (measurable_pi_apply i)).prodMk
      (hΦz.measurable.comp (measurable_pi_apply j)))
  have h := hPcont.measurable.comp hpair
  simpa [exactCoulombPhysicalKernel, Function.comp_def] using h

set_option maxHeartbeats 400000 in
/-- Measurability in `Z` of `derivWithin` in the initial time of the physical
kernel, for terminal time in the soft interval. -/
lemma measurable_derivWithin_physKernel
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T s : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hsT : s ∈ Set.Icc (0 : ℝ) T) {t : ℝ} (ht : t ∈ softTimeInterval T0)
    (i j : Fin N) :
    Measurable (fun Z : Config N =>
      derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
        (softTimeInterval T) s) := by
  have hT0 : 0 < T0 := D.base.hT0
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hsT.1, hsT.2.trans hT⟩
  have hsubT : softTimeInterval T ⊆ softTimeInterval T0 :=
    fun r hr => ⟨hr.1, hr.2.trans hT⟩
  -- a sequence in `softTimeInterval T` tending to `s` without hitting `s`
  have hseq : ∃ u : ℕ → ℝ, (∀ n, u n ∈ softTimeInterval T) ∧
      Tendsto u atTop (𝓝 s) ∧ ∀ n, u n ≠ s := by
    rcases lt_or_eq_of_le hsT.2 with hlt | heq
    · refine ⟨fun n => s + (T - s) / ((n : ℝ) + 2), ?_, ?_, ?_⟩
      · intro n
        have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hpos : 0 < (T - s) / ((n : ℝ) + 2) := div_pos (by linarith) hn
        have hle : (T - s) / ((n : ℝ) + 2) ≤ T - s := by
          rw [div_le_iff₀ hn]; nlinarith
        exact ⟨by linarith [hsT.1], by linarith⟩
      · have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
          simpa [one_div] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hshift : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have hcomp := h0.comp (Filter.tendsto_add_atTop_nat 1)
          have hfun : (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) =
              fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) := by
            funext n; push_cast; ring_nf
          rw [hfun]
          exact hcomp
        have hstep := (hshift.const_mul (T - s)).const_add s
        have hfun : (fun n : ℕ => s + (T - s) / ((n : ℝ) + 2)) =
            fun n : ℕ => s + (T - s) * (1 / ((n : ℝ) + 2)) := by
          funext n; rw [mul_one_div]
        rw [hfun]
        simpa using hstep
      · intro n
        have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hpos : 0 < (T - s) / ((n : ℝ) + 2) := div_pos (by linarith) hn
        linarith
    · -- s = T and T > 0
      refine ⟨fun n => T - T / ((n : ℝ) + 2), ?_, ?_, ?_⟩
      · intro n
        have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hpos : 0 < T / ((n : ℝ) + 2) := div_pos hTpos hn
        have hle : T / ((n : ℝ) + 2) ≤ T := by
          rw [div_le_iff₀ hn]; nlinarith
        exact ⟨by linarith, by linarith⟩
      · have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
          simpa [one_div] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hshift : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have hcomp := h0.comp (Filter.tendsto_add_atTop_nat 1)
          have hfun : (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) =
              fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) := by
            funext n; push_cast; ring_nf
          rw [hfun]
          exact hcomp
        have hstep := (hshift.const_mul T).const_sub T
        have hfun : (fun n : ℕ => T - T / ((n : ℝ) + 2)) =
            fun n : ℕ => T - T * (1 / ((n : ℝ) + 2)) := by
          funext n; rw [mul_one_div]
        rw [hfun]
        simpa [heq] using hstep
      · intro n
        have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hpos : 0 < T / ((n : ℝ) + 2) := div_pos hTpos hn
        have : T - T / ((n : ℝ) + 2) ≠ T := by
          intro h
          have : T / ((n : ℝ) + 2) = 0 := by linarith
          exact hpos.ne' this
        simpa [heq] using this
  obtain ⟨u, hu_mem, hu_tend, hu_ne⟩ := hseq
  -- pointwise convergence of the difference quotients to `derivWithin`
  have hconv : ∀ Z : Config N,
      Tendsto (fun n : ℕ =>
        slope (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j)) s (u n))
        atTop (𝓝 (derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
          (softTimeInterval T) s)) := by
    intro Z
    obtain ⟨L, hL⟩ := physicalKernel_hasDerivWithinAt D hN ht hsT0 (Z i) (Z j)
    have hLS : HasDerivWithinAt
        (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j)) L
        (softTimeInterval T) s := hL.mono hsubT
    have hUD : UniqueDiffWithinAt ℝ (softTimeInterval T) s :=
      (uniqueDiffOn_Icc hTpos) s hsT
    have hderiv : derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
        (softTimeInterval T) s = L := hLS.derivWithin hUD
    rw [hderiv]
    have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hLS)
    have htend' : Tendsto u atTop (𝓝[softTimeInterval T \ {s}] s) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hu_tend, ?_⟩
      exact Filter.Eventually.of_forall fun n => ⟨hu_mem n, by simp [hu_ne n]⟩
    exact hslope.comp htend'
  -- measurability of each slope function
  have hmeas_slope : ∀ n : ℕ, Measurable (fun Z : Config N =>
      slope (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j)) s (u n)) := by
    intro n
    have hun : u n ∈ softTimeInterval T0 := hsubT (hu_mem n)
    have h1 : Measurable (fun Z : Config N =>
        exactCoulombPhysicalKernel D N t (u n) (Z i) (Z j)) :=
      measurable_physKernel_coord D ht hun i j
    have h0 : Measurable (fun Z : Config N =>
        exactCoulombPhysicalKernel D N t s (Z i) (Z j)) :=
      measurable_physKernel_coord D ht hsT0 i j
    have hfun : (fun Z : Config N =>
        slope (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j)) s (u n)) =
        fun Z : Config N => (u n - s)⁻¹ *
          (exactCoulombPhysicalKernel D N t (u n) (Z i) (Z j) -
            exactCoulombPhysicalKernel D N t s (Z i) (Z j)) := by
      funext Z
      simp only [slope, smul_eq_mul, vsub_eq_sub]
    rw [hfun]
    exact measurable_const.mul (h1.sub h0)
  exact measurable_of_tendsto_metrizable hmeas_slope (tendsto_pi_nhds.mpr hconv)

end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- The physical kernel at a soft initial time is `C¹` in the phase pair. -/
lemma contDiff_physKernel_phase
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} {t s : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) :
    ContDiff ℝ 1 (fun p : Phase × Phase => exactCoulombPhysicalKernel D N t s p.1 p.2) := by
  have hslice : ContDiff ℝ 1 (fun z : Phase => D.Φ 0 s z) := by
    have h := D.frame.contDiffOn_backward
    have hc : ContDiffOn ℝ 1 (fun z : Phase => D.Φ 0 s z) (Set.univ : Set Phase) :=
      ContDiffOn.comp (g := fun q : ℝ × Phase => D.Φ 0 q.1 q.2)
        (f := fun z : Phase => ((s, z) : ℝ × Phase))
        (t := softTimeInterval T0 ×ˢ (Set.univ : Set Phase))
        (s := (Set.univ : Set Phase)) h
        (contDiffOn_const.prodMk contDiffOn_id) (fun z _ => ⟨hs, mem_univ _⟩)
    exact contDiffOn_univ.mp hc
  have hP := D.ops.Pkernel_phase_contDiff N s hs t ht
  have hmap : ContDiff ℝ 1 (fun p : Phase × Phase => (D.Φ 0 s p.1, D.Φ 0 s p.2)) :=
    (hslice.comp contDiff_fst).prodMk (hslice.comp contDiff_snd)
  have hcomp := hP.comp hmap
  simpa [exactCoulombPhysicalKernel, Function.comp_def] using hcomp

/-- Measurability of a directional phase derivative of a `C¹` pair kernel
along the empirical configuration. -/
lemma measurable_fderiv_apply_pair
    {N : ℕ} {P : Phase → Phase → ℝ}
    (hPcd : ContDiff ℝ 1 (fun p : Phase × Phase => P p.1 p.2))
    {v : Config N → Phase × Phase} (hv : Measurable v) (i j : Fin N) :
    Measurable (fun Z : Config N =>
      fderiv ℝ (fun q : Phase × Phase => P q.1 q.2) (Z i, Z j) (v Z)) := by
  have hfd : Measurable (fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => P q.1 q.2) p) :=
    measurable_fderiv ℝ (fun q : Phase × Phase => P q.1 q.2)
  have hpair : Measurable (fun Z : Config N => (Z i, Z j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hL : Measurable (fun Z : Config N =>
      fderiv ℝ (fun q : Phase × Phase => P q.1 q.2) (Z i, Z j)) := hfd.comp hpair
  have heval : Continuous (fun p : ((Phase × Phase) →L[ℝ] ℝ) × (Phase × Phase) => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact heval.measurable.comp (hL.prodMk hv)

lemma measurable_configVelocity_coord {N : ℕ} (i : Fin N) :
    Measurable (fun Z : Config N => configVelocity Z i) := by
  unfold configVelocity velocity
  exact measurable_snd.comp (measurable_pi_apply i)

lemma measurable_configPosition_coord {N : ℕ} (i : Fin N) :
    Measurable (fun Z : Config N => configPosition Z i) := by
  unfold configPosition position
  exact measurable_fst.comp (measurable_pi_apply i)

lemma measurable_regularisedAcceleration_coord
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    Measurable (fun Z : Config N =>
      regularisedAcceleration χ (exactTruncationScale N) Z i) := by
  have ha : 0 < exactTruncationScale N := exactTruncationScale_pos (by omega)
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  have hKcont : Continuous (fun x : Pos =>
      regularisedKernel 2 χ (exactTruncationScale N) x) :=
    pr_regKernel_continuous hα hχ ha
  unfold regularisedAcceleration
  have hsum : Measurable (fun Z : Config N =>
      ∑ j ∈ Finset.univ.erase i,
        regularisedKernel 2 χ (exactTruncationScale N)
          (configPosition Z i - configPosition Z j)) := by
    refine Finset.measurable_fun_sum _ fun j _ => ?_
    have hpos : Measurable (fun Z : Config N =>
        configPosition Z i - configPosition Z j) :=
      (measurable_configPosition_coord i).sub (measurable_configPosition_coord j)
    exact hKcont.measurable.comp hpos
  exact hsum.const_smul (N : ℝ)⁻¹

set_option maxHeartbeats 600000 in
/-- Measurability in `Z` of the truncated exact-Coulomb backward error for
terminal times in the soft interval.  (The only obstruction to the unrestricted
`ExactCoulombTruncatedMeasurable` is that `Pkernel` is unconstrained by the
record outside the soft time interval.) -/
theorem exactCoulombTruncatedMeasurable_soft
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ t ∈ softTimeInterval T0,
        AEMeasurable (fun Z : Config N =>
          exactCoulombBackwardErrorTruncated D T N s t Z) (productLaw f s N) := by
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro s hsT t ht
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hd : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ec_isProbabilityMeasure_vlasovMeasure_zero D
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hsT.1, hsT.2.trans hT⟩
  have hPcd := contDiff_physKernel_phase (N := N) D hsT0 ht
  -- measurability of the directional derivative components
  have hposFirst : ∀ i j : Fin N, Measurable (fun Z : Config N =>
      pairKernelPositionDerivFirst
        (fun z z' => exactCoulombPhysicalKernel D N t s z z') (Z i) (Z j)
        (configVelocity Z i)) := by
    intro i j
    have hv : Measurable (fun Z : Config N =>
        ((phasePositionTangent (configVelocity Z i) : Phase), (0 : Phase))) := by
      refine Measurable.prodMk ?_ measurable_const
      unfold phasePositionTangent
      exact (measurable_configVelocity_coord i).prodMk measurable_const
    have h := measurable_fderiv_apply_pair hPcd hv i j
    simpa [pairKernelPositionDerivFirst, Function.comp_def] using h
  have hposSecond : ∀ i j : Fin N, Measurable (fun Z : Config N =>
      pairKernelPositionDerivSecond
        (fun z z' => exactCoulombPhysicalKernel D N t s z z') (Z i) (Z j)
        (configVelocity Z j)) := by
    intro i j
    have hv : Measurable (fun Z : Config N =>
        ((0 : Phase), (phasePositionTangent (configVelocity Z j) : Phase))) := by
      refine Measurable.prodMk measurable_const ?_
      unfold phasePositionTangent
      exact (measurable_configVelocity_coord j).prodMk measurable_const
    have h := measurable_fderiv_apply_pair hPcd hv i j
    simpa [pairKernelPositionDerivSecond, Function.comp_def] using h
  have hvelFirst : ∀ i j : Fin N, Measurable (fun Z : Config N =>
      pairKernelVelocityDerivFirst
        (fun z z' => exactCoulombPhysicalKernel D N t s z z') (Z i) (Z j)
        (regularisedAcceleration χ (exactTruncationScale N) Z i)) := by
    intro i j
    have hv : Measurable (fun Z : Config N =>
        ((phaseVelocityTangent
            (regularisedAcceleration χ (exactTruncationScale N) Z i) : Phase),
          (0 : Phase))) := by
      refine Measurable.prodMk ?_ measurable_const
      unfold phaseVelocityTangent
      exact measurable_const.prodMk (measurable_regularisedAcceleration_coord D hN i)
    have h := measurable_fderiv_apply_pair hPcd hv i j
    simpa [pairKernelVelocityDerivFirst, Function.comp_def] using h
  have hvelSecond : ∀ i j : Fin N, Measurable (fun Z : Config N =>
      pairKernelVelocityDerivSecond
        (fun z z' => exactCoulombPhysicalKernel D N t s z z') (Z i) (Z j)
        (regularisedAcceleration χ (exactTruncationScale N) Z j)) := by
    intro i j
    have hv : Measurable (fun Z : Config N =>
        ((0 : Phase), (phaseVelocityTangent
            (regularisedAcceleration χ (exactTruncationScale N) Z j) : Phase))) := by
      refine Measurable.prodMk measurable_const ?_
      unfold phaseVelocityTangent
      exact measurable_const.prodMk (measurable_regularisedAcceleration_coord D hN j)
    have h := measurable_fderiv_apply_pair hPcd hv i j
    simpa [pairKernelVelocityDerivSecond, Function.comp_def] using h
  -- derivative in the initial time
  have hderiv : ∀ i j : Fin N, Measurable (fun Z : Config N =>
      derivWithin (fun r : ℝ => exactCoulombPhysicalKernel D N t r (Z i) (Z j))
        (softTimeInterval T) s) := fun i j =>
    measurable_derivWithin_physKernel D hN hTpos hT hsT ht i j
  -- free transport term
  have hfree : Measurable (fun Z : Config N =>
      exactCoulombFreeTransportTerm D T N s t Z) := by
    unfold exactCoulombFreeTransportTerm
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    refine Finset.measurable_fun_sum _ fun j _ => ?_
    split_ifs with hij
    · exact ((hderiv i j).add (hposFirst i j)).add (hposSecond i j)
    · exact measurable_const
  -- truncated force term
  have hforce : Measurable (fun Z : Config N =>
      exactCoulombTruncatedForceTerm D N s t Z) := by
    unfold exactCoulombTruncatedForceTerm
    refine Measurable.const_mul ?_ _
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    refine Finset.measurable_fun_sum _ fun j _ => ?_
    split_ifs with hij
    · exact (hvelFirst i j).add (hvelSecond i j)
    · exact measurable_const
  -- regularised pair kernel
  have hbmeas : Measurable (Function.uncurry (bKernel
      (fun (r : ℝ) (z z' : Phase) =>
        regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f r z z') s)) := by
    have hK : Measurable (fun p : Phase × Phase =>
        regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s p.1 p.2) :=
      measurable_regularisedLinearisedKernel_soft hχ hf hsT0 hd.le
    have hswap : Measurable (fun p : Phase × Phase =>
        regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s p.2 p.1) := by
      have h := hK.comp measurable_swap
      have hfun : (fun p : Phase × Phase =>
          regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s p.1 p.2) ∘ Prod.swap =
          fun p : Phase × Phase =>
            regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s p.2 p.1 := rfl
      rwa [hfun] at h
    have hfun : Function.uncurry (bKernel (fun (r : ℝ) (z z' : Phase) =>
        regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f r z z') s) =
        fun p : Phase × Phase =>
          regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s p.1 p.2 +
          regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s p.2 p.1 := by
      funext p
      simp [bKernel, symmetrisedKernel, transposedKernel, Function.uncurry]
    rw [hfun]
    exact hK.add hswap
  have hbavg : Measurable (fun Z : Config N =>
      pairKernelAverage (bKernel (fun (r : ℝ) (z z' : Phase) =>
        regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f r z z') s) Z) :=
    measurable_pairKernelAverage hbmeas
  -- quadratic term
  have hquad : Measurable (Function.uncurry
      (exactCoulombBackwardTruncatedQuadraticKernel D N s t)) :=
    measurable_exactCoulombBackwardTruncatedQuadraticKernel D hN hsT0 ht
  have hquadavg : Measurable (fun Z : Config N =>
      pairKernelAverage (exactCoulombBackwardTruncatedQuadraticKernel D N s t) Z) :=
    measurable_pairKernelAverage hquad
  -- assemble
  have hM : Measurable (fun Z : Config N =>
      exactCoulombBackwardErrorTruncated D T N s t Z) := by
    unfold exactCoulombBackwardErrorTruncated exactCoulombTruncatedTransportOperator
    exact ((((hfree.add hforce).add hbavg).add measurable_const).add hquadavg)
  exact hM.aemeasurable

end RieszChaos.ProofsB
