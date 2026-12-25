module

public import RieszChaos.ProofsB.M3DiscardedFiniteness
public import RieszChaos.ProofsB.ExactCoulombProjection

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option maxHeartbeats 790000

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

lemma exactCoulombDiscQuadraticTerm_measurable_in_Z {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    {N : ℕ} (hN : 1 ≤ N) {s t : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) :
    Measurable (fun Z : Config N => exactCoulombDiscQuadraticTerm D N s t Z) := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hT0 : 0 < T0 := D.base.hT0
  have hNpos : 0 < N := by omega
  have ha : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  let μs := vlasovMeasure f s
  haveI hprobμ : IsProbabilityMeasure μs :=
    soft_isProbabilityMeasure hf hT0 D.frame hs
  have hΦm : Measurable (fun z : Phase => D.Φ 0 s z) :=
    (D.frame.pushes_measure_backward s hs).measurable
  have hPphys : Measurable (Function.uncurry (fun w w' : Phase =>
      D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s w'))) := by
    have hPpair : Measurable (Function.uncurry (D.ops.Pkernel N s t)) :=
      measurable_Pkernel_operator D.ops N hs ht
    have hmap : Measurable (fun p : Phase × Phase => (D.Φ 0 s p.1, D.Φ 0 s p.2)) :=
      (hΦm.comp measurable_fst).prodMk (hΦm.comp measurable_snd)
    exact hPpair.comp hmap
  have hQdisc : Measurable (Function.uncurry
      (exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s)) := by
    have h1 := measurable_linearisedKernel_soft hf hs
    have h2 := measurable_regularisedLinearisedKernel_soft hχ hf hs ha.le
    exact h1.sub h2
  have hcomp1 : Measurable (Function.uncurry (kernelComposition μs
      (fun w w' : Phase => D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s w'))
      (exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s))) :=
    measurable_kernelComposition (μ := μs) hPphys hQdisc
  have hcomp2 : Measurable (Function.uncurry (kernelComposition μs
      (transposedKernel (exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s))
      (fun w w' : Phase => D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s w')))) :=
    measurable_kernelComposition (μ := μs) (measurable_uncurry_transposed hQdisc) hPphys
  have hkm : Measurable (Function.uncurry
      (exactCoulombBackwardDiscardedQuadraticKernel D N s t)) := by
    have hsum : Function.uncurry (exactCoulombBackwardDiscardedQuadraticKernel D N s t) =
        fun p : Phase × Phase =>
          Function.uncurry (kernelComposition μs
            (fun w w' : Phase => D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s w'))
            (exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s)) p +
          Function.uncurry (kernelComposition μs
            (transposedKernel (exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s))
            (fun w w' : Phase => D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s w'))) p := by
      funext p
      rfl
    rw [hsum]
    exact hcomp1.add hcomp2
  unfold exactCoulombDiscQuadraticTerm pairKernelAverage
  refine Measurable.const_mul ?_ _
  apply Finset.measurable_fun_sum
  intro i _
  apply Finset.measurable_fun_sum
  intro j _
  by_cases hij : i < j
  · have hfun : (fun Z : Config N =>
        if i < j then exactCoulombBackwardDiscardedQuadraticKernel D N s t (Z i) (Z j) else 0) =
        fun Z => exactCoulombBackwardDiscardedQuadraticKernel D N s t (Z i) (Z j) := by
      funext Z; simp [hij]
    rw [hfun]
    have hpair : Measurable (fun Z : Config N => (Z i, Z j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact hkm.comp hpair
  · have hfun : (fun Z : Config N =>
        if i < j then exactCoulombBackwardDiscardedQuadraticKernel D N s t (Z i) (Z j) else 0) =
        fun _ => (0 : ℝ) := by
      funext Z; simp [hij]
    rw [hfun]
    exact measurable_const

lemma exactCoulombDiscQuadraticInnerSup_measurable {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    {T : ℝ} (hT : T ≤ T0) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    Measurable (fun Z : Config N => exactCoulombDiscQuadraticInnerSup D T N s Z) := by
  have hσ0 : 0 < σ := D.base.hσ0
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hNpos : 0 < N := by omega
  have ha : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  have hd : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure hf hT0 D.frame hsT0
  obtain ⟨Cp, hCp0, hCp⟩ := D.ops.Pkernel_bounded
  obtain ⟨Bψ, hBψ0, hψb⟩ := hf.score_boundedLipschitz.bounded
  obtain ⟨Cρ, hCρ0, hρb⟩ := soft_exists_spatialDensity_bound hf
  have hρs : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ := fun x => hρb s hsT0 x
  have hψs : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ := fun z => hψb s hsT0 z
  have hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1 :=
    soft_spatialDensity_integral_eq_one hf hT0 D.frame hsT0
  let μs := vlasovMeasure f s
  -- continuity in the terminal time at fixed phases
  have hPcont_t : ∀ u v : Phase, Continuous fun t : Set.Icc s T =>
      D.ops.Pkernel N s t.1 (D.Φ 0 s u) (D.Φ 0 s v) := by
    intro u v
    have hPj := D.ops.Pkernel_joint_continuous N
    have hmap : Continuous fun t : Set.Icc s T =>
        (((s, t.1), (D.Φ 0 s u, D.Φ 0 s v)) : (ℝ × ℝ) × (Phase × Phase)) := by
      exact ((continuous_const.prodMk continuous_subtypeVal).prodMk continuous_const)
    have hmem : ∀ t : Set.Icc s T,
        ((s, t.1), (D.Φ 0 s u, D.Φ 0 s v)) ∈
          ((softTimeInterval T0 ×ˢ softTimeInterval T0) ×ˢ
            (Set.univ : Set (Phase × Phase))) := by
      intro t
      refine ⟨⟨?_, ?_⟩, Set.mem_univ _⟩
      · exact hsT0
      · exact ⟨le_trans hs.1 t.2.1, le_trans t.2.2 hT⟩
    exact hPj.comp_continuous hmap hmem
  have hQcol_left : ∀ z' : Phase,
      Integrable (fun w : Phase =>
        exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z') μs ∧
      (∫ w : Phase, |exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z'|
          ∂μs) ≤ 2 * (Bψ * (Cρ * tailBallR (exactTruncationScale N))) :=
    fun z' => exactCoulomb_Qdisc_col_integrable_and_bound D hN hsT0 hCρ0 hρs
      hBψ0 hψs hρint z'
  have hcomp1_cont_t : ∀ z z' : Phase, Continuous fun t : Set.Icc s T =>
      kernelComposition (vlasovMeasure f s)
        (fun w w' : Phase => D.ops.Pkernel N s t.1 (D.Φ 0 s w) (D.Φ 0 s w'))
        (exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s) z z' := by
    intro z z'
    let F : Set.Icc s T → Phase → ℝ := fun t w =>
      D.ops.Pkernel N s t.1 (D.Φ 0 s z) (D.Φ 0 s w) *
        exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z'
    have hFmeas : ∀ t : Set.Icc s T, AEStronglyMeasurable (F t) μs := by
      intro t
      have htT0 : t.1 ∈ softTimeInterval T0 := ⟨le_trans hs.1 t.2.1, le_trans t.2.2 hT⟩
      have hPpair : Measurable (Function.uncurry (D.ops.Pkernel N s t.1)) :=
        measurable_Pkernel_operator D.ops N hsT0 htT0
      have hΦm : Measurable (fun w : Phase => D.Φ 0 s w) :=
        (D.frame.pushes_measure_backward s hsT0).measurable
      have hPmeas : Measurable (fun w : Phase =>
          D.ops.Pkernel N s t.1 (D.Φ 0 s z) (D.Φ 0 s w)) := by
        have hmap : Measurable (fun w : Phase => (D.Φ 0 s z, D.Φ 0 s w)) :=
          (measurable_const : Measurable fun _ : Phase => D.Φ 0 s z).prodMk
            (hΦm.comp measurable_id)
        exact hPpair.comp hmap
      have hQmeas : Measurable (fun w : Phase =>
          exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z') := by
        have h1 := measurable_linearisedKernel_soft hf hsT0
        have h2 := measurable_regularisedLinearisedKernel_soft hχ hf hsT0 ha.le
        have hsub : Measurable (fun p : Phase × Phase =>
            linearisedKernel 2 f s p.1 p.2 -
              regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s p.1 p.2) :=
          h1.sub h2
        simpa [Function.comp_def, exactCoulombBackwardQDiscarded] using
          hsub.comp (measurable_id.prodMk measurable_const)
      exact (hPmeas.mul hQmeas).aestronglyMeasurable
    have hFbound : ∀ t : Set.Icc s T, ∀ᵐ w ∂μs,
        ‖F t w‖ ≤ (Cp / softCutoffScale σ N) *
          |exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z'| := by
      intro t
      filter_upwards with w
      have htT0 : t.1 ∈ softTimeInterval T0 := ⟨le_trans hs.1 t.2.1, le_trans t.2.2 hT⟩
      rw [Real.norm_eq_abs, abs_mul]
      have hP := hCp N hN s hsT0 t.1 htT0 (D.Φ 0 s z) (D.Φ 0 s w)
      have hP' : |D.ops.Pkernel N s t.1 (D.Φ 0 s z) (D.Φ 0 s w)| ≤
          Cp / softCutoffScale σ N := by simpa [div_eq_mul_inv] using hP
      exact mul_le_mul_of_nonneg_right hP' (abs_nonneg _)
    have hboundInt : Integrable (fun w : Phase =>
        (Cp / softCutoffScale σ N) *
          |exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z'|) μs :=
      (hQcol_left z').1.abs.const_mul _
    have hFcont : ∀ᵐ w ∂μs, Continuous fun t : Set.Icc s T => F t w := by
      filter_upwards with w
      exact (hPcont_t z w).mul continuous_const
    have hIntCont := continuous_of_dominated hFmeas hFbound hboundInt hFcont
    simpa [kernelComposition, F] using hIntCont
  have hcomp2_cont_t : ∀ z z' : Phase, Continuous fun t : Set.Icc s T =>
      kernelComposition (vlasovMeasure f s)
        (transposedKernel (exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s))
        (fun w w' : Phase => D.ops.Pkernel N s t.1 (D.Φ 0 s w) (D.Φ 0 s w')) z z' := by
    intro z z'
    let F : Set.Icc s T → Phase → ℝ := fun t w =>
      exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z *
        D.ops.Pkernel N s t.1 (D.Φ 0 s w) (D.Φ 0 s z')
    have hFmeas : ∀ t : Set.Icc s T, AEStronglyMeasurable (F t) μs := by
      intro t
      have htT0 : t.1 ∈ softTimeInterval T0 := ⟨le_trans hs.1 t.2.1, le_trans t.2.2 hT⟩
      have hPpair : Measurable (Function.uncurry (D.ops.Pkernel N s t.1)) :=
        measurable_Pkernel_operator D.ops N hsT0 htT0
      have hΦm : Measurable (fun w : Phase => D.Φ 0 s w) :=
        (D.frame.pushes_measure_backward s hsT0).measurable
      have hPmeas : Measurable (fun w : Phase =>
          D.ops.Pkernel N s t.1 (D.Φ 0 s w) (D.Φ 0 s z')) := by
        have hmap : Measurable (fun w : Phase => (D.Φ 0 s w, D.Φ 0 s z')) :=
          (hΦm.comp measurable_id).prodMk
            (measurable_const : Measurable fun _ : Phase => D.Φ 0 s z')
        exact hPpair.comp hmap
      have hQmeas : Measurable (fun w : Phase =>
          exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z) := by
        have h1 := measurable_linearisedKernel_soft hf hsT0
        have h2 := measurable_regularisedLinearisedKernel_soft hχ hf hsT0 ha.le
        have hsub : Measurable (fun p : Phase × Phase =>
            linearisedKernel 2 f s p.1 p.2 -
              regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s p.1 p.2) :=
          h1.sub h2
        simpa [Function.comp_def, exactCoulombBackwardQDiscarded] using
          hsub.comp (measurable_id.prodMk measurable_const)
      exact (hQmeas.mul hPmeas).aestronglyMeasurable
    have hFbound : ∀ t : Set.Icc s T, ∀ᵐ w ∂μs,
        ‖F t w‖ ≤ (Cp / softCutoffScale σ N) *
          |exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z| := by
      intro t
      filter_upwards with w
      have htT0 : t.1 ∈ softTimeInterval T0 := ⟨le_trans hs.1 t.2.1, le_trans t.2.2 hT⟩
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      have hP := hCp N hN s hsT0 t.1 htT0 (D.Φ 0 s w) (D.Φ 0 s z')
      have hP' : |D.ops.Pkernel N s t.1 (D.Φ 0 s w) (D.Φ 0 s z')| ≤
          Cp / softCutoffScale σ N := by simpa [div_eq_mul_inv] using hP
      exact mul_le_mul_of_nonneg_right hP'
        (abs_nonneg (exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z))
    have hboundInt : Integrable (fun w : Phase =>
        (Cp / softCutoffScale σ N) *
          |exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z|) μs :=
      (hQcol_left z).1.abs.const_mul _
    have hFcont : ∀ᵐ w ∂μs, Continuous fun t : Set.Icc s T => F t w := by
      filter_upwards with w
      exact continuous_const.mul (hPcont_t w z')
    have hIntCont := continuous_of_dominated hFmeas hFbound hboundInt hFcont
    -- unfold `transposedKernel` in the defining integral
    have hEq : (fun t : Set.Icc s T => kernelComposition (vlasovMeasure f s)
        (transposedKernel (exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s))
        (fun w w' : Phase => D.ops.Pkernel N s t.1 (D.Φ 0 s w) (D.Φ 0 s w')) z z') =
        fun t => ∫ w, F t w ∂μs := by
      funext t; rfl
    rw [hEq]
    exact hIntCont
  have hkernel_cont_t : ∀ z z' : Phase, Continuous fun t : Set.Icc s T =>
      exactCoulombBackwardDiscardedQuadraticKernel D N s t.1 z z' := by
    intro z z'
    have hsum : (fun t : Set.Icc s T =>
        exactCoulombBackwardDiscardedQuadraticKernel D N s t.1 z z') =
        fun t => kernelComposition (vlasovMeasure f s)
          (fun w w' : Phase => D.ops.Pkernel N s t.1 (D.Φ 0 s w) (D.Φ 0 s w'))
          (exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s) z z' +
          kernelComposition (vlasovMeasure f s)
            (transposedKernel (exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s))
            (fun w w' : Phase => D.ops.Pkernel N s t.1 (D.Φ 0 s w) (D.Φ 0 s w')) z z' := by
      funext t; rfl
    rw [hsum]
    exact (hcomp1_cont_t z z').add (hcomp2_cont_t z z')
  have hterm_cont : ∀ Z : Config N, Continuous fun t : Set.Icc s T =>
      ENNReal.ofReal |exactCoulombDiscQuadraticTerm D N s t.1 Z| := by
    intro Z
    have hreal : Continuous fun t : Set.Icc s T =>
        exactCoulombDiscQuadraticTerm D N s t.1 Z := by
      unfold exactCoulombDiscQuadraticTerm pairKernelAverage
      refine Continuous.const_mul ?_ _
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      by_cases hij : i < j
      · have hfun : (fun t : Set.Icc s T =>
            if i < j then exactCoulombBackwardDiscardedQuadraticKernel D N s t.1 (Z i) (Z j) else 0) =
            fun t => exactCoulombBackwardDiscardedQuadraticKernel D N s t.1 (Z i) (Z j) := by
          funext t; simp [hij]
        rw [hfun]
        exact hkernel_cont_t (Z i) (Z j)
      · have hfun : (fun t : Set.Icc s T =>
            if i < j then exactCoulombBackwardDiscardedQuadraticKernel D N s t.1 (Z i) (Z j) else 0) =
            fun _ => (0 : ℝ) := by
          funext t; simp [hij]
        rw [hfun]
        exact continuous_const
    exact ENNReal.continuous_ofReal.comp (continuous_abs.comp hreal)
  have hterm_meas : ∀ t : Set.Icc s T, Measurable (fun Z : Config N =>
      ENNReal.ofReal |exactCoulombDiscQuadraticTerm D N s t.1 Z|) := by
    intro t
    have htT0 : t.1 ∈ softTimeInterval T0 := ⟨le_trans hs.1 t.2.1, le_trans t.2.2 hT⟩
    have hm := exactCoulombDiscQuadraticTerm_measurable_in_Z D hN hsT0 htT0
    exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hm)
  unfold exactCoulombDiscQuadraticInnerSup
  simp_rw [sSup_range]
  let F : Set.Icc s T → Config N → ENNReal := fun t Z =>
    ENNReal.ofReal |exactCoulombDiscQuadraticTerm D N s t.1 Z|
  have h := measurable_iSup_of_lowerSemicontinuous (f := F)
    (fun t => hterm_meas t) (fun Z => (hterm_cont Z).lowerSemicontinuous)
  have heq : (fun Z : Config N => ⨆ t : Set.Icc s T, F t Z) =
      (⨆ t : Set.Icc s T, F t) := by
    funext Z
    rw [iSup_apply]
  change Measurable (fun Z : Config N => ⨆ t : Set.Icc s T, F t Z)
  rw [heq]
  exact h

/-- The two separate residual estimates (transport and discarded quadratic)
imply the combined non-pairing estimate, without any extra measurability
hypothesis: the quadratic terminal supremum is measurable by
`exactCoulombDiscQuadraticInnerSup_measurable`, which suffices for the
additivity of the nonnegative integral. -/
lemma nonPairingBound_of_separate_closed {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hT : T ≤ T0)
    (hTr : ExactCoulombDiscTransportBound D T)
    (hQu : ExactCoulombDiscQuadraticBound D T) :
    ExactCoulombDiscNonPairingBound D T := by
  obtain ⟨Ctr, ktr, hCtr0, hTrB⟩ := hTr
  obtain ⟨Cqu, kqu, hCqu0, hQuB⟩ := hQu
  let K : ℕ := max ktr kqu
  refine ⟨Ctr + Cqu, K, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hTrB, hQuB] with N hN1 htr hqu
  intro s hs
  have hQmeas : Measurable (fun Z : Config N =>
      exactCoulombDiscQuadraticInnerSup D T N s Z) :=
    exactCoulombDiscQuadraticInnerSup_measurable D hT (by omega) hs
  have hsplit : (∫⁻ Z : Config N,
        (exactCoulombDiscTransportInnerSup D T N s Z +
          exactCoulombDiscQuadraticInnerSup D T N s Z) ∂(productLaw f s N)) =
      (∫⁻ Z : Config N, exactCoulombDiscTransportInnerSup D T N s Z
          ∂(productLaw f s N)) +
        (∫⁻ Z : Config N, exactCoulombDiscQuadraticInnerSup D T N s Z
          ∂(productLaw f s N)) := by
    rw [lintegral_add_right (f := fun Z : Config N =>
      exactCoulombDiscTransportInnerSup D T N s Z) hQmeas]
  rw [hsplit]
  have hmonoTr : exactCoulombDiscardFactorLog σ N ktr ≤
      exactCoulombDiscardFactorLog σ N K := by
    apply discardFactorLog_mono hN1
    dsimp [K]
    exact le_max_left _ _
  have hmonoQu : exactCoulombDiscardFactorLog σ N kqu ≤
      exactCoulombDiscardFactorLog σ N K := by
    apply discardFactorLog_mono hN1
    dsimp [K]
    exact le_max_right _ _
  have htr' : (∫⁻ Z : Config N, exactCoulombDiscTransportInnerSup D T N s Z
        ∂(productLaw f s N)) ≤
      ENNReal.ofReal (Ctr * exactCoulombDiscardFactorLog σ N K) := by
    refine (htr s hs).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left hmonoTr hCtr0
  have hqu' : (∫⁻ Z : Config N, exactCoulombDiscQuadraticInnerSup D T N s Z
        ∂(productLaw f s N)) ≤
      ENNReal.ofReal (Cqu * exactCoulombDiscardFactorLog σ N K) := by
    refine (hqu s hs).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left hmonoQu hCqu0
  refine (add_le_add htr' hqu').trans_eq ?_
  rw [← ENNReal.ofReal_add
    (mul_nonneg hCtr0 (exactCoulombDiscardFactorLog_nonneg (σ := σ) N K))
    (mul_nonneg hCqu0 (exactCoulombDiscardFactorLog_nonneg (σ := σ) N K))]
  congr 1
  ring

end RieszChaos.ProofsB
