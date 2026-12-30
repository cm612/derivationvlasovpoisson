module

public import RieszChaos.ProofsB.EcVTransport
public import RieszChaos.ProofsB.M3DiscardedQuadratic
public import RieszChaos.ProofsB.EcUDiscT

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-! ## Discarded quadratic kernel: integrability, continuity in time, measurability -/

/-- The discarded difference kernel `T - T^a` is integrable in its first variable against
`μ_s` (column bound of `M3DiscardedQuadratic`). -/
lemma ecv_Qdisc_col_integrable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs : s ∈ softTimeInterval T0) (c : Phase) :
    Integrable (fun w : Phase => exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w c)
      (vlasovMeasure f s) := by
  have hNpos : 0 < N := by omega
  have ha : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  obtain ⟨Bψ, hBψ0, hψb⟩ := hf.score_boundedLipschitz.bounded
  obtain ⟨Cρ, hCρ0, hρb⟩ := soft_exists_spatialDensity_bound hf
  have hρs : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ := fun x => hρb s hs x
  have hψs : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ := fun z => hψb s hs z
  have hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1 :=
    soft_spatialDensity_integral_eq_one hf hT0 D.frame hs
  have hlint := lintegral_linearisedKernel_full_cutoff_diff_col_le hf hT0 D.frame hχ
    hs ha hCρ0 hρs hBψ0 hψs hρint c
  have hmeas : Measurable (fun w : Phase =>
      exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w c) := by
    have h1 := measurable_linearisedKernel_soft hf hs
    have h2 := measurable_regularisedLinearisedKernel_soft hχ hf hs ha.le
    have hsub : Measurable (fun p : Phase × Phase =>
        linearisedKernel 2 f s p.1 p.2 -
          regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s p.1 p.2) :=
      h1.sub h2
    simpa [Function.comp_def, exactCoulombBackwardQDiscarded] using
      hsub.comp (measurable_id.prodMk measurable_const)
  exact integrable_of_lintegral_ofReal_le hmeas
    (mul_nonneg (by norm_num) (mul_nonneg hBψ0 (mul_nonneg hCρ0 (tailBallR_nonneg _)))) hlint

/-- Measurability of the discarded difference kernel in the first variable. -/
lemma ecv_Qdisc_meas {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs : s ∈ softTimeInterval T0) :
    Measurable (fun p : Phase × Phase =>
      exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s p.1 p.2) := by
  have hNpos : 0 < N := by omega
  have ha : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hχ : SmoothCutoff χ := D.base.cutoff
  have h1 := measurable_linearisedKernel_soft hf hs
  have h2 := measurable_regularisedLinearisedKernel_soft hχ hf hs ha.le
  unfold exactCoulombBackwardQDiscarded
  exact h1.sub h2

/-- Generic dominated continuity of `t ↦ ∫ G t w * h w dμ` with an integrable
majorant for `h`. -/
lemma ecv_integral_cont {μ : Measure Phase} {S : Set ℝ} {t0 : ℝ}
    (G : ℝ → Phase → ℝ) {C : ℝ} (hG : ∀ t ∈ S, ∀ w, |G t w| ≤ C)
    (hGm : ∀ t ∈ S, Measurable (G t)) (hGc : ∀ w, ContinuousWithinAt (fun t => G t w) S t0)
    (h : Phase → ℝ) (hint : Integrable h μ) (hhm : Measurable h) :
    ContinuousWithinAt (fun t => ∫ w, G t w * h w ∂μ) S t0 := by
  refine continuousWithinAt_of_dominated (bound := fun w => C * ‖h w‖) ?_ ?_
    (hint.norm.const_mul C) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ((hGm t ht).mul hhm).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine ae_of_all _ (fun w => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hG t ht w) (norm_nonneg _)
  · exact ae_of_all _ (fun w => (hGc w).mul continuousWithinAt_const)

set_option maxHeartbeats 400000 in
/-- Continuity in the terminal time of each value of the discarded quadratic kernel. -/
lemma ecv_discKernel_cont {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ softTimeInterval T0) (x y : Phase) :
    ContinuousOn (fun t : ℝ => exactCoulombBackwardDiscardedQuadraticKernel D N s t x y)
      (softTimeInterval T0) := by
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  have hΦc : Continuous (fun z : Phase => D.Φ 0 s z) :=
    (EcS.ecs_slice_contDiff D hs).continuous
  have hsplit : ∀ t : ℝ, exactCoulombBackwardDiscardedQuadraticKernel D N s t x y =
      (∫ w, D.ops.Pkernel N s t (D.Φ 0 s x) (D.Φ 0 s w) *
          exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w y ∂(vlasovMeasure f s)) +
        ∫ w, exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w x *
          D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s y) ∂(vlasovMeasure f s) := by
    intro t
    unfold exactCoulombBackwardDiscardedQuadraticKernel exactCoulombBackwardQuadraticKernelOf
      kernelComposition transposedKernel
    rfl
  have hPm : ∀ t ∈ softTimeInterval T0, ∀ a : Phase,
      Measurable (fun w : Phase => D.ops.Pkernel N s t (D.Φ 0 s a) (D.Φ 0 s w)) := by
    intro t ht a
    have hc : Continuous (fun w : Phase => ((D.Φ 0 s a, D.Φ 0 s w) : Phase × Phase)) :=
      continuous_const.prodMk hΦc
    exact ((D.ops.Pkernel_phase_contDiff N s hs t ht).continuous.comp hc).measurable
  have hPm' : ∀ t ∈ softTimeInterval T0, ∀ a : Phase,
      Measurable (fun w : Phase => D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s a)) := by
    intro t ht a
    have hc : Continuous (fun w : Phase => ((D.Φ 0 s w, D.Φ 0 s a) : Phase × Phase)) :=
      hΦc.prodMk continuous_const
    exact ((D.ops.Pkernel_phase_contDiff N s hs t ht).continuous.comp hc).measurable
  have hbd : ∀ t ∈ softTimeInterval T0, ∀ a b : Phase,
      |D.ops.Pkernel N s t (D.Φ 0 s a) (D.Φ 0 s b)| ≤ CP / softCutoffScale σ N :=
    fun t ht a b => hCP N hN s hs t ht (D.Φ 0 s a) (D.Φ 0 s b)
  have hc1 : ∀ a : Phase, ∀ t0 ∈ softTimeInterval T0, ∀ b : Phase,
      ContinuousWithinAt (fun t => D.ops.Pkernel N s t (D.Φ 0 s a) (D.Φ 0 s b))
        (softTimeInterval T0) t0 := fun a t0 ht0 b =>
    (EcS.ecs_Pk_contOn_t D N hs (D.Φ 0 s a) (D.Φ 0 s b)) t0 ht0
  have hQm := ecv_Qdisc_meas D hN hs
  have hQy : Measurable (fun w : Phase =>
      exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w y) := by
    have hp : Measurable (fun w : Phase => ((w, y) : Phase × Phase)) :=
      measurable_id.prodMk measurable_const
    have h2 := hQm.comp hp
    exact h2
  have hQx : Measurable (fun w : Phase =>
      exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w x) := by
    have hp : Measurable (fun w : Phase => ((w, x) : Phase × Phase)) :=
      measurable_id.prodMk measurable_const
    have h2 := hQm.comp hp
    exact h2
  intro t0 ht0
  have hI1 : ContinuousWithinAt (fun t => ∫ w, D.ops.Pkernel N s t (D.Φ 0 s x) (D.Φ 0 s w) *
      exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w y ∂(vlasovMeasure f s))
      (softTimeInterval T0) t0 := by
    refine ecv_integral_cont (μ := vlasovMeasure f s) (fun t w => D.ops.Pkernel N s t (D.Φ 0 s x) (D.Φ 0 s w))
      (C := CP / softCutoffScale σ N) (fun t ht w => hbd t ht x w)
      (fun t ht => hPm t ht x) (fun w => hc1 x t0 ht0 w)
      (fun w => exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w y)
      (ecv_Qdisc_col_integrable D hN hs y) hQy
  have hI2 : ContinuousWithinAt (fun t => ∫ w,
      exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w x *
        D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s y) ∂(vlasovMeasure f s))
      (softTimeInterval T0) t0 := by
    have e : (fun t => ∫ w, exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w x *
        D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s y) ∂(vlasovMeasure f s)) =
        fun t => ∫ w, D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s y) *
          exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w x ∂(vlasovMeasure f s) := by
      funext t
      congr 1
      funext w
      ring
    rw [e]
    refine ecv_integral_cont (μ := vlasovMeasure f s) (fun t w => D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s y))
      (C := CP / softCutoffScale σ N) (fun t ht w => hbd t ht w y)
      (fun t ht => hPm' t ht y) (fun w => ?_)
      (fun w => exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w x)
      (ecv_Qdisc_col_integrable D hN hs x) hQx
    exact (EcS.ecs_Pk_contOn_t D N hs (D.Φ 0 s w) (D.Φ 0 s y)) t0 ht0
  have heq : (fun t => exactCoulombBackwardDiscardedQuadraticKernel D N s t x y) =
      fun t => (∫ w, D.ops.Pkernel N s t (D.Φ 0 s x) (D.Φ 0 s w) *
          exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w y ∂(vlasovMeasure f s)) +
        ∫ w, exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w x *
          D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s y) ∂(vlasovMeasure f s) := funext hsplit
  rw [heq]
  exact hI1.add hI2

set_option maxHeartbeats 400000 in
/-- Continuity in the terminal time of the discarded quadratic pair average on `[s, T]`. -/
lemma ecv_discQuadAvg_cont {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : T ≤ T0) {s : ℝ} (hsT : s ∈ Set.Icc (0 : ℝ) T)
    (Z : Config N) :
    ContinuousOn (fun t : ℝ => pairKernelAverage
      (exactCoulombBackwardDiscardedQuadraticKernel D N s t) Z) (Set.Icc s T) := by
  have hsoft : Set.Icc s T ⊆ softTimeInterval T0 :=
    fun t ht => ⟨le_trans hsT.1 ht.1, le_trans ht.2 hT⟩
  have hs0 : s ∈ softTimeInterval T0 := ⟨hsT.1, le_trans hsT.2 hT⟩
  have hK : ∀ x y : Phase, ContinuousOn
      (fun t : ℝ => exactCoulombBackwardDiscardedQuadraticKernel D N s t x y) (Set.Icc s T) :=
    fun x y => (ecv_discKernel_cont D hN hs0 x y).mono hsoft
  unfold pairKernelAverage
  exact continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => EcS.ecs_ite_cont (fun _ => hK (Z i) (Z j)))

set_option maxHeartbeats 400000 in
/-- Joint measurability of the discarded quadratic kernel in its two phase variables. -/
lemma ecv_discKernel_meas {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {N : ℕ} (hN : 1 ≤ N) {s t : ℝ} (hs : s ∈ softTimeInterval T0)
    (ht : t ∈ softTimeInterval T0) :
    Measurable (fun p : Phase × Phase =>
      exactCoulombBackwardDiscardedQuadraticKernel D N s t p.1 p.2) := by
  have hΦc : Continuous (fun z : Phase => D.Φ 0 s z) :=
    (EcS.ecs_slice_contDiff D hs).continuous
  have hPc : Continuous (fun q : Phase × Phase =>
      D.ops.Pkernel N s t (D.Φ 0 s q.1) (D.Φ 0 s q.2)) :=
    (D.ops.Pkernel_phase_contDiff N s hs t ht).continuous.comp
      ((hΦc.comp continuous_fst).prodMk (hΦc.comp continuous_snd))
  have hQm := ecv_Qdisc_meas D hN hs
  have hA1 : Measurable (fun q : (Phase × Phase) × Phase => ((q.1.1, q.2) : Phase × Phase)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hA2 : Measurable (fun q : (Phase × Phase) × Phase => ((q.2, q.1.2) : Phase × Phase)) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have hB1 : Measurable (fun q : (Phase × Phase) × Phase => ((q.2, q.1.2) : Phase × Phase)) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have hB2 : Measurable (fun q : (Phase × Phase) × Phase => ((q.2, q.1.1) : Phase × Phase)) :=
    measurable_snd.prodMk (measurable_fst.comp measurable_fst)
  have h1a := hPc.measurable.comp hA1
  have h1b := hQm.comp hB1
  have h2a := hPc.measurable.comp hA2
  have h2b := hQm.comp hB2
  have F1 := h1a.mul h1b
  have F2 := h2b.mul h2a
  have m1 : Measurable (fun p : Phase × Phase => ∫ w : Phase,
      D.ops.Pkernel N s t (D.Φ 0 s p.1) (D.Φ 0 s w) *
        exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w p.2 ∂(vlasovMeasure f s)) :=
    (F1.stronglyMeasurable.integral_prod_right' (ν := vlasovMeasure f s)).measurable
  have m2 : Measurable (fun p : Phase × Phase => ∫ w : Phase,
      exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w p.1 *
        D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s p.2) ∂(vlasovMeasure f s)) :=
    (F2.stronglyMeasurable.integral_prod_right' (ν := vlasovMeasure f s)).measurable
  unfold exactCoulombBackwardDiscardedQuadraticKernel exactCoulombBackwardQuadraticKernelOf
    kernelComposition transposedKernel
  exact m1.add m2

/-- Measurability in the configuration of the discarded quadratic pair average. -/
lemma ecv_discQuadAvg_meas {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {N : ℕ} (hN : 1 ≤ N) {s t : ℝ} (hs : s ∈ softTimeInterval T0)
    (ht : t ∈ softTimeInterval T0) :
    Measurable (fun Z : Config N =>
      pairKernelAverage (exactCoulombBackwardDiscardedQuadraticKernel D N s t) Z) :=
  measurable_pairKernelAverage (ecv_discKernel_meas D hN hs ht)


/-! ## Transport part of the discarded error: measurability and continuity -/

set_option maxHeartbeats 400000 in
/-- Measurability in `Z` of the free transport term. -/
lemma ecv_measurable_freeTerm {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {N : ℕ} (hN : 1 ≤ N) {T s t : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hsT : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ softTimeInterval T0) :
    Measurable (fun Z : Config N => exactCoulombFreeTransportTerm D T N s t Z) := by
  have hs0 : s ∈ softTimeInterval T0 := ⟨hsT.1, le_trans hsT.2 hT⟩
  have hPcd : ContDiff ℝ 1 (fun p : Phase × Phase => exactCoulombPhysicalKernel D N t s p.1 p.2) :=
    (D.ops.Pkernel_phase_contDiff N s hs0 t ht).comp
      (((EcS.ecs_slice_contDiff D hs0).comp contDiff_fst).prodMk
        ((EcS.ecs_slice_contDiff D hs0).comp contDiff_snd))
  have hpp : Measurable (fun w : Pos => phasePositionTangent w) :=
    measurable_id.prodMk measurable_const
  unfold exactCoulombFreeTransportTerm
  dsimp only
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => ?_)
  by_cases hij : i < j
  · simp only [if_pos hij]
    have hv1 : Measurable (fun Z : Config N =>
        (phasePositionTangent (configVelocity Z i), (0 : Phase))) :=
      (hpp.comp (measurable_configVelocity_coord i)).prodMk measurable_const
    have hv2 : Measurable (fun Z : Config N =>
        ((0 : Phase), phasePositionTangent (configVelocity Z j))) :=
      measurable_const.prodMk (hpp.comp (measurable_configVelocity_coord j))
    have d1 := measurable_derivWithin_physKernel D hN hTpos hT hsT ht i j
    have d2 := measurable_fderiv_apply_pair hPcd hv1 i j
    have d3 := measurable_fderiv_apply_pair hPcd hv2 i j
    exact (d1.add d2).add d3
  · simp only [if_neg hij]
    exact measurable_const


set_option maxHeartbeats 400000 in
/-- The truncated force term is measurable in the configuration. -/
lemma ecv_measurable_forceTerm {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {N : ℕ} (hN : 1 ≤ N) {T s t : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    (hsT : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ softTimeInterval T0) :
    Measurable (fun Z : Config N => exactCoulombTruncatedForceTerm D N s t Z) := by
  have hs0 : s ∈ softTimeInterval T0 := ⟨hsT.1, le_trans hsT.2 hT⟩
  have hPcd : ContDiff ℝ 1 (fun p : Phase × Phase =>
      exactCoulombPhysicalKernel D N t s p.1 p.2) :=
    (D.ops.Pkernel_phase_contDiff N s hs0 t ht).comp
      (((EcS.ecs_slice_contDiff D hs0).comp contDiff_fst).prodMk
        ((EcS.ecs_slice_contDiff D hs0).comp contDiff_snd))
  have hpv : Measurable (fun w : Pos => phaseVelocityTangent w) :=
    measurable_const.prodMk measurable_id
  unfold exactCoulombTruncatedForceTerm
  dsimp only
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => ?_)
  by_cases hij : i < j
  · simp only [if_pos hij]
    have hacc := measurable_regularisedAcceleration_coord D hN
    have hv1 : Measurable (fun Z : Config N =>
        (phaseVelocityTangent (regularisedAcceleration χ (exactTruncationScale N) Z i),
          (0 : Phase))) :=
      (hpv.comp (hacc i)).prodMk measurable_const
    have hv2 : Measurable (fun Z : Config N =>
        ((0 : Phase),
          phaseVelocityTangent (regularisedAcceleration χ (exactTruncationScale N) Z j))) :=
      measurable_const.prodMk (hpv.comp (hacc j))
    have d2 := measurable_fderiv_apply_pair hPcd hv1 i j
    have d3 := measurable_fderiv_apply_pair hPcd hv2 i j
    exact d2.add d3
  · simp only [if_neg hij]
    exact measurable_const

/-- Measurability in `Z` of the transport part of the discarded error of the modified setup. -/
lemma ecv_discTransport_meas {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    {s : ℝ} (hsT : s ∈ Set.Icc (0 : ℝ) T) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Measurable (fun Z : Config N =>
      exactCoulombDiscTransportTerm (EcS.ecsModSetup D) T N s t Z) := by
  unfold exactCoulombDiscTransportTerm exactCoulombTruncatedTransportOperator
  exact (ecv_softTD_meas D hN hTpos hT hsT ht).sub
    ((ecv_measurable_freeTerm D hN hTpos hT hsT ht).add
      (ecv_measurable_forceTerm D hN hTpos hT hsT ht))

/-- Continuity in the terminal time of the transport part of the discarded error. -/
lemma ecv_discTransport_cont {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (hT0 : 0 < T0)
    {N : ℕ} (hN : 1 ≤ N) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    {s : ℝ} (hsT : s ∈ Set.Icc (0 : ℝ) T) (Z : Config N) :
    ContinuousOn (fun t : ℝ =>
      exactCoulombDiscTransportTerm (EcS.ecsModSetup D) T N s t Z) (Set.Icc s T) := by
  unfold exactCoulombDiscTransportTerm exactCoulombTruncatedTransportOperator
  exact (ecv_softTD_cont D hT0 hN hTpos hT hsT Z).sub
    ((EcS.ecs_free_cont (EcS.ecsModSetup D) hTpos hT hN hsT Z).add
      (EcS.ecs_force_cont (EcS.ecsModSetup D) hT hN hsT Z))

/-- The discarded error of the modified setup splits into transport, pairing and quadratic parts
(pointwise identity). -/
lemma ecv_discErr_parts {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (T : ℝ) {N : ℕ} (hN : 1 ≤ N) {s t : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) (Z : Config N) :
    exactCoulombBackwardErrorDisc (EcS.ecsModSetup D) T N s t Z =
      exactCoulombDiscTransportTerm (EcS.ecsModSetup D) T N s t Z +
        exactCoulombDiscPairingTerm (EcS.ecsModSetup D) N s t +
        exactCoulombDiscQuadraticTerm (EcS.ecsModSetup D) N s t Z :=
  exactCoulombBackwardErrorDisc_eq_parts (EcS.ecsModSetup D) T hN hs ht Z

/-- Continuity in the terminal time of the discarded error of the modified setup. -/
lemma ecv_discErr_cont {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (hT0 : 0 < T0)
    {N : ℕ} (hN : 1 ≤ N) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    {s : ℝ} (hsT : s ∈ Set.Icc (0 : ℝ) T) (Z : Config N) :
    ContinuousOn (fun t : ℝ =>
      exactCoulombBackwardErrorDisc (EcS.ecsModSetup D) T N s t Z) (Set.Icc s T) := by
  have hsoft : Set.Icc s T ⊆ softTimeInterval T0 :=
    fun t ht => ⟨le_trans hsT.1 ht.1, le_trans ht.2 hT⟩
  have hs0 : s ∈ softTimeInterval T0 := ⟨hsT.1, le_trans hsT.2 hT⟩
  have hP : ContinuousOn (fun t : ℝ =>
      exactCoulombDiscPairingTerm (EcS.ecsModSetup D) N s t) (Set.Icc s T) :=
    (ecu_discPairing_cont (EcS.ecsModSetup D) hN hs0).mono hsoft
  have e : Set.EqOn (fun t : ℝ => exactCoulombBackwardErrorDisc (EcS.ecsModSetup D) T N s t Z)
      (fun t : ℝ => exactCoulombDiscTransportTerm (EcS.ecsModSetup D) T N s t Z +
        exactCoulombDiscPairingTerm (EcS.ecsModSetup D) N s t +
        exactCoulombDiscQuadraticTerm (EcS.ecsModSetup D) N s t Z) (Set.Icc s T) :=
    fun t ht => ecv_discErr_parts D T hN hs0 (hsoft ht) Z
  refine ContinuousOn.congr ?_ e
  refine ContinuousOn.add (ContinuousOn.add (ecv_discTransport_cont D hT0 hN hTpos hT hsT Z) hP) ?_
  exact ecv_discQuadAvg_cont D hN hT hsT Z

/-- Measurability in the configuration of the discarded error of the modified setup. -/
lemma ecv_discErr_meas {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0)
    {s : ℝ} (hsT : s ∈ Set.Icc (0 : ℝ) T) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Measurable (fun Z : Config N =>
      exactCoulombBackwardErrorDisc (EcS.ecsModSetup D) T N s t Z) := by
  have hs0 : s ∈ softTimeInterval T0 := ⟨hsT.1, le_trans hsT.2 hT⟩
  have e : (fun Z : Config N => exactCoulombBackwardErrorDisc (EcS.ecsModSetup D) T N s t Z) =
      fun Z : Config N => exactCoulombDiscTransportTerm (EcS.ecsModSetup D) T N s t Z +
        exactCoulombDiscPairingTerm (EcS.ecsModSetup D) N s t +
        exactCoulombDiscQuadraticTerm (EcS.ecsModSetup D) N s t Z :=
    funext fun Z => ecv_discErr_parts D T hN hs0 ht Z
  rw [e]
  refine Measurable.add (Measurable.add (ecv_discTransport_meas D hN hTpos hT hsT ht)
    measurable_const) ?_
  exact ecv_discQuadAvg_meas (EcS.ecsModSetup D) hN hs0 ht

end RieszChaos.ProofsB
