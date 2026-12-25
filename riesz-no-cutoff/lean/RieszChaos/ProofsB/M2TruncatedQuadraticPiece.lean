module

public import RieszChaos.Soft.ExactCoulombDefs
public import RieszChaos.ProofsB.FinalShellClose
public import RieszChaos.ProofsB.ExactCoulombCutoffL1
public import RieszChaos.ProofsB.SoftShellClose
public import RieszChaos.Setting.Empirical

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal BigOperators

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

section PullbackComposition

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
  (D : ExactCoulombSetup σ T0 χ f)

lemma phi_forward_measurable {s : ℝ} (hs : s ∈ softTimeInterval T0) :
    Measurable (D.Φ s 0) := (D.frame.pushes_measure s hs).measurable

lemma phi_backward_measurable {s : ℝ} (hs : s ∈ softTimeInterval T0) :
    Measurable (D.Φ 0 s) := (D.frame.pushes_measure_backward s hs).measurable

lemma phi_backward_phi_forward {s : ℝ} (hs : s ∈ softTimeInterval T0) (z : Phase) :
    D.Φ 0 s (D.Φ s 0 z) = z := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, D.base.hT0.le⟩
  have h := D.frame.composition 0 h0 s hs 0 h0 z
  rw [D.frame.identity 0 h0 z] at h
  exact h

lemma phi_forward_phi_backward {s : ℝ} (hs : s ∈ softTimeInterval T0) (z : Phase) :
    D.Φ s 0 (D.Φ 0 s z) = z := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, D.base.hT0.le⟩
  have h := D.frame.composition s hs 0 h0 s hs z
  rw [D.frame.identity s hs z] at h
  exact h

lemma phi_forward_measurableEmbedding {s : ℝ} (hs : s ∈ softTimeInterval T0) :
    MeasurableEmbedding (D.Φ s 0) := by
  have hrange : Set.range (D.Φ s 0) = Set.univ :=
    Set.eq_univ_of_forall fun w => ⟨D.Φ 0 s w, phi_forward_phi_backward D hs w⟩
  exact MeasurableEmbedding.of_measurable_inverse (phi_forward_measurable D hs)
    (by rw [hrange]; exact MeasurableSet.univ)
    (phi_backward_measurable D hs) (phi_backward_phi_forward D hs)

/-- Change of variables for the kernel composition: pulling back both kernels
along the backward characteristic `Φ_{0,s}` turns `μ_s`-integration into
`μ_0`-integration. -/
lemma kernelComposition_pullback {s : ℝ} (hs : s ∈ softTimeInterval T0)
    {P Q : Phase → Phase → ℝ}
    (hP : Measurable (Function.uncurry P)) (hQ : Measurable (Function.uncurry Q))
    {CP CQ : ℝ} (hCP : 0 ≤ CP) (hCQ : 0 ≤ CQ)
    (hPb : ∀ z z', |P z z'| ≤ CP) (hQb : ∀ z z', |Q z z'| ≤ CQ)
    (z z' : Phase) :
    kernelComposition (vlasovMeasure f s)
        (fun w w' => P (D.Φ 0 s w) (D.Φ 0 s w'))
        (fun w w' => Q (D.Φ 0 s w) (D.Φ 0 s w')) z z' =
      kernelComposition (vlasovMeasure f 0) P Q (D.Φ 0 s z) (D.Φ 0 s z') := by
  unfold kernelComposition
  haveI : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure D.base.limiting D.base.hT0 D.frame hs
  have hmeas_ψ := phi_backward_measurable D hs
  have hmeas_φ := phi_forward_measurable D hs
  -- measurability and boundedness of the integrand on `μ_s`
  have hint : Integrable (fun w : Phase =>
      P (D.Φ 0 s z) (D.Φ 0 s w) * Q (D.Φ 0 s w) (D.Φ 0 s z'))
      (vlasovMeasure f s) := by
    have hm : Measurable (fun w : Phase =>
        P (D.Φ 0 s z) (D.Φ 0 s w) * Q (D.Φ 0 s w) (D.Φ 0 s z')) := by
      have h1 : Measurable (fun w : Phase => P (D.Φ 0 s z) (D.Φ 0 s w)) :=
        hP.comp (measurable_const.prodMk (hmeas_ψ.comp measurable_id))
      have h2 : Measurable (fun w : Phase => Q (D.Φ 0 s w) (D.Φ 0 s z')) :=
        hQ.comp ((hmeas_ψ.comp measurable_id).prodMk measurable_const)
      exact h1.mul h2
    refine Integrable.of_bound hm.aestronglyMeasurable (CP * CQ) ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hPb _ _) (hQb _ _) (abs_nonneg _) hCP
  -- substitution `w = Φ_{s,0} y`
  have hsub := (D.frame.pushes_measure s hs).integral_comp
    (phi_forward_measurableEmbedding D hs)
    (fun w : Phase => P (D.Φ 0 s z) (D.Φ 0 s w) * Q (D.Φ 0 s w) (D.Φ 0 s z'))
  -- rewrite the pulled-back integrand
  have hpull : (fun y : Phase => P (D.Φ 0 s z) (D.Φ 0 s (D.Φ s 0 y)) *
        Q (D.Φ 0 s (D.Φ s 0 y)) (D.Φ 0 s z')) =
      fun y : Phase => P (D.Φ 0 s z) y * Q y (D.Φ 0 s z') := by
    funext y
    rw [phi_backward_phi_forward D hs y]
  rw [hpull] at hsub
  exact hsub.symm

end PullbackComposition


section TruncatedQuadratic

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- The fixed-frame difference kernel `T^a_s - T^d_s` of the truncated
quadratic form (the same one that appears in `exactCoulombProjectionKernel`). -/
noncomputable def truncatedDifferenceKernel (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (s : ℝ) :
    Phase → Phase → ℝ :=
  fun z z' => regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s z z' -
    regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z'

lemma exactCoulombBackwardQTruncated_eq_pullback (D : ExactCoulombSetup σ T0 χ f)
    {s : ℝ} (hs : s ∈ softTimeInterval T0) (N : ℕ) (z z' : Phase) :
    exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s z z' =
      truncatedDifferenceKernel D N s (D.Φ 0 s z) (D.Φ 0 s z') := by
  unfold exactCoulombBackwardQTruncated truncatedDifferenceKernel
    regularisedPulledBackKernel
  rw [phi_forward_phi_backward D hs z, phi_forward_phi_backward D hs z']

/-- The truncated backward quadratic kernel is the pullback along `Φ_{0,s}` of
the frozen projection kernel `exactCoulombProjectionKernel`. -/
theorem exactCoulombBackwardTruncatedQuadraticKernel_eq_pullback
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hT : T ≤ T0) {N : ℕ} (hN : 1 ≤ N)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc (0 : ℝ) T)
    (z z' : Phase) :
    exactCoulombBackwardTruncatedQuadraticKernel D N s t z z' =
      exactCoulombProjectionKernel D N s t (D.Φ 0 s z) (D.Φ 0 s z') := by
  have hT0 : 0 < T0 := D.base.hT0
  have hNpos : 0 < N := by omega
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
  have htT0 : t ∈ softTimeInterval T0 := ⟨ht.1, ht.2.trans hT⟩
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hΦ : SoftVlasovFrameFields T0 f D.Φ :=
    softVlasovFrameFields_of_isSoftVlasovFrameOn D.frame
  have ha_pos : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  have hd_pos : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  -- measurability and bounds
  have hPm : Measurable (Function.uncurry (D.ops.Pkernel N s t)) := by
    have hc := D.ops.Pkernel_phase_contDiff N s hsT0 t htT0
    exact hc.continuous.measurable
  have hQam : Measurable (Function.uncurry
      (regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s)) :=
    m14_reg_pulled_measurable hf hΦ hT0 hχ ha_pos hsT0
  have hQdm : Measurable (Function.uncurry
      (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s)) :=
    m14_reg_pulled_measurable hf hΦ hT0 hχ hd_pos hsT0
  have hQm : Measurable (Function.uncurry (truncatedDifferenceKernel D N s)) := by
    have hfun : Function.uncurry (truncatedDifferenceKernel D N s) =
        fun p : Phase × Phase =>
          regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s p.1 p.2 -
            regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s p.1 p.2 := rfl
    rw [hfun]
    exact hQam.sub hQdm
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  have hPb : ∀ z z', |D.ops.Pkernel N s t z z'| ≤ CP / softCutoffScale σ N :=
    fun z z' => hCP N hN s hsT0 t htT0 z z'
  obtain ⟨Ba, hBa0, hBa⟩ := m14_regPulled_bound hf hΦ hT0 hχ ha_pos
  obtain ⟨Bd, hBd0, hBd⟩ := m14_regPulled_bound hf hΦ hT0 hχ hd_pos
  have hQb : ∀ z z', |truncatedDifferenceKernel D N s z z'| ≤
      Ba * (exactTruncationScale N ^ (-2 : ℝ) + exactTruncationScale N ^ (-2 : ℝ)) +
        Bd * (softCutoffScale σ N ^ (-2 : ℝ) + softCutoffScale σ N ^ (-2 : ℝ)) := by
    intro z z'
    unfold truncatedDifferenceKernel
    calc |regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s z z' -
          regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z'|
        ≤ |regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s z z'| +
          |regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z'| :=
          abs_sub _ _
      _ ≤ Ba * (exactTruncationScale N ^ (-2 : ℝ) + exactTruncationScale N ^ (-2 : ℝ)) +
          Bd * (softCutoffScale σ N ^ (-2 : ℝ) + softCutoffScale σ N ^ (-2 : ℝ)) :=
          add_le_add (hBa s hsT0 z z') (hBd s hsT0 z z')
  have hQb0 : 0 ≤ Ba * (exactTruncationScale N ^ (-2 : ℝ) + exactTruncationScale N ^ (-2 : ℝ)) +
      Bd * (softCutoffScale σ N ^ (-2 : ℝ) + softCutoffScale σ N ^ (-2 : ℝ)) := by
    have h1 : 0 ≤ exactTruncationScale N ^ (-2 : ℝ) :=
      Real.rpow_nonneg (exactTruncationScale_nonneg N) _
    have h2 : 0 ≤ softCutoffScale σ N ^ (-2 : ℝ) :=
      Real.rpow_nonneg (softCutoffScale_nonneg σ N) _
    positivity
  -- `Qphys` equals the pullback of `Qfix`
  have hQphys : exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s =
      fun w w' => truncatedDifferenceKernel D N s (D.Φ 0 s w) (D.Φ 0 s w') := by
    funext w w'
    exact exactCoulombBackwardQTruncated_eq_pullback D hsT0 N w w'
  have htrans : transposedKernel (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s) =
      fun w w' => transposedKernel (truncatedDifferenceKernel D N s)
        (D.Φ 0 s w) (D.Φ 0 s w') := by
    funext w w'
    show exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s w' w =
      truncatedDifferenceKernel D N s (D.Φ 0 s w') (D.Φ 0 s w)
    exact exactCoulombBackwardQTruncated_eq_pullback D hsT0 N w' w
  have hQtrans_m : Measurable (Function.uncurry (transposedKernel (truncatedDifferenceKernel D N s))) := by
    have hfun : Function.uncurry (transposedKernel (truncatedDifferenceKernel D N s)) =
        (Function.uncurry (truncatedDifferenceKernel D N s)) ∘ Prod.swap := by
      funext p; rfl
    rw [hfun]
    exact hQm.comp measurable_swap
  have hCP' : 0 ≤ CP / softCutoffScale σ N := div_nonneg hCP0 hd_pos.le
  unfold exactCoulombBackwardTruncatedQuadraticKernel exactCoulombBackwardQuadraticKernelOf
  rw [hQphys]
  congr 1
  · exact kernelComposition_pullback D hsT0 hPm hQm hCP' hQb0 hPb hQb z z'
  · have htrans' : transposedKernel
        (fun w w' => truncatedDifferenceKernel D N s (D.Φ 0 s w) (D.Φ 0 s w')) =
        fun w w' => transposedKernel (truncatedDifferenceKernel D N s)
          (D.Φ 0 s w) (D.Φ 0 s w') := by
      funext w w'; rfl
    rw [htrans']
    exact kernelComposition_pullback D hsT0 hQtrans_m hPm hQb0 hCP'
      (fun z z' => hQb z' z) (fun z z' => by simpa using hPb z z') z z'

end TruncatedQuadratic


section TruncatedQuadraticHilbertSchmidt

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

lemma uncurry_truncatedDifferenceKernel_eq (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (s : ℝ) :
    Function.uncurry (truncatedDifferenceKernel D N s) =
      fun p : Phase × Phase =>
        regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s p.1 p.2 -
          regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s p.1 p.2 := rfl

lemma kernelHSSq_truncatedQuadratic_eq (D : ExactCoulombSetup σ T0 χ f)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) {N : ℕ} (hN : 1 ≤ N)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    kernelHSSq (vlasovMeasure f s)
        (exactCoulombBackwardTruncatedQuadraticKernel D N s t) =
      kernelHSSq (vlasovMeasure f 0) (exactCoulombProjectionKernel D N s t) := by
  have hT0 : 0 < T0 := D.base.hT0
  have hNpos : 0 < N := by omega
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
  have htT0 : t ∈ softTimeInterval T0 := ⟨ht.1, ht.2.trans hT⟩
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hΦ : SoftVlasovFrameFields T0 f D.Φ :=
    softVlasovFrameFields_of_isSoftVlasovFrameOn D.frame
  have ha_pos : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  have hd_pos : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    soft_isProbabilityMeasure_zero hf hT0
  haveI hprobs : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure hf hT0 D.frame hsT0
  -- measurability and bounds of `P` and `Qfix`
  have hPm : Measurable (Function.uncurry (D.ops.Pkernel N s t)) := by
    have hc := D.ops.Pkernel_phase_contDiff N s hsT0 t htT0
    exact hc.continuous.measurable
  have hQam : Measurable (Function.uncurry
      (regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s)) :=
    m14_reg_pulled_measurable hf hΦ hT0 hχ ha_pos hsT0
  have hQdm : Measurable (Function.uncurry
      (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s)) :=
    m14_reg_pulled_measurable hf hΦ hT0 hχ hd_pos hsT0
  have hQm : Measurable (Function.uncurry (truncatedDifferenceKernel D N s)) := by
    rw [uncurry_truncatedDifferenceKernel_eq]
    exact hQam.sub hQdm
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  have hPb : ∀ z z', |D.ops.Pkernel N s t z z'| ≤ CP / softCutoffScale σ N :=
    fun z z' => hCP N hN s hsT0 t htT0 z z'
  obtain ⟨Ba, hBa0, hBa⟩ := m14_regPulled_bound hf hΦ hT0 hχ ha_pos
  obtain ⟨Bd, hBd0, hBd⟩ := m14_regPulled_bound hf hΦ hT0 hχ hd_pos
  set CQ : ℝ := Ba * (exactTruncationScale N ^ (-2 : ℝ) + exactTruncationScale N ^ (-2 : ℝ)) +
    Bd * (softCutoffScale σ N ^ (-2 : ℝ) + softCutoffScale σ N ^ (-2 : ℝ)) with hCQdef
  have hCQ0 : 0 ≤ CQ := by
    have h1 : 0 ≤ exactTruncationScale N ^ (-2 : ℝ) :=
      Real.rpow_nonneg (exactTruncationScale_nonneg N) _
    have h2 : 0 ≤ softCutoffScale σ N ^ (-2 : ℝ) :=
      Real.rpow_nonneg (softCutoffScale_nonneg σ N) _
    positivity
  have hQb : ∀ z z', |truncatedDifferenceKernel D N s z z'| ≤ CQ := by
    intro z z'
    unfold truncatedDifferenceKernel
    calc |regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s z z' -
          regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z'|
        ≤ |regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s z z'| +
          |regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z'| :=
          abs_sub _ _
      _ ≤ CQ := by
          rw [hCQdef]
          exact add_le_add (hBa s hsT0 z z') (hBd s hsT0 z z')
  -- measurability of the fixed-frame projection kernel
  have hQfix_meas : Measurable (Function.uncurry (exactCoulombProjectionKernel D N s t)) := by
    unfold exactCoulombProjectionKernel
    have h1 := measurable_kernelComposition (μ := vlasovMeasure f 0) hPm hQm
    have hQtm : Measurable (Function.uncurry (transposedKernel (truncatedDifferenceKernel D N s))) := by
      have hfun : Function.uncurry (transposedKernel (truncatedDifferenceKernel D N s)) =
          (Function.uncurry (truncatedDifferenceKernel D N s)) ∘ Prod.swap := by
        funext p; rfl
      rw [hfun]
      exact hQm.comp measurable_swap
    have h2 := measurable_kernelComposition (μ := vlasovMeasure f 0) hQtm hPm
    have hsum := h1.add h2
    convert hsum using 1
    · funext p
      rfl
  have hQfix_bdd : ∃ C : ℝ, 0 ≤ C ∧
      ∀ z z', |exactCoulombProjectionKernel D N s t z z'| ≤ C := by
    have hPm' : Measurable (Function.uncurry (D.ops.Pkernel N s t)) := hPm
    have hQm' : Measurable (Function.uncurry (truncatedDifferenceKernel D N s)) := hQm
    have h1 := fun z z' => abs_kernelComposition_le (μ := vlasovMeasure f 0)
      hPm' hQm' (div_nonneg hCP0 hd_pos.le) hCQ0 hPb hQb z z'
    have hQtm : Measurable (Function.uncurry (transposedKernel (truncatedDifferenceKernel D N s))) := by
      have hfun : Function.uncurry (transposedKernel (truncatedDifferenceKernel D N s)) =
          (Function.uncurry (truncatedDifferenceKernel D N s)) ∘ Prod.swap := by
        funext p; rfl
      rw [hfun]
      exact hQm.comp measurable_swap
    have h2 := fun z z' => abs_kernelComposition_le (μ := vlasovMeasure f 0)
      hQtm hPm' hCQ0 (div_nonneg hCP0 hd_pos.le)
      (fun z z' => hQb z' z) (fun z z' => hPb z z') z z'
    refine ⟨2 * (CP / softCutoffScale σ N * CQ), by positivity, fun z z' => ?_⟩
    unfold exactCoulombProjectionKernel
    calc |kernelComposition (vlasovMeasure f 0) (D.ops.Pkernel N s t)
            (truncatedDifferenceKernel D N s) z z' +
          kernelComposition (vlasovMeasure f 0)
            (transposedKernel (truncatedDifferenceKernel D N s))
            (D.ops.Pkernel N s t) z z'|
        ≤ |kernelComposition (vlasovMeasure f 0) (D.ops.Pkernel N s t)
            (truncatedDifferenceKernel D N s) z z'| +
          |kernelComposition (vlasovMeasure f 0)
            (transposedKernel (truncatedDifferenceKernel D N s))
            (D.ops.Pkernel N s t) z z'| := abs_add_le _ _
      _ ≤ CP / softCutoffScale σ N * CQ + CQ * (CP / softCutoffScale σ N) :=
          add_le_add (h1 z z') (by simpa [mul_comm] using h2 z z')
      _ = 2 * (CP / softCutoffScale σ N * CQ) := by ring
  -- physical kernel is the pullback of the fixed kernel
  have hQfix_phys : Function.uncurry (exactCoulombBackwardTruncatedQuadraticKernel D N s t) =
      (Function.uncurry (exactCoulombProjectionKernel D N s t)) ∘
        (fun p : Phase × Phase => (D.Φ 0 s p.1, D.Φ 0 s p.2)) := by
    funext p
    exact exactCoulombBackwardTruncatedQuadraticKernel_eq_pullback D hT hN hs ht p.1 p.2
  -- bounds for the physical kernel
  obtain ⟨Cfix, hCfix0, hCfixb⟩ := hQfix_bdd
  have hQphys_bdd : ∀ z z',
      |exactCoulombBackwardTruncatedQuadraticKernel D N s t z z'| ≤ Cfix := by
    intro z z'
    rw [exactCoulombBackwardTruncatedQuadraticKernel_eq_pullback D hT hN hs ht z z']
    exact hCfixb _ _
  have hQphys_meas : AEStronglyMeasurable
      (Function.uncurry (exactCoulombBackwardTruncatedQuadraticKernel D N s t))
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
    have hmap_meas : Measurable (fun p : Phase × Phase => (D.Φ 0 s p.1, D.Φ 0 s p.2)) :=
      (phi_backward_measurable D hsT0).prodMap (phi_backward_measurable D hsT0)
    rw [hQfix_phys]
    exact (hQfix_meas.comp hmap_meas).aestronglyMeasurable
  have hQfix_meas' : AEStronglyMeasurable
      (Function.uncurry (exactCoulombProjectionKernel D N s t))
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    hQfix_meas.aestronglyMeasurable
  -- `kernelHSSq` as product integrals
  have hL := kernelHSSq_eq_integral_prod_ae (μ := vlasovMeasure f 0)
    hQfix_meas' ⟨Cfix, hCfix0, hCfixb⟩
  have hR := kernelHSSq_eq_integral_prod_ae (μ := vlasovMeasure f s)
    hQphys_meas ⟨Cfix, hCfix0, hQphys_bdd⟩
  rw [hL, hR]
  -- pushforward of the product measure
  have hmapB : MeasurePreserving (D.Φ 0 s) (vlasovMeasure f s) (vlasovMeasure f 0) :=
    D.frame.pushes_measure_backward s hsT0
  have hprod : MeasurePreserving (Prod.map (D.Φ 0 s) (D.Φ 0 s))
      ((vlasovMeasure f s).prod (vlasovMeasure f s))
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    hmapB.prod hmapB
  have hrange : Set.range (Prod.map (D.Φ 0 s) (D.Φ 0 s)) = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro ⟨a, b⟩
    refine ⟨(D.Φ s 0 a, D.Φ s 0 b), ?_⟩
    simp only [Prod.map_apply, phi_backward_phi_forward D hsT0 a,
      phi_backward_phi_forward D hsT0 b]
  have hemb : MeasurableEmbedding (Prod.map (D.Φ 0 s) (D.Φ 0 s)) := by
    refine MeasurableEmbedding.of_measurable_inverse
      ((phi_backward_measurable D hsT0).prodMap (phi_backward_measurable D hsT0))
      (by rw [hrange]; exact MeasurableSet.univ)
      ((phi_forward_measurable D hsT0).prodMap (phi_forward_measurable D hsT0)) ?_
    rintro ⟨a, b⟩
    simp only [Prod.map_apply, phi_forward_phi_backward D hsT0 a,
      phi_forward_phi_backward D hsT0 b]
  have hcomp := hprod.integral_comp hemb
    (fun q : Phase × Phase => (exactCoulombProjectionKernel D N s t q.1 q.2) ^ 2)
  -- the pulled-back integrand is the physical square
  have hpull : (fun p : Phase × Phase =>
      (exactCoulombProjectionKernel D N s t
        ((Prod.map (D.Φ 0 s) (D.Φ 0 s)) p).1
        ((Prod.map (D.Φ 0 s) (D.Φ 0 s)) p).2) ^ 2) =
      fun p : Phase × Phase =>
        (exactCoulombBackwardTruncatedQuadraticKernel D N s t p.1 p.2) ^ 2 := by
    funext p
    rw [exactCoulombBackwardTruncatedQuadraticKernel_eq_pullback D hT hN hs ht p.1 p.2]
    rfl
  rw [hpull] at hcomp
  exact hcomp

/-- **Hilbert–Schmidt bound for the physical truncated quadratic kernel**,
obtained from the frozen projection bound and the pullback identity. -/
theorem kernelHSSq_truncatedQuadratic_le (D : ExactCoulombSetup σ T0 χ f)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc (0 : ℝ) T,
        Real.sqrt (kernelHSSq (vlasovMeasure f s)
            (exactCoulombBackwardTruncatedQuadraticKernel D N s t)) ≤
          C * softCutoffScale σ N * Real.sqrt (softLogScale σ N) := by
  obtain ⟨C, hC0, hC⟩ := exactCoulomb_projection_bound_of_setup_closed D hTpos hT
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with N hN hN1
  intro s hs t ht
  rw [kernelHSSq_truncatedQuadratic_eq D hTpos hT hN1 hs ht]
  exact hN s hs t ht

end TruncatedQuadraticHilbertSchmidt


section PairAverageSecondMoment

/-- Second-moment bound for the pair average of a bounded, measurable,
pointwise symmetric and separately centred kernel under the product law:
`∫ (B_N(P))² dμ^{⊗N} ≤ ‖P‖_HS²`.  Immediate from
`secondMoment_pairKernelAverage`. -/
theorem pairKernelAverage_sq_integral_le_kernelHSSq {N : ℕ} (hN : 1 ≤ N)
    {μ : Measure Phase} [IsProbabilityMeasure μ] {P : Phase → Phase → ℝ}
    (hP_meas : Measurable (Function.uncurry P))
    (hP_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z z' : Phase, |P z z'| ≤ C)
    (hP_sym : IsPointwiseSymmetricKernel P)
    (hP_cent : IsSeparatelyCentredKernel μ P) :
    ∫ Z : Config N, (pairKernelAverage P Z) ^ 2 ∂(Measure.pi fun _ : Fin N => μ) ≤
      kernelHSSq μ P := by
  rw [secondMoment_pairKernelAverage hN hP_meas hP_bdd hP_sym hP_cent]
  have hHS0 : 0 ≤ kernelHSSq μ P := by
    unfold kernelHSSq
    exact integral_nonneg fun z => integral_nonneg fun z' => sq_nonneg _
  have hcoef : ((N : ℝ) - 1) / (2 * (N : ℝ)) ≤ 1 := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    rw [div_le_one (by positivity)]
    linarith
  calc ((N : ℝ) - 1) * kernelHSSq μ P / (2 * (N : ℝ))
      = (((N : ℝ) - 1) / (2 * (N : ℝ))) * kernelHSSq μ P := by ring
    _ ≤ 1 * kernelHSSq μ P :=
        mul_le_mul_of_nonneg_right hcoef hHS0
    _ = kernelHSSq μ P := one_mul _

end PairAverageSecondMoment


section QuadraticKernelBounds

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

lemma measurable_exactCoulombProjectionKernel (D : ExactCoulombSetup σ T0 χ f)
    {N : ℕ} (hN : 1 ≤ N) {s t : ℝ} (hs : s ∈ softTimeInterval T0)
    (ht : t ∈ softTimeInterval T0) :
    Measurable (Function.uncurry (exactCoulombProjectionKernel D N s t)) := by
  have hT0 : 0 < T0 := D.base.hT0
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hΦ : SoftVlasovFrameFields T0 f D.Φ :=
    softVlasovFrameFields_of_isSoftVlasovFrameOn D.frame
  have ha_pos : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  have hd_pos : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    soft_isProbabilityMeasure_zero hf hT0
  have hPm : Measurable (Function.uncurry (D.ops.Pkernel N s t)) :=
    (D.ops.Pkernel_phase_contDiff N s hs t ht).continuous.measurable
  have hQam : Measurable (Function.uncurry
      (regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s)) :=
    m14_reg_pulled_measurable hf hΦ hT0 hχ ha_pos hs
  have hQdm : Measurable (Function.uncurry
      (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s)) :=
    m14_reg_pulled_measurable hf hΦ hT0 hχ hd_pos hs
  have hQm : Measurable (Function.uncurry (truncatedDifferenceKernel D N s)) := by
    rw [uncurry_truncatedDifferenceKernel_eq]
    exact hQam.sub hQdm
  unfold exactCoulombProjectionKernel
  have h1 := measurable_kernelComposition (μ := vlasovMeasure f 0) hPm hQm
  have hQtm : Measurable (Function.uncurry (transposedKernel (truncatedDifferenceKernel D N s))) := by
    have hfun : Function.uncurry (transposedKernel (truncatedDifferenceKernel D N s)) =
        (Function.uncurry (truncatedDifferenceKernel D N s)) ∘ Prod.swap := by
      funext p; rfl
    rw [hfun]
    exact hQm.comp measurable_swap
  have h2 := measurable_kernelComposition (μ := vlasovMeasure f 0) hQtm hPm
  have hsum := h1.add h2
  convert hsum using 1
  funext p
  rfl

lemma bounded_exactCoulombProjectionKernel (D : ExactCoulombSetup σ T0 χ f)
    {N : ℕ} (hN : 1 ≤ N) {s t : ℝ} (hs : s ∈ softTimeInterval T0)
    (ht : t ∈ softTimeInterval T0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ z z', |exactCoulombProjectionKernel D N s t z z'| ≤ C := by
  have hT0 : 0 < T0 := D.base.hT0
  have hNpos : 0 < N := by omega
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hΦ : SoftVlasovFrameFields T0 f D.Φ :=
    softVlasovFrameFields_of_isSoftVlasovFrameOn D.frame
  have ha_pos : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  have hd_pos : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    soft_isProbabilityMeasure_zero hf hT0
  have hPm : Measurable (Function.uncurry (D.ops.Pkernel N s t)) :=
    (D.ops.Pkernel_phase_contDiff N s hs t ht).continuous.measurable
  have hQam : Measurable (Function.uncurry
      (regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s)) :=
    m14_reg_pulled_measurable hf hΦ hT0 hχ ha_pos hs
  have hQdm : Measurable (Function.uncurry
      (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s)) :=
    m14_reg_pulled_measurable hf hΦ hT0 hχ hd_pos hs
  have hQm : Measurable (Function.uncurry (truncatedDifferenceKernel D N s)) := by
    rw [uncurry_truncatedDifferenceKernel_eq]
    exact hQam.sub hQdm
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  have hPb : ∀ z z', |D.ops.Pkernel N s t z z'| ≤ CP / softCutoffScale σ N :=
    fun z z' => hCP N hN s hs t ht z z'
  obtain ⟨Ba, hBa0, hBa⟩ := m14_regPulled_bound hf hΦ hT0 hχ ha_pos
  obtain ⟨Bd, hBd0, hBd⟩ := m14_regPulled_bound hf hΦ hT0 hχ hd_pos
  set CQ : ℝ := Ba * (exactTruncationScale N ^ (-2 : ℝ) + exactTruncationScale N ^ (-2 : ℝ)) +
    Bd * (softCutoffScale σ N ^ (-2 : ℝ) + softCutoffScale σ N ^ (-2 : ℝ)) with hCQdef
  have hCQ0 : 0 ≤ CQ := by
    have h1 : 0 ≤ exactTruncationScale N ^ (-2 : ℝ) :=
      Real.rpow_nonneg (exactTruncationScale_nonneg N) _
    have h2 : 0 ≤ softCutoffScale σ N ^ (-2 : ℝ) :=
      Real.rpow_nonneg (softCutoffScale_nonneg σ N) _
    positivity
  have hQb : ∀ z z', |truncatedDifferenceKernel D N s z z'| ≤ CQ := by
    intro z z'
    unfold truncatedDifferenceKernel
    calc |regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s z z' -
          regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z'|
        ≤ |regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s z z'| +
          |regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z'| :=
          abs_sub _ _
      _ ≤ CQ := by
          rw [hCQdef]
          exact add_le_add (hBa s hs z z') (hBd s hs z z')
  have hQtm : Measurable (Function.uncurry (transposedKernel (truncatedDifferenceKernel D N s))) := by
    have hfun : Function.uncurry (transposedKernel (truncatedDifferenceKernel D N s)) =
        (Function.uncurry (truncatedDifferenceKernel D N s)) ∘ Prod.swap := by
      funext p; rfl
    rw [hfun]
    exact hQm.comp measurable_swap
  have h1 := fun z z' => abs_kernelComposition_le (μ := vlasovMeasure f 0)
    hPm hQm (div_nonneg hCP0 hd_pos.le) hCQ0 hPb hQb z z'
  have h2 := fun z z' => abs_kernelComposition_le (μ := vlasovMeasure f 0)
    hQtm hPm hCQ0 (div_nonneg hCP0 hd_pos.le)
    (fun z z' => hQb z' z) (fun z z' => hPb z z') z z'
  refine ⟨2 * (CP / softCutoffScale σ N * CQ), by positivity, fun z z' => ?_⟩
  unfold exactCoulombProjectionKernel
  calc |kernelComposition (vlasovMeasure f 0) (D.ops.Pkernel N s t)
          (truncatedDifferenceKernel D N s) z z' +
        kernelComposition (vlasovMeasure f 0)
          (transposedKernel (truncatedDifferenceKernel D N s))
          (D.ops.Pkernel N s t) z z'|
      ≤ |kernelComposition (vlasovMeasure f 0) (D.ops.Pkernel N s t)
          (truncatedDifferenceKernel D N s) z z'| +
        |kernelComposition (vlasovMeasure f 0)
          (transposedKernel (truncatedDifferenceKernel D N s))
          (D.ops.Pkernel N s t) z z'| := abs_add_le _ _
    _ ≤ CP / softCutoffScale σ N * CQ + CQ * (CP / softCutoffScale σ N) :=
        add_le_add (h1 z z') (by simpa [mul_comm] using h2 z z')
    _ = 2 * (CP / softCutoffScale σ N * CQ) := by ring

lemma measurable_exactCoulombBackwardTruncatedQuadraticKernel
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    {s t : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) :
    Measurable (Function.uncurry (exactCoulombBackwardTruncatedQuadraticKernel D N s t)) := by
  have hfix := measurable_exactCoulombProjectionKernel D hN hs ht
  have hψ := phi_backward_measurable D hs
  have hmap : Measurable (fun p : Phase × Phase =>
      (D.Φ 0 s p.1, D.Φ 0 s p.2)) := hψ.prodMap hψ
  have hcomp := hfix.comp hmap
  have hfun : Function.uncurry (exactCoulombBackwardTruncatedQuadraticKernel D N s t) =
      (Function.uncurry (exactCoulombProjectionKernel D N s t)) ∘
        (fun p : Phase × Phase => (D.Φ 0 s p.1, D.Φ 0 s p.2)) := by
    funext p
    exact exactCoulombBackwardTruncatedQuadraticKernel_eq_pullback D le_rfl hN
      ⟨hs.1, hs.2⟩ ⟨ht.1, ht.2⟩ p.1 p.2
  rw [hfun]
  exact hcomp

lemma bounded_exactCoulombBackwardTruncatedQuadraticKernel
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    {s t : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ z z', |exactCoulombBackwardTruncatedQuadraticKernel D N s t z z'| ≤ C := by
  obtain ⟨C, hC0, hCb⟩ := bounded_exactCoulombProjectionKernel D hN hs ht
  refine ⟨C, hC0, fun z z' => ?_⟩
  rw [exactCoulombBackwardTruncatedQuadraticKernel_eq_pullback D le_rfl hN
    ⟨hs.1, hs.2⟩ ⟨ht.1, ht.2⟩ z z']
  exact hCb _ _

end QuadraticKernelBounds

end RieszChaos.ProofsB
