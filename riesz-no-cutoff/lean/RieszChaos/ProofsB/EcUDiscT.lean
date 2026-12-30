module

public import RieszChaos.ProofsB.EcUFlow
public import RieszChaos.ProofsB.EcSQuadCont
public import RieszChaos.ProofsB.ECPairing2
public import RieszChaos.ProofsB.M3QuadMeasurable

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- Dominated continuity of `t ↦ ∫ G t w * h w ∂μ` with an integrable majorant `h`. -/
lemma ecu_cont_integral_int {μ : Measure Phase} [IsFiniteMeasure μ] {S : Set ℝ} {t0 : ℝ}
    (G : ℝ → Phase → ℝ) {C : ℝ} (hG : ∀ t ∈ S, ∀ w, |G t w| ≤ C)
    (hGm : ∀ t ∈ S, Measurable (G t)) (hGc : ∀ w, ContinuousWithinAt (fun t => G t w) S t0)
    (h : Phase → ℝ) (hh : Integrable h μ) :
    ContinuousWithinAt (fun t => ∫ w, G t w * h w ∂μ) S t0 := by
  refine continuousWithinAt_of_dominated (bound := fun w => C * |h w|) ?_ ?_ (hh.abs.const_mul C) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ((hGm t ht).aestronglyMeasurable).mul hh.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    refine ae_of_all _ (fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hG t ht w) (abs_nonneg _)
  · exact ae_of_all _ (fun w => (hGc w).mul continuousWithinAt_const)

/-- Dominated continuity of a double integral `∫ z, ∫ z', P t z z' * Q z z'` with `Q`
integrable on the product (no boundedness of `Q` needed). -/
lemma ecu_cont_pairing_int {μ : Measure Phase} [IsFiniteMeasure μ] {S : Set ℝ} {t0 : ℝ}
    (P : ℝ → Phase → Phase → ℝ) {C : ℝ} (hP : ∀ t ∈ S, ∀ z z', |P t z z'| ≤ C)
    (hPj : ∀ t ∈ S, Measurable (fun p : Phase × Phase => P t p.1 p.2))
    (hPc : ∀ z z', ContinuousWithinAt (fun t => P t z z') S t0)
    (Q : Phase → Phase → ℝ) (hQ : Integrable (fun p : Phase × Phase => Q p.1 p.2) (μ.prod μ)) :
    ContinuousWithinAt (fun t => ∫ z, (∫ z', P t z z' * Q z z' ∂μ) ∂μ) S t0 := by
  have hQz : ∀ᵐ z ∂μ, Integrable (fun z' => Q z z') μ := hQ.prod_right_ae
  have hH : Integrable (fun z => ∫ z', ‖Q z z'‖ ∂μ) μ := hQ.integral_norm_prod_left
  have hinner : ∀ t ∈ S, ∀ z, Integrable (fun z' => Q z z') μ →
      ‖∫ z', P t z z' * Q z z' ∂μ‖ ≤ C * ∫ z', ‖Q z z'‖ ∂μ := by
    intro t ht z hz
    have hbd : ∀ z', ‖P t z z' * Q z z'‖ ≤ C * ‖Q z z'‖ := fun z' => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hP t ht z z')
        (norm_nonneg _)
    have hmeasP : Measurable (fun z' => P t z z') :=
      (hPj t ht).comp (measurable_const.prodMk measurable_id)
    calc ‖∫ z', P t z z' * Q z z' ∂μ‖ ≤ ∫ z', ‖P t z z' * Q z z'‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z', C * ‖Q z z'‖ ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ (fun z' => norm_nonneg _))
            (hz.norm.const_mul C) (ae_of_all _ hbd)
      _ = C * ∫ z', ‖Q z z'‖ ∂μ := integral_const_mul _ _
  have hJt : ∀ t ∈ S, AEStronglyMeasurable
      (fun p : Phase × Phase => P t p.1 p.2 * Q p.1 p.2) (μ.prod μ) := fun t ht =>
    (hPj t ht).aestronglyMeasurable.mul hQ.aestronglyMeasurable
  refine continuousWithinAt_of_dominated (bound := fun z => C * ∫ z', ‖Q z z'‖ ∂μ)
    ?_ ?_ (hH.const_mul C) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hJt t ht).integral_prod_right'
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [hQz] with z hz
    exact hinner t ht z hz
  · filter_upwards [hQz] with z hz
    exact ecu_cont_integral_int (μ := μ) (S := S) (t0 := t0) (fun t w => P t z w)
      (C := C) (fun t ht w => hP t ht z w)
      (fun t ht => (hPj t ht).comp (measurable_const.prodMk measurable_id))
      (fun w => hPc z w) (fun w => Q z w) hz

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- Continuity in the terminal time of the discarded pairing term `DP(s,t)`. -/
lemma ecu_discPairing_cont {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs : s ∈ softTimeInterval T0) :
    ContinuousOn (fun t => exactCoulombDiscPairingTerm D N s t) (softTimeInterval T0) := by
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hΦ : IsSoftVlasovFrameOn T0 f D.Φ := D.frame
  have : IsProbabilityMeasure (vlasovMeasure f 0) := ec_isProbabilityMeasure_vlasovMeasure_zero D
  have hNpos : 0 < N := by omega
  have hd : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  obtain ⟨C1, hC10, hC1⟩ := exactCoulomb_cutoff_l1_bound hχ hf hT0 D.base.hσ0 hΦ
  obtain ⟨Cp, hCp0, hCp⟩ := D.ops.Pkernel_bounded
  have hQd : Integrable (fun p : Phase × Phase =>
      pulledBackKernel 2 f D.Φ s p.1 p.2 -
        regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s p.1 p.2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    integrable_uncurry_of_lintegral_abs_le (μ := vlasovMeasure f 0)
      (Q := fun z z' => pulledBackKernel 2 f D.Φ s z z' -
        regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z')
      (measurable_pulledBackKernel_diff_soft hχ hf hΦ hs hd.le) (hC1 N hN s hs)
  have hQab : Integrable (fun p : Phase × Phase => EcS.ecsQdiff D N s p.1 p.2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
    obtain ⟨Cq, hCq⟩ := EcS.ecsQdiff_bound D hN hs
    exact Integrable.mono' (integrable_const Cq)
      (EcS.ecsQdiff_meas D hN hs).aestronglyMeasurable
      (ae_of_all _ (fun p => by rw [Real.norm_eq_abs]; exact hCq p.1 p.2))
  have hQ1 : Integrable (fun p : Phase × Phase =>
      pulledBackKernel 2 f D.Φ s p.1 p.2 -
        regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s p.1 p.2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
    have e : (fun p : Phase × Phase =>
        pulledBackKernel 2 f D.Φ s p.1 p.2 -
          regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s p.1 p.2) =
        fun p => (pulledBackKernel 2 f D.Φ s p.1 p.2 -
          regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s p.1 p.2) -
          EcS.ecsQdiff D N s p.1 p.2 := by
      funext p; unfold EcS.ecsQdiff; ring
    rw [e]
    exact hQd.sub hQab
  have key : ∀ t0 ∈ softTimeInterval T0,
      ContinuousWithinAt (fun t => ∫ z, (∫ z', D.ops.Pkernel N s t z z' *
        (pulledBackKernel 2 f D.Φ s z z' -
          regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s z z') ∂vlasovMeasure f 0)
          ∂vlasovMeasure f 0) (softTimeInterval T0) t0 := by
    intro t0 ht0
    refine ecu_cont_pairing_int (μ := vlasovMeasure f 0) (S := softTimeInterval T0) (t0 := t0)
      (fun t z z' => D.ops.Pkernel N s t z z') (C := Cp / softCutoffScale σ N)
      (fun t ht z z' => hCp N hN s hs t ht z z')
      (fun t ht => (D.ops.Pkernel_phase_contDiff N s hs t ht).continuous.measurable)
      (fun z z' => (EcS.ecs_Pk_contOn_t D N hs z z') |>.continuousWithinAt ht0)
      (fun z z' => pulledBackKernel 2 f D.Φ s z z' -
        regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s z z') hQ1
  unfold exactCoulombDiscPairingTerm kernelPairing
  intro t0 ht0
  exact key t0 ht0

end RieszChaos.ProofsB
