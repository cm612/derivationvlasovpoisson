module

public import RieszChaos.ProofsB.VarSup.LocalContinuity
public import RieszChaos.ProofsB.VarSup.LocalForceMean
public import RieszChaos.ProofsB.VarSup.LocalVelocityMean

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set RieszChaos.Proofs
open scoped ENNReal NNReal InnerProduct InnerProductSpace

set_option maxHeartbeats 200000 in
/-- Construct the linearised propagator in the given local Vlasov frame. -/
theorem varSup_local_propagator {α T L H E S : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (h : VarSupLocal α T L H E S f) (hα : 2 < α ∧ α < 3)
    (hframe : IsVlasovFrame α T f Φ) (hC : ∀ t ∈ profileTimeInterval T, ContDiff ℝ 2 (f t))
    {C : ℝ} (hC0 : 0 ≤ C)
    (hD : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖fderiv ℝ (f t) z‖ ≤ C * japaneseBracket z ^ (-(8 : ℝ))) :
    ∃ D : LinearisedPropagatorData α T f, D.Φ = Φ := by
  let μ := vlasovMeasure f 0
  let : IsProbabilityMeasure μ := h.prob
  have hmeas t ht := (hC t ht).continuous.measurable
  have hex : ∀ t : ℝ, ∃ A : VarSupOp μ, t ∈ profileTimeInterval T →
      RepresentsIntegralOperator (pulledBackKernel α f Φ t) A ∧
        IsSchurKernel μ (pulledBackKernel α f Φ t) := by
    intro t
    by_cases ht : t ∈ profileTimeInterval T
    · obtain ⟨CR, hCR, hrow, hcol⟩ := varSup_pulled_bounds h hα hframe ht
      have hKm := varSup_pulled_meas h hframe ht
      have hrow' : ∀ᵐ x ∂μ, ∫⁻ y, ‖pulledBackKernel α f Φ t x y‖ₑ ∂μ ≤
          (CR.toNNReal : ENNReal) := ae_of_all _ fun x => by
        rw [ENNReal.coe_toNNReal hCR.ne]
        exact hrow x
      have hcol' : ∀ᵐ y ∂μ, ∫⁻ x, ‖pulledBackKernel α f Φ t x y‖ₑ ∂μ ≤
          (CR.toNNReal : ENNReal) := ae_of_all _ fun y => by
        rw [ENNReal.coe_toNNReal hCR.ne]
        exact hcol y
      obtain ⟨A, hA⟩ := pr_schur_exists_operator hKm hrow' hcol'
      exact ⟨A, fun _ => ⟨hA, hKm, ⟨CR.toNNReal, hrow'⟩, ⟨CR.toNNReal, hcol'⟩⟩⟩
    · exact ⟨0, fun ht' => (ht ht').elim⟩
  choose Tfam hTfam using hex
  have hrep : RepresentsPulledBackKernelsOn α f Φ (profileTimeInterval T) Tfam :=
    fun t ht => (hTfam t ht).1
  have hcont := varSup_pulled_continuous h hmeas hα hframe Tfam hrep
  obtain ⟨Ufam, hprop⟩ := exists_isLinearisedPropagator_proof
    (K := pulledBackKernel α f Φ) hrep hcont
  have hcentred : ∀ t ∈ profileTimeInterval T,
      IsSeparatelyCentredKernel (vlasovMeasure f t) (linearisedKernel α f t) := by
    intro t ht
    let : IsProbabilityMeasure (vlasovMeasure f t) :=
      hframe.isProbabilityMeasure_vlasovMeasure h.prob ht
    refine ⟨fun z => ?_, fun z' => ?_⟩
    · change (∫ (z' : Phase), ⟪velocityScore f t z,
          rieszKernel α (z.1 - z'.1) - rieszField α f t z.1⟫_ℝ ∂(vlasovMeasure f t)) = 0
      obtain ⟨hint, hzero⟩ := varSup_force_mean h hα hmeas ht z.1
      rw [integral_inner hint, hzero, inner_zero_right]
    · change (∫ (z : Phase), ⟪velocityScore f t z,
          rieszKernel α (z.1 - z'.1) - rieszField α f t z.1⟫_ℝ ∂(vlasovMeasure f t)) = 0
      have hfield : Continuous (fun x : Pos => rieszField α f t x) :=
        h.fieldc.comp_continuous (continuous_const.prodMk continuous_id)
          (fun _ => ⟨ht, mem_univ _⟩)
      have hGm : Measurable (fun x : Pos => rieszKernel α (x - z'.1) - rieszField α f t x) :=
        ((pr_rieszKernel_measurable α).comp (measurable_id.sub_const _)).sub hfield.measurable
      exact varSup_velocity_mean h ht (hC t ht) hC0 (hD t ht) hGm
        (varSup_force_weight h hα ht z'.1)
  exact ⟨{
    Φ := Φ
    Tfam := Tfam
    Ufam := Ufam
    frame := hframe
    T_continuous := hcont
    propagator := hprop
    kernel_centred := fun _ ht => pulledBackKernel_separatelyCentred_proof hframe hcentred ht
    kernel_schur := fun t ht => (hTfam t ht).2 }, rfl⟩

end RieszChaos.ProofsB
