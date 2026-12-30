module

public import RieszChaos.ProofsB.ZeroSub.ZsbCentre
public import RieszChaos.ProofsB.FlatCentring
public import RieszChaos.ProofsB.VarSup.ProcessData

/-! # Separate centering for regularized kernels of flat profiles -/

@[expose] public section

open MeasureTheory Set RieszChaos.Proofs
open scoped InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T R : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}

theorem zsc_reference_physical_centred (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    (hχ : SmoothCutoff χ) (hR : 0 < R) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    IsSeparatelyCentredKernel (vlasovMeasure f t) (regularisedLinearisedKernel α χ R f t) := by
  have hfc := (hf.schwartz.contDiff t ht).continuous
  have hfm := hfc.measurable
  have hfi := hf.classical.integrable t ht
  have hmass := fc_mass_one_of_frame hf hframe ht
  have hprob : ZerProbDens (f t) := ⟨hf.nonnegative t ht, hfi, hmass⟩
  let G := regularisedKernel α χ R
  let E := regularisedRieszField α χ R f t
  let K (x : Pos) (w : Phase) := G (x-w.1) - E x
  have hGm : Measurable G := pr_regKernel_measurable hχ hR
  have hGb (x : Pos) : ‖G x‖ ≤ R ^ (-α) := pr_regKernel_bound hα hχ hR x
  have hEm : Measurable E := by
    have hρ₀ : StronglyMeasurable (fun z : Pos × Pos => f t z) := hfc.stronglyMeasurable
    have hρ : StronglyMeasurable (spatialDensity f t) := hρ₀.integral_prod_right'
    have hF : StronglyMeasurable (fun p : Pos × Pos =>
        spatialDensity f t p.2 • G (p.1 - p.2)) :=
      (hρ.comp_measurable measurable_snd).smul
        (hGm.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable
    exact hF.integral_prod_right'.measurable
  have hKi (x : Pos) : Integrable (K x) (vlasovMeasure f t) := by
    rw [fc_vlasov_integrable hf ht]
    simp only [K, smul_sub]
    exact (zsb_reg_integrable hα hχ hR hprob hfm x).sub (hfi.smul_const _)
  have hKmean (x : Pos) : (∫ w, K x w ∂vlasovMeasure f t) = 0 := by
    rw [fc_vlasov_integral hf ht]
    simp only [K, smul_sub]
    rw [integral_sub (zsb_reg_integrable hα hχ hR hprob hfm x) (hfi.smul_const _),
      ← zsb_reg_integral hα hχ hR hprob hfm x, integral_smul_const, hmass, one_smul]
    exact sub_self _
  refine ⟨fun z => ?_, fun w => ?_⟩
  · change (∫ w, ⟪velocityScore f t z, K z.1 w⟫_ℝ ∂vlasovMeasure f t) = 0
    rw [integral_inner (hKi z.1), hKmean z.1, inner_zero_right]
  · change (∫ z : Phase, ⟪velocityScore f t z, K z.1 w⟫_ℝ ∂vlasovMeasure f t) = 0
    have hm : Measurable (fun x : Pos => K x w) :=
      (hGm.comp (measurable_id.sub_const _)).sub hEm
    have hb (x : Pos) : ‖K x w‖ ≤ R ^ (-α) + R ^ (-α) :=
      (norm_sub_le _ _).trans (add_le_add (hGb _) (zsb_reg_bound hα hχ hR hprob hfm x))
    exact fc_velocity_centring hf ht hm (pr_bounded_weight_integrable hm hb)

/-- Pull back the pointwise centered physical kernel through the
measure-preserving characteristic map. -/
theorem zsc_reference_kernel_centred (hα : IsRieszExponent α) (hf : FlatProfile α T f)
    (D : LinearisedData α T f) (hχ : SmoothCutoff χ) (hR : 0 < R) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    IsSeparatelyCentredKernel (vlasovMeasure f 0) (regularisedPulledBackKernel α χ R f D.Φ t) := by
  let Φ := D.Φ
  let K := regularisedLinearisedKernel α χ R f t
  have hcent := zsc_reference_physical_centred hα hf D.frame hχ hR ht
  have h0 := fc_zero_mem hf
  have hid := D.frame.characteristics.identity
  have hcomp := D.frame.characteristics.composition
  have hleft (z : Phase) : Φ 0 t (Φ t 0 z) = z :=
    (hcomp 0 h0 t ht 0 h0 z).trans (hid 0 h0 z)
  have hright (z : Phase) : Φ t 0 (Φ 0 t z) = z :=
    (hcomp t ht 0 h0 t ht z).trans (hid t ht z)
  have hrange : Set.range (Φ t 0) = Set.univ :=
    Set.eq_univ_of_forall fun z => ⟨Φ 0 t z, hright z⟩
  have hpm := D.frame.pushes_measure t ht
  have he : MeasurableEmbedding (Φ t 0) := MeasurableEmbedding.of_measurable_inverse
    hpm.measurable (by rw [hrange]; exact MeasurableSet.univ)
    (D.frame.pushes_measure_backward t ht).measurable hleft
  refine ⟨fun z => ?_, fun w => ?_⟩
  · change (∫ w, K (Φ t 0 z) (Φ t 0 w) ∂vlasovMeasure f 0) = 0
    exact (hpm.integral_comp he (fun w => K (Φ t 0 z) w)).trans (hcent.1 _)
  · change (∫ z, K (Φ t 0 z) (Φ t 0 w) ∂vlasovMeasure f 0) = 0
    exact (hpm.integral_comp he (fun z => K z (Φ t 0 w))).trans (hcent.2 _)

#print axioms zsc_reference_physical_centred
#print axioms zsc_reference_kernel_centred

end RieszChaos.ProofsB
