module

public import RieszChaos.ProofsB.MaxwellLayer.MxzA
public import RieszChaos.ProofsB.MaxwellLayer.MxeB
public import RieszChaos.ProofsB.FlatCentring
public import RieszChaos.Proofs.Centring

/-! # The linearised interaction as the centred kernel of the score -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal
open RieszChaos.Proofs

namespace RieszChaos.ProofsB.Mxw

/-- The product of the score with a position-dependent vector field is integrable. -/
theorem mxz_score_integrable {T : ℝ} {f : ℝ → Phase → ℝ} (h : FlatProfile 2 T f) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) {G : Pos → Pos} (hGm : Measurable G)
    (hG : Integrable (fun x : Pos => ‖G x‖ * (1 + ‖x‖) ^ (-(4 : ℝ)))) :
    Integrable (fun z : Phase => ⟪velocityScore f t z, G z.1⟫_ℝ) (vlasovMeasure f t) := by
  rw [fc_vlasov_integrable h ht]
  obtain ⟨C1, hC10, hC1⟩ := fc_schwartz_decay_fderiv h.schwartz
  have hcD : Continuous (fderiv ℝ (f t)) :=
    (h.schwartz.contDiff t ht).continuous_fderiv (by simp)
  have e : (fun z : Phase => f t z • ⟪velocityScore f t z, G z.1⟫_ℝ) =
      fun z => fderiv ℝ (f t) z (0, G z.1) := by
    funext z
    rw [smul_eq_mul, fc_score_inner h ht z (G z.1)]
  rw [e]
  refine pr_integrable_of_G_bound (M := C1) hG ?_ hC10 ?_
  · have hmG : Measurable (fun z : Phase => ((0 : Pos), G z.1)) :=
      measurable_const.prodMk (hGm.comp measurable_fst)
    have hb : Continuous (fun p : (Phase →L[ℝ] ℝ) × Phase => p.1 p.2) :=
      isBoundedBilinearMap_apply.continuous
    exact (hb.measurable.comp (hcD.measurable.prodMk hmG)).aestronglyMeasurable
  · intro z
    have h0 : ‖((0 : Pos), G z.1)‖ = ‖G z.1‖ := by simp [Prod.norm_def]
    calc ‖fderiv ℝ (f t) z (0, G z.1)‖ ≤ ‖fderiv ℝ (f t) z‖ * ‖((0 : Pos), G z.1)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C1 * japaneseBracket z ^ (-(8 : ℝ))) * ‖G z.1‖ := by
          rw [h0]; exact mul_le_mul_of_nonneg_right (hC1 t ht z) (norm_nonneg _)
      _ = C1 * ‖G z.1‖ * japaneseBracket z ^ (-(8 : ℝ)) := by ring

theorem mxz_kernel : MxzKernel := by
  intro T f hp s hs
  have h := mxe_flat hp
  obtain ⟨Φ, hΦ⟩ := mxe_frame hp
  have hprob := mxe_prob hp hΦ hs
  have hα := mxe_isRieszExponent_two
  have hmass : ∀ r ∈ profileTimeInterval T, ∫ z : Phase, f r z = 1 :=
    fun r hr => fc_mass_one_of_frame h hΦ hr
  set μ := vlasovMeasure f s with hμ
  set K := linearisedKernel 2 f s with hK
  set g : Phase → ℝ := fun z => ⟪velocityScore f s z, rieszField 2 f s z.1⟫_ℝ with hg
  have hcen : IsSeparatelyCentredKernel μ K :=
    fc_linearisedKernel_separatelyCentred_of_mass h hα hmass hs
  have hrow : ∀ z, Integrable (fun z' => K z z') μ := fun z =>
    (fc_force_integrable h hs z.1).const_inner _
  have hEm := fc_field_measurable h hs
  have hcol : ∀ z', Integrable (fun z => K z z') μ := fun z' =>
    mxz_score_integrable h hs (G := fun x => rieszKernel 2 (x - z'.1) - rieszField 2 f s x)
      (((pr_rieszKernel_measurable 2).comp (measurable_id.sub_const _)).sub hEm)
      (fc_force_weight_integrable_of_mass h hα hmass hs z'.1)
  have hEw : Integrable (fun x : Pos => ‖rieszField 2 f s x‖ * (1 + ‖x‖) ^ (-(4 : ℝ))) := by
    obtain ⟨C, hC0, hC⟩ := fc_field_bounded_of_mass h hα hmass
    have hv : Integrable (fun x : Pos => (1 + ‖x‖) ^ (-(4 : ℝ))) (volume : Measure Pos) :=
      integrable_one_add_norm (μ := (volume : Measure Pos)) (r := 4) (by simp; norm_num)
    refine (hv.const_mul C).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact (hEm.norm.mul (by fun_prop)).aestronglyMeasurable
    · have h1 : 0 ≤ (1 + ‖x‖) ^ (-(4 : ℝ)) := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) h1)]
      exact mul_le_mul_of_nonneg_right (hC s hs x) h1
  have hgi : Integrable g μ := mxz_score_integrable h hs hEm hEw
  have hg0 : ∫ z, g z ∂μ = 0 := fc_velocity_centring h hs hEm hEw
  have hker : ∀ z z', ker (velocityScore f s) (rieszKernel 2) z z' =
      K z z' + K z' z + g z + g z' := by
    intro z z'
    have hodd : rieszKernel 2 (z'.1 - z.1) = -rieszKernel 2 (z.1 - z'.1) := by
      rw [← neg_sub, rieszKernel_neg]
    simp only [ker, hK, linearisedKernel, linearisedForceKernel, hg, position]
    rw [hodd, inner_sub_left, inner_sub_right, inner_sub_right, inner_neg_right]
    ring
  have h1 : ∀ z, ∫ w, ker (velocityScore f s) (rieszKernel 2) z w ∂μ = g z := by
    intro z
    simp_rw [hker]
    have e1 : ∫ w, (K z w + K w z + g z + g w) ∂μ =
        (∫ w, (K z w + K w z + g z) ∂μ) + ∫ w, g w ∂μ :=
      integral_add (((hrow z).add (hcol z)).add (integrable_const _)) hgi
    have e2 : ∫ w, (K z w + K w z + g z) ∂μ = (∫ w, (K z w + K w z) ∂μ) + ∫ _w, g z ∂μ :=
      integral_add ((hrow z).add (hcol z)) (integrable_const _)
    have e3 : ∫ w, (K z w + K w z) ∂μ = (∫ w, K z w ∂μ) + ∫ w, K w z ∂μ :=
      integral_add (hrow z) (hcol z)
    rw [e1, e2, e3, hcen.1 z, hcen.2 z, hg0]
    simp
  have h2 : ∀ z, ∫ w, ker (velocityScore f s) (rieszKernel 2) w z ∂μ = g z := by
    intro z
    rw [← h1 z]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [hker]; ring
  funext z z'
  unfold separatelyCentredKernel
  simp_rw [h1, h2, hg0]
  rw [hker]
  show K z z' + K z' z = _
  ring

end RieszChaos.ProofsB.Mxw
