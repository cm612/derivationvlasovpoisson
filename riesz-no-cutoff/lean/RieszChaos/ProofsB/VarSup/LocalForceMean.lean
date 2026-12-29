module

public import RieszChaos.ProofsB.VarSup.LocalSpatial
public import RieszChaos.Proofs.PulledBackContinuity2

@[expose] public section

open MeasureTheory Set RieszChaos.Proofs

namespace RieszChaos.ProofsB

set_option maxHeartbeats 100000 in
/-- Under the local decay assumption, the Riesz force centred by its field has zero mean. -/
theorem varSup_force_mean {α T L H E S : ℝ} {f : ℝ → Phase → ℝ}
    (h : VarSupLocal α T L H E S f) (hα : 2 < α ∧ α < 3)
    (hmeas : ∀ t ∈ profileTimeInterval T, Measurable (f t))
    {t : ℝ} (ht : t ∈ profileTimeInterval T) [IsProbabilityMeasure (vlasovMeasure f t)] (x : Pos) :
    Integrable (fun z : Phase => rieszKernel α (x - z.1) - rieszField α f t x)
      (vlasovMeasure f t) ∧
      (∫ z : Phase, rieszKernel α (x - z.1) - rieszField α f t x ∂(vlasovMeasure f t)) = 0 := by
  let K (z : Phase) := rieszKernel α (x - z.1)
  have hKm : Measurable K :=
    (pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst)
  have hW : Integrable (fun y : Pos => ‖rieszKernel α (x - y)‖ * (1 + ‖y‖) ^ (-(4 : ℝ))) := by
    refine (pr_kernel_weight_integrable ⟨by linarith [hα.1], hα.2⟩ x).congr ?_
    exact Filter.Eventually.of_forall fun y => by
      dsimp only
      rw [← neg_sub y x, rieszKernel_neg, norm_neg]
  have hRawM : AEStronglyMeasurable (fun z : Phase => f t z • K z) (volume : Measure Phase) :=
    ((hmeas t ht).smul hKm).aestronglyMeasurable
  have hRaw : Integrable (fun z : Phase => f t z • K z) := by
    rw [← integrable_norm_iff hRawM]
    refine pr_integrable_of_G_bound (M := max H 0) hW
      hRawM.norm (le_max_right H 0) ?_
    intro z
    have hBracket := japaneseBracket_pos z
    have hDecay : ‖f t z‖ ≤ max H 0 * japaneseBracket z ^ (-(8 : ℝ)) := by
      rw [Real.rpow_neg hBracket.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, ← div_eq_mul_inv]
      exact (le_div_iff₀ (pow_pos hBracket _)).mpr (by
        rw [mul_comm]
        exact (h.decay t ht z).trans (le_max_left H 0))
    rw [norm_norm, norm_smul, ← mul_right_comm (max H 0)]
    exact mul_le_mul_of_nonneg_right hDecay (norm_nonneg (K z))
  have hDensity : Measurable (fun z : Phase => ENNReal.ofReal (f t z)) :=
    (hmeas t ht).ennreal_ofReal
  have hFinite : ∀ᵐ z ∂(volume : Measure Phase), ENNReal.ofReal (f t z) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hToReal : (fun z : Phase => (ENNReal.ofReal (f t z)).toReal • K z) = fun z => f t z • K z :=
    funext fun z => by rw [ENNReal.toReal_ofReal (h.pos t ht z).le]
  have hInt : Integrable K (vlasovMeasure f t) := by
    rw [vlasovMeasure, integrable_withDensity_iff_integrable_smul' hDensity hFinite, hToReal]
    exact hRaw
  have hMean : ∫ z, K z ∂(vlasovMeasure f t) = rieszField α f t x := by
    rw [vlasovMeasure, integral_withDensity_eq_integral_toReal_smul hDensity hFinite, hToReal]
    rw [Measure.volume_eq_prod, integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hRaw)]
    unfold rieszField
    congr 1
    funext y
    change ∫ v : Pos, f t (y, v) • rieszKernel α (x - y) =
      spatialDensity f t y • rieszKernel α (x - y)
    rw [spatialDensity, integral_smul_const]
  refine ⟨hInt.sub (integrable_const _), ?_⟩
  change ∫ z, K z - rieszField α f t x ∂(vlasovMeasure f t) = 0
  rw [integral_sub hInt (integrable_const _), hMean, integral_const, Measure.real_def, measure_univ]
  simp

set_option maxHeartbeats 100000 in
/-- The centred force is integrable against the spatial weight `(1 + ‖y‖)⁻⁴`. -/
theorem varSup_force_weight {α T L H E S : ℝ} {f : ℝ → Phase → ℝ}
    (h : VarSupLocal α T L H E S f) (hα : 2 < α ∧ α < 3)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    Integrable (fun y : Pos => ‖rieszKernel α (y - x) - rieszField α f t y‖ *
      (1 + ‖y‖) ^ (-(4 : ℝ))) := by
  have hF : Continuous (fun y : Pos => rieszField α f t y) :=
    h.fieldc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨ht, mem_univ _⟩)
  have hI := (pr_kernel_weight_integrable ⟨by linarith [hα.1], hα.2⟩ x).add
    (pr_ipow4_integrable.const_mul E)
  refine hI.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
  · refine ((((pr_rieszKernel_measurable α).comp (measurable_id.sub_const x)).sub
      hF.measurable).norm.mul ?_).aestronglyMeasurable
    exact (measurable_const.add measurable_norm).pow_const _
  · have hWeight : 0 ≤ (1 + ‖y‖) ^ (-(4 : ℝ)) := Real.rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hWeight)]
    show ‖rieszKernel α (y - x) - rieszField α f t y‖ * (1 + ‖y‖) ^ (-(4 : ℝ)) ≤
      ‖rieszKernel α (y - x)‖ * (1 + ‖y‖) ^ (-(4 : ℝ)) + E * (1 + ‖y‖) ^ (-(4 : ℝ))
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
      (add_le_add_right (h.field t ht (y, 0)) _)) hWeight

end RieszChaos.ProofsB
