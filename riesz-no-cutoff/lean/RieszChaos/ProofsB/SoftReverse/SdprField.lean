module

public import RieszChaos.ProofsB.SoftReverse.SdprKer
public import RieszChaos.ProofsB.SoftReverse.SdkCen2

/-! # Change of variables for the regularised field (prefix `sdpr_`)

For a density `g t` with a characteristic family whose time-`t` push-forward of the initial
measure is `vlasovMeasure g t`, the field `∫ spatialDensity g t y • G (x - y) dy` of a bounded
measurable kernel `G` is the average `∫ G (x - X_t w) dμ_0(w)` of the characteristic positions. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.SoftUniform

theorem sdpr_field_cov {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {t : ℝ}
    (hnn : ∀ z : Phase, 0 ≤ g t z) (hint : Integrable (g t) (volume : Measure Phase))
    (hpm : MeasurePreserving (Φ t 0) (vlasovMeasure g 0) (vlasovMeasure g t))
    {G : Pos → Pos} (hGm : Measurable G) {M : ℝ} (hGb : ∀ y, ‖G y‖ ≤ M) (x : Pos) :
    ∫ y : Pos, spatialDensity g t y • G (x - y) =
      ∫ w : Phase, G (x - position (Φ t 0 w)) ∂(vlasovMeasure g 0) := by
  have hHm : Measurable (fun z : Phase => G (x - z.1)) :=
    hGm.comp (measurable_const.sub measurable_fst)
  have hF : Integrable (fun z : Phase => g t z • G (x - z.1)) (volume : Measure Phase) := by
    refine Integrable.mono' (hint.norm.const_mul M) ?_ (Filter.Eventually.of_forall fun z => ?_)
    · exact hint.aestronglyMeasurable.smul hHm.aestronglyMeasurable
    · rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (hGb _) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hstep1 : ∫ z : Phase, g t z • G (x - z.1) = ∫ y : Pos, spatialDensity g t y • G (x - y) := by
    have hF' : Integrable (fun z : Phase => g t z • G (x - z.1))
        ((volume : Measure Pos).prod (volume : Measure Pos)) := by
      rw [← Measure.volume_eq_prod]; exact hF
    rw [Measure.volume_eq_prod, integral_prod _ hF']
    congr 1
    funext y
    simp only [spatialDensity]
    exact integral_smul_const _ _
  have hae : AEMeasurable (fun z : Phase => (g t z).toNNReal) (volume : Measure Phase) :=
    hint.aestronglyMeasurable.aemeasurable.real_toNNReal
  have hstep2 : ∫ z : Phase, G (x - z.1) ∂(vlasovMeasure g t) =
      ∫ z : Phase, g t z • G (x - z.1) := by
    unfold vlasovMeasure
    refine (integral_withDensity_eq_integral_smul₀ hae (fun z : Phase => G (x - z.1))).trans ?_
    congr 1
    funext z
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hnn z)]
  have hstep3 : ∫ z : Phase, G (x - z.1) ∂(vlasovMeasure g t) =
      ∫ w : Phase, G (x - position (Φ t 0 w)) ∂(vlasovMeasure g 0) := by
    rw [← hpm.map_eq]
    exact integral_map hpm.measurable.aemeasurable hHm.aestronglyMeasurable
  rw [← hstep1, ← hstep2, hstep3]

/-- The regularised field as an average over the initial measure. -/
theorem sdpr_regField_cov {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {t : ℝ} (χ : ℝ → ℝ)
    (d : ℝ) (hnn : ∀ z : Phase, 0 ≤ g t z) (hint : Integrable (g t) (volume : Measure Phase))
    (hpm : MeasurePreserving (Φ t 0) (vlasovMeasure g 0) (vlasovMeasure g t))
    {M : ℝ} (hKb : ∀ y : Pos, ‖regularisedKernel 2 χ d y‖ ≤ M)
    (hKm : Measurable (regularisedKernel 2 χ d)) (x : Pos) :
    regularisedRieszField 2 χ d g t x =
      ∫ w : Phase, regularisedKernel 2 χ d (x - position (Φ t 0 w)) ∂(vlasovMeasure g 0) :=
  sdpr_field_cov hnn hint hpm hKm hKb x

end RieszChaos.ProofsB
