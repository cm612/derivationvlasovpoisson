module

public import RieszChaos.ProofsB.ZeroSub.ZskEmbedding

/-! # The adjoint of the density-space embedding -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

variable {g : ℝ → Phase → ℝ} {t : ℝ}

theorem zsk_density_div_memLp (hm : Measurable (g t)) (hn : ∀ z, 0 ≤ g t z)
    (v : Lp ℝ 2 (volume : Measure Phase)) :
    MemLp (fun z => v z / Real.sqrt (g t z)) 2 (vlasovMeasure g t) := by
  have hd : Measurable (fun z => v z / Real.sqrt (g t z)) :=
    (Lp.stronglyMeasurable v).measurable.div (Real.continuous_sqrt.measurable.comp hm)
  have hscaled : Measurable (fun z => Real.sqrt (g t z) * (v z / Real.sqrt (g t z))) :=
    (Real.continuous_sqrt.measurable.comp hm).mul hd
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num), ← zsk_density_eLpNorm hm hn hd]
  refine (eLpNorm_mono hscaled.aestronglyMeasurable (g := fun z => v z) fun z => ?_).trans_lt
    (Lp.eLpNorm_lt_top v)
  rcases eq_or_lt_of_le (hn z) with hz | hz
  · simp [← hz]
  · rw [show Real.sqrt (g t z) * (v z / Real.sqrt (g t z)) = v z by
        field_simp [(Real.sqrt_pos.2 hz).ne']]
  
/-- The adjoint divides by the square root on the positive-density support.
The formula is an equality in the density measure. -/
theorem zsk_densityEmbedding_adjoint_ae (hm : Measurable (g t)) (hn : ∀ z, 0 ≤ g t z)
    (v : Lp ℝ 2 (volume : Measure Phase)) :
    ((zskDensityEmbedding hm hn).toContinuousLinearMap†) v =ᵐ[vlasovMeasure g t]
      fun z => v z / Real.sqrt (g t z) := by
  let w := (zsk_density_div_memLp hm hn v).toLp _
  have hw : w =ᵐ[vlasovMeasure g t] fun z => v z / Real.sqrt (g t z) :=
    (zsk_density_div_memLp hm hn v).coeFn_toLp
  suffices ((zskDensityEmbedding hm hn).toContinuousLinearMap†) v = w by rw [this]; exact hw
  apply ext_inner_right ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def, L2.inner_def]
  have hwEq : (∫ z, ⟪w z, u z⟫_ℝ ∂vlasovMeasure g t) =
      ∫ z, ⟪v z / Real.sqrt (g t z), u z⟫_ℝ ∂vlasovMeasure g t :=
    integral_congr_ae (hw.mono fun z hz => by
      simpa only using congrArg (fun a : ℝ => ⟪a, u z⟫_ℝ) hz)
  have hJ : (∫ z, ⟪v z, ((zskDensityEmbedding hm hn).toContinuousLinearMap u) z⟫_ℝ) =
      ∫ z, ⟪v z, Real.sqrt (g t z) * u z⟫_ℝ :=
    integral_congr_ae ((zsk_densityEmbedding_apply_ae hm hn u).mono fun z hz => by
      change ⟪v z, (zskDensityEmbedding hm hn u) z⟫_ℝ = _
      rw [hz])
  rw [hwEq, hJ]
  change (∫ z, ⟪v z, Real.sqrt (g t z) * u z⟫_ℝ) =
    ∫ z, ⟪v z / Real.sqrt (g t z), u z⟫_ℝ ∂volume.withDensity (fun z => ENNReal.ofReal (g t z))
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (hn z)]
  simp only [Real.inner_apply, smul_eq_mul]
  rcases eq_or_lt_of_le (hn z) with hz | hz
  · simp [← hz]
  · have hsq := Real.sq_sqrt (hn z)
    field_simp [(Real.sqrt_pos.2 hz).ne']
    linear_combination (v z * u z) * hsq

#print axioms zsk_density_div_memLp
#print axioms zsk_densityEmbedding_adjoint_ae

end RieszChaos.ProofsB
