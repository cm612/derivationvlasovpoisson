module

public import RieszChaos.ProofsB.ZeroSub.ZskAdjoint

/-! # Extending density-space kernel operators to Lebesgue L² -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

variable {g : ℝ → Phase → ℝ} {t : ℝ}

/-- The integral operator acts by zero on the orthogonal complement of
the density-space embedding. -/
noncomputable def zskExtendOperator (hm : Measurable (g t)) (hn : ∀ z, 0 ≤ g t z)
    (A : Lp ℝ 2 (vlasovMeasure g t) →L[ℝ] Lp ℝ 2 (vlasovMeasure g t)) :
    Lp ℝ 2 (volume : Measure Phase) →L[ℝ] Lp ℝ 2 (volume : Measure Phase) :=
  let J := (zskDensityEmbedding hm hn).toContinuousLinearMap
  J ∘L A ∘L J†

/-- Conjugating a represented operator by the density-space isometry gives
exactly the lifted kernel on Lebesgue measure. -/
theorem zsk_extend_represents {K : Phase → Phase → ℝ}
    {A : Lp ℝ 2 (vlasovMeasure g t) →L[ℝ] Lp ℝ 2 (vlasovMeasure g t)}
    (hm : Measurable (g t)) (hn : ∀ z, 0 ≤ g t z) (hA : RepresentsIntegralOperator K A) :
    RepresentsIntegralOperator (fun z w => zsbLift (g t) K (z,w))
      (zskExtendOperator hm hn A) := by
  intro v
  let w := ((zskDensityEmbedding hm hn).toContinuousLinearMap†) v
  have hw : w =ᵐ[vlasovMeasure g t] fun z => v z / Real.sqrt (g t z) :=
    zsk_densityEmbedding_adjoint_ae hm hn v
  have hrow (z : Phase) : (∫ y, K z y * w y ∂vlasovMeasure g t) =
      ∫ y, Real.sqrt (g t y) * (K z y * v y) := by
    have hc : (∫ y, K z y * w y ∂vlasovMeasure g t) =
        ∫ y, K z y * (v y / Real.sqrt (g t y)) ∂vlasovMeasure g t :=
      integral_congr_ae (hw.mono fun y hy => congrArg (fun a : ℝ => K z y * a) hy)
    rw [hc, vlasovMeasure, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with y
    rw [ENNReal.toReal_ofReal (hn y)]
    simp only [smul_eq_mul]
    rcases eq_or_lt_of_le (hn y) with hy | hy
    · simp [← hy]
    · have hsq := Real.sq_sqrt (hn y)
      field_simp [(Real.sqrt_pos.2 hy).ne']
      linear_combination (K z y * v y) * (-hsq)
  filter_upwards [zsk_densityEmbedding_apply_ae hm hn (A w),
    zsk_density_ae hm (hA w)] with z hJ hrep
  change (zskDensityEmbedding hm hn (A w)) z = _
  rw [hJ]
  rcases eq_or_lt_of_le (hn z) with hz | hz
  · simp [zsbLift, ← hz]
  · rw [hrep hz, hrow, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [zsbLift, Real.sqrt_mul (hn z)]
    ring

#print axioms zskExtendOperator
#print axioms zsk_extend_represents

end RieszChaos.ProofsB
