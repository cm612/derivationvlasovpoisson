module
public import RieszChaos.ProofsB.Cut.OuterMixLog

public import RieszChaos.Proofs.Centring
public import RieszChaos.ProofsB.Cut.MovingScore

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory RieszChaos.Proofs
open scoped InnerProductSpace

/-- The discarded part has zero velocity mean against every allowed
spatial test, hence its pair kernel is separately centred. -/
theorem cut_outer_tail_centring {c : ℝ} (hc : 0 < c) {f : ℝ → Phase → ℝ} {t : ℝ}
    (hcd : ContDiff ℝ 2 (f t)) (hpos : ∀ z, 0 < f t z)
    {C C1 : ℝ} (hC0 : 0 ≤ C) (hC10 : 0 ≤ C1)
    (hCf : ∀ z, ‖f t z‖ ≤ C * japaneseBracket z ^ (-(8:ℝ)))
    (hC1 : ∀ z, ‖fderiv ℝ (f t) z‖ ≤ C1 * japaneseBracket z ^ (-(8:ℝ)))
    {G : Pos → Pos} (hGm : Measurable G)
    (hG : Integrable (fun x : Pos => ‖G x‖ * (1+‖x‖)^(-(4:ℝ)))) :
    ∫ z : Phase, ⟪cut_outer_tail_score c f t z,G z.1⟫_ℝ ∂vlasovMeasure f t = 0 := by
  unfold vlasovMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hcd.continuous.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  simp_rw [ENNReal.toReal_ofReal (le_of_lt (hpos _)), smul_eq_mul]
  let p := cut_outer_log c (f t)
  have hcd' := cut_outer_log_C2 hc hpos hcd
  have hb (z) := (cut_outer_log_size hc (hpos z).le).trans (hCf z)
  have hb' (z) := (cut_outer_log_grad hc (hpos z) (hcd.differentiable (by simp) z)).trans (hC1 z)
  have hD : Differentiable ℝ (p) := hcd'.differentiable (by simp)
  have hcD : Continuous (fderiv ℝ (p)) := hcd'.continuous_fderiv (by simp)
  have hmG : ∀ i : Fin 3, Measurable (fun z : Phase => (G z.1) i) := fun i =>
    (EuclideanSpace.proj i : Pos →L[ℝ] ℝ).continuous.measurable.comp (hGm.comp measurable_fst)
  have hint1 : ∀ i : Fin 3, Integrable (fun z : Phase => (G z.1) i * p z) := by
    intro i
    refine pr_integrable_of_G_bound (M := C) hG ?_ hC0 ?_
    · exact ((hmG i).mul hcd'.continuous.measurable).aestronglyMeasurable
    · intro z
      have h1 : ‖(G z.1) i‖ ≤ ‖G z.1‖ := PiLp.norm_apply_le _ _
      calc ‖(G z.1) i * p z‖ = ‖(G z.1) i‖ * ‖p z‖ := norm_mul _ _
        _ ≤ ‖G z.1‖ * (C * japaneseBracket z ^ (-(8 : ℝ))) :=
            mul_le_mul h1 (hb z) (norm_nonneg _) (norm_nonneg _)
        _ = C * ‖G z.1‖ * japaneseBracket z ^ (-(8 : ℝ)) := by ring
  have hint2 : ∀ i : Fin 3, Integrable (fun z : Phase =>
      (G z.1) i * fderiv ℝ (p) z (0, EuclideanSpace.single i 1)) := by
    intro i
    set K := ‖((0 : Pos), (EuclideanSpace.single i (1 : ℝ) : Pos))‖ with hKdef
    refine pr_integrable_of_G_bound (M := C1 * K) hG ?_ (mul_nonneg hC10 (norm_nonneg _)) ?_
    · exact ((hmG i).mul ((hcD.clm_apply continuous_const).measurable)).aestronglyMeasurable
    · intro z
      have h1 : ‖(G z.1) i‖ ≤ ‖G z.1‖ := PiLp.norm_apply_le _ _
      have h2 : ‖fderiv ℝ (p) z (0, EuclideanSpace.single i 1)‖ ≤
          (C1 * japaneseBracket z ^ (-(8 : ℝ))) * K := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        exact mul_le_mul (hb' z) le_rfl (norm_nonneg _)
          (mul_nonneg hC10 (Real.rpow_nonneg (le_trans zero_le_one (pr_jb_one_le z)) _))
      calc ‖(G z.1) i * fderiv ℝ (p) z (0, EuclideanSpace.single i 1)‖
          = ‖(G z.1) i‖ * ‖fderiv ℝ (p) z (0, EuclideanSpace.single i 1)‖ := norm_mul _ _
        _ ≤ ‖G z.1‖ * ((C1 * japaneseBracket z ^ (-(8 : ℝ))) * K) :=
            mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
        _ = C1 * K * ‖G z.1‖ * japaneseBracket z ^ (-(8 : ℝ)) := by ring
  have he (z : Phase) : f t z * ⟪cut_outer_tail_score c f t z, G z.1⟫_ℝ =
      ∑ i : Fin 3, (G z.1) i * fderiv ℝ p z (0, EuclideanSpace.single i 1) := by
    rw [cut_outer_tail_score_inner hc hpos hcd]
    exact pr_clm_expand ((fderiv ℝ p z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) (G z.1)
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hint2 i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact pr_integral_coeff_lineDeriv (c := fun z => (G z.1) i) (F := p)
    (dir := (0, EuclideanSpace.single i 1)) hD (fun z s => by simp) (hint1 i) (hint2 i)

end RieszChaos.ProofsB
