module

public import RieszChaos.ProofsB.VarSup.LocalOperator
public import RieszChaos.Proofs.PulledBackContinuity2

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Proofs
open scoped InnerProduct InnerProductSpace

private theorem local_vlasov_integral {α T L H E S : ℝ} {f : ℝ → Phase → ℝ} (h : VarSupLocal α T L H E S f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T)
    (hC : ContDiff ℝ 2 (f t)) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (g : Phase → F) :
    ∫ z, g z ∂(vlasovMeasure f t) = ∫ z, f t z • g z ∂(volume : Measure Phase) := by
  unfold vlasovMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hC.continuous.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top) g]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (h.pos t ht z).le]

private theorem local_score_inner {α T L H E S : ℝ} {f : ℝ → Phase → ℝ} (h : VarSupLocal α T L H E S f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (hC : ContDiff ℝ 2 (f t)) (z : Phase) (w : Pos) :
    f t z * ⟪velocityScore f t z, w⟫_ℝ = fderiv ℝ (f t) z (0, w) := by
  have hne : f t z ≠ 0 := (h.pos t ht z).ne'
  have hd : Differentiable ℝ (f t) := hC.differentiable (by simp)
  have hφ : HasFDerivAt (fun u : Pos => (z.1, u)) (ContinuousLinearMap.inr ℝ Pos Pos) z.2 :=
    hasFDerivAt_prodMk_right z.1 z.2
  have hg : HasFDerivAt (fun u : Pos => f t (z.1, u))
      ((fderiv ℝ (f t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 :=
    (hd (z.1, z.2)).hasFDerivAt.comp z.2 hφ
  have hlog := hg.log (by simpa using hne)
  have hval : velocityScore f t z =
      (InnerProductSpace.toDual ℝ Pos).symm (fderiv ℝ (fun u : Pos => Real.log (f t (z.1, u))) z.2) := by
    unfold velocityScore gradient
    rw [ite_eq_right hne]
  rw [hval, InnerProductSpace.toDual_symm_apply, hlog.fderiv]
  change f t z * ((f t z)⁻¹ * fderiv ℝ (f t) z (0, w)) = fderiv ℝ (f t) z (0, w)
  field_simp

private theorem local_velocity_pointwise {α T L H E S : ℝ} {f : ℝ → Phase → ℝ} (h : VarSupLocal α T L H E S f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (hC : ContDiff ℝ 2 (f t)) (G : Pos → Pos) (z : Phase) :
    f t z * ⟪velocityScore f t z, G z.1⟫_ℝ =
      ∑ i : Fin 3, (G z.1) i * fderiv ℝ (f t) z (0, EuclideanSpace.single i 1) := by
  rw [local_score_inner h ht hC z (G z.1)]
  exact pr_clm_expand ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) (G z.1)

/-- The weighted mean of the velocity score against a position-dependent coefficient is zero. -/
theorem varSup_velocity_mean {α T L H E S : ℝ} {f : ℝ → Phase → ℝ} (h : VarSupLocal α T L H E S f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (hC : ContDiff ℝ 2 (f t)) {C : ℝ}
    (hC0 : 0 ≤ C) (hD : ∀ z : Phase, ‖fderiv ℝ (f t) z‖ ≤ C * japaneseBracket z ^ (-(8 : ℝ)))
    {G : Pos → Pos} (hGm : Measurable G)
    (hG : Integrable (fun x : Pos => ‖G x‖ * (1 + ‖x‖) ^ (-(4 : ℝ)))) :
    ∫ z : Phase, ⟪velocityScore f t z, G z.1⟫_ℝ ∂(vlasovMeasure f t) = 0 := by
  rw [local_vlasov_integral h ht hC]
  simp_rw [smul_eq_mul]
  have hDiff : Differentiable ℝ (f t) := hC.differentiable (by simp)
  have hcD : Continuous (fderiv ℝ (f t)) :=
    hC.continuous_fderiv (by simp)
  have hH0 : 0 ≤ H := (by positivity : 0 ≤ japaneseBracket (0 : Phase) ^ 8 * ‖f t 0‖).trans
    (h.decay t ht 0)
  have hCf (z : Phase) : ‖f t z‖ ≤ H * japaneseBracket z ^ (-(8 : ℝ)) := by
    have hz : 0 < japaneseBracket z := zero_lt_one.trans_le (pr_jb_one_le z)
    rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num, pr_rpow_neg_nat hz 8,
      ← div_eq_mul_inv, le_div_iff₀ (pow_pos hz 8), mul_comm]
    exact h.decay t ht z
  have hmG : ∀ i : Fin 3, Measurable (fun z : Phase => (G z.1) i) := fun i =>
    (EuclideanSpace.proj i : Pos →L[ℝ] ℝ).continuous.measurable.comp (hGm.comp measurable_fst)
  have hint1 : ∀ i : Fin 3, Integrable (fun z : Phase => (G z.1) i * f t z) := by
    intro i
    refine pr_integrable_of_G_bound (M := H) hG ?_ hH0 ?_
    · exact ((hmG i).mul hC.continuous.measurable).aestronglyMeasurable
    · intro z
      have h1 : ‖(G z.1) i‖ ≤ ‖G z.1‖ := PiLp.norm_apply_le _ _
      calc ‖(G z.1) i * f t z‖ = ‖(G z.1) i‖ * ‖f t z‖ := norm_mul _ _
        _ ≤ ‖G z.1‖ * (H * japaneseBracket z ^ (-(8 : ℝ))) :=
            mul_le_mul h1 (hCf z) (norm_nonneg _) (norm_nonneg _)
        _ = H * ‖G z.1‖ * japaneseBracket z ^ (-(8 : ℝ)) := by ring
  have hint2 : ∀ i : Fin 3, Integrable (fun z : Phase =>
      (G z.1) i * fderiv ℝ (f t) z (0, EuclideanSpace.single i 1)) := by
    intro i
    set K := ‖((0 : Pos), (EuclideanSpace.single i (1 : ℝ) : Pos))‖ with hKdef
    refine pr_integrable_of_G_bound (M := C * K) hG ?_ (mul_nonneg hC0 (norm_nonneg _)) ?_
    · exact ((hmG i).mul ((hcD.clm_apply continuous_const).measurable)).aestronglyMeasurable
    · intro z
      have h1 : ‖(G z.1) i‖ ≤ ‖G z.1‖ := PiLp.norm_apply_le _ _
      have h2 : ‖fderiv ℝ (f t) z (0, EuclideanSpace.single i 1)‖ ≤
          (C * japaneseBracket z ^ (-(8 : ℝ))) * K := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        exact mul_le_mul (hD z) le_rfl (norm_nonneg _)
          (mul_nonneg hC0 (Real.rpow_nonneg (le_trans zero_le_one (pr_jb_one_le z)) _))
      calc ‖(G z.1) i * fderiv ℝ (f t) z (0, EuclideanSpace.single i 1)‖
          = ‖(G z.1) i‖ * ‖fderiv ℝ (f t) z (0, EuclideanSpace.single i 1)‖ := norm_mul _ _
        _ ≤ ‖G z.1‖ * ((C * japaneseBracket z ^ (-(8 : ℝ))) * K) :=
            mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
        _ = C * K * ‖G z.1‖ * japaneseBracket z ^ (-(8 : ℝ)) := by ring
  simp_rw [local_velocity_pointwise h ht hC G]
  rw [integral_finsetSum _ (fun i _ => hint2 i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact pr_integral_coeff_lineDeriv (c := fun z => (G z.1) i) (F := f t)
    (dir := (0, EuclideanSpace.single i 1)) hDiff (fun z s => by simp) (hint1 i) (hint2 i)

end RieszChaos.ProofsB
