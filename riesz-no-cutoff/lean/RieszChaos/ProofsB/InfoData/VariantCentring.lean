module
public import RieszChaos.ProofsB.InfoData.VariantFieldFubini
public import RieszChaos.ProofsB.InfoData.VariantLinearisedKernel

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Topology Set RieszChaos.Proofs
open scoped InnerProductSpace RealInnerProductSpace

theorem w1_variant_vlasov_integral {f : ℝ → Phase → ℝ} {t : ℝ}
    (hp : ∀ z,0≤f t z) (hm : Measurable (f t)) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (g : Phase → E) :
    ∫ z, g z ∂(vlasovMeasure f t) = ∫ z, f t z • g z ∂(volume : Measure Phase) := by
  unfold vlasovMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top) g]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (hp z)]

/-- Integrability with respect to `f_t dz` is integrability of `f_t • g`. -/
theorem w1_variant_vlasov_integrable {f : ℝ → Phase → ℝ} {t : ℝ}
    (hp : ∀ z,0≤f t z) (hm : Measurable (f t)) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : Phase → E) :
    Integrable g (vlasovMeasure f t) ↔ Integrable (fun z => f t z • g z) (volume : Measure Phase) := by
  unfold vlasovMeasure
  rw [integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  have e : (fun z => (ENNReal.ofReal (f t z)).toReal • g z) = fun z => f t z • g z :=
    funext fun z => by rw [ENNReal.toReal_ofReal (hp z)]
  rw [e]

theorem w1_variant_general_score_inner {f : ℝ → Phase → ℝ} {t : ℝ}
    (hp : ∀ z,0<f t z) (hd : Differentiable ℝ (f t)) (z : Phase) (w : Pos) :
    f t z * ⟪velocityScore f t z, w⟫_ℝ = fderiv ℝ (f t) z (0, w) := by
  have hne : f t z ≠ 0 := (hp z).ne'
  have hφ : HasFDerivAt (fun u : Pos => (z.1, u)) (ContinuousLinearMap.inr ℝ Pos Pos) z.2 :=
    hasFDerivAt_prodMk_right z.1 z.2
  have hg : HasFDerivAt (fun u : Pos => f t (z.1, u))
      ((fderiv ℝ (f t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 :=
    (hd (z.1, z.2)).hasFDerivAt.comp z.2 hφ
  have hlog := hg.log (by simpa using hne)
  have hval : velocityScore f t z =
      (InnerProductSpace.toDual ℝ Pos).symm (fderiv ℝ (fun u : Pos => Real.log (f t (z.1, u))) z.2) := by
    unfold velocityScore gradient
    rw [if_neg hne]
  rw [hval, InnerProductSpace.toDual_symm_apply, hlog.fderiv]
  change f t z * ((f t z)⁻¹ * fderiv ℝ (f t) z (0, w)) = fderiv ℝ (f t) z (0, w)
  field_simp

theorem w1_variant_linearised_mean_second {α ρ T : ℝ} {χ : ℝ→ℝ} {f : ℝ → Phase → ℝ}
    (hχ : VariantTailCutoff χ) (hα : 1<α) (hρ : 0≤ρ) (h : IsVariantClassicalVlasovOn α ρ χ T f)
    {t : ℝ} (ht : t ∈ fixedTimeInterval T) (hp : ∀ z,0≤f t z) (hm : Measurable (f t)) (hmass : ∫ z,f t z=1) (x : Pos) :
    ∫ z' : Phase, (variantKernel α ρ χ (x - z'.1) - variantRieszField α ρ χ f t x) ∂(vlasovMeasure f t) = 0 := by
  have hK : Integrable (fun z' : Phase => variantKernel α ρ χ (x - z'.1) - variantRieszField α ρ χ f t x)
      (vlasovMeasure f t) := by
    rw [w1_variant_vlasov_integrable hp hm]
    have e : (fun z' : Phase => f t z' • (variantKernel α ρ χ (x - z'.1) - variantRieszField α ρ χ f t x)) =
        fun z' => f t z' • variantKernel α ρ χ (x - z'.1) - f t z' • variantRieszField α ρ χ f t x := by
      funext z'; rw [smul_sub]
    rw [e]
    exact (w1_variant_phase_kernel_integrable hχ hα hρ h ht hp hm x).sub ((h.integrable t ht).smul_const _)
  rw [w1_variant_vlasov_integral hp hm]
  have e : (fun z' : Phase => f t z' • (variantKernel α ρ χ (x - z'.1) - variantRieszField α ρ χ f t x)) =
      fun z' => f t z' • variantKernel α ρ χ (x - z'.1) - f t z' • variantRieszField α ρ χ f t x := by
    funext z'; rw [smul_sub]
  rw [e, integral_sub (w1_variant_phase_kernel_integrable hχ hα hρ h ht hp hm x) ((h.integrable t ht).smul_const _),
    w1_variant_phase_field_fubini hχ hα hρ h ht hp hm x, integral_smul_const, hmass, one_smul, sub_self]

theorem w1_variant_velocity_centring {f : ℝ → Phase → ℝ} {t : ℝ}
    (hp : ∀ z,0<f t z) (hcd : ContDiff ℝ 2 (f t))
    (C C1 : ℝ) (hC0 : 0≤C) (hC10 : 0≤C1)
    (hCf : ∀ z,‖f t z‖≤C*japaneseBracket z ^ (-(8:ℝ)))
    (hC1 : ∀ z,‖fderiv ℝ (f t) z‖≤C1*japaneseBracket z ^ (-(8:ℝ))) {G : Pos → Pos} (hGm : Measurable G)
    (hG : Integrable (fun x : Pos => ‖G x‖ * (1 + ‖x‖) ^ (-(4 : ℝ)))) :
    ∫ z : Phase, ⟪velocityScore f t z, G z.1⟫_ℝ ∂(vlasovMeasure f t) = 0 := by
  rw [w1_variant_vlasov_integral (fun z=>(hp z).le) hcd.continuous.measurable]
  simp_rw [smul_eq_mul]
  have hD : Differentiable ℝ (f t) := hcd.differentiable (by simp)
  have hcD : Continuous (fderiv ℝ (f t)) :=
    hcd.continuous_fderiv (by simp)
  have hmG : ∀ i : Fin 3, Measurable (fun z : Phase => (G z.1) i) := fun i =>
    (EuclideanSpace.proj i : Pos →L[ℝ] ℝ).continuous.measurable.comp (hGm.comp measurable_fst)
  have hint1 : ∀ i : Fin 3, Integrable (fun z : Phase => (G z.1) i * f t z) := by
    intro i
    refine pr_integrable_of_G_bound (M := C) hG ?_ hC0 ?_
    · exact ((hmG i).mul hcd.continuous.measurable).aestronglyMeasurable
    · intro z
      have h1 : ‖(G z.1) i‖ ≤ ‖G z.1‖ := PiLp.norm_apply_le _ _
      calc ‖(G z.1) i * f t z‖ = ‖(G z.1) i‖ * ‖f t z‖ := norm_mul _ _
        _ ≤ ‖G z.1‖ * (C * japaneseBracket z ^ (-(8 : ℝ))) :=
            mul_le_mul h1 (hCf z) (norm_nonneg _) (norm_nonneg _)
        _ = C * ‖G z.1‖ * japaneseBracket z ^ (-(8 : ℝ)) := by ring
  have hint2 : ∀ i : Fin 3, Integrable (fun z : Phase =>
      (G z.1) i * fderiv ℝ (f t) z (0, EuclideanSpace.single i 1)) := by
    intro i
    set K := ‖((0 : Pos), (EuclideanSpace.single i (1 : ℝ) : Pos))‖ with hKdef
    refine pr_integrable_of_G_bound (M := C1 * K) hG ?_ (mul_nonneg hC10 (norm_nonneg _)) ?_
    · exact ((hmG i).mul ((hcD.clm_apply continuous_const).measurable)).aestronglyMeasurable
    · intro z
      have h1 : ‖(G z.1) i‖ ≤ ‖G z.1‖ := PiLp.norm_apply_le _ _
      have h2 : ‖fderiv ℝ (f t) z (0, EuclideanSpace.single i 1)‖ ≤
          (C1 * japaneseBracket z ^ (-(8 : ℝ))) * K := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        exact mul_le_mul (hC1 z) le_rfl (norm_nonneg _)
          (mul_nonneg hC10 (Real.rpow_nonneg (le_trans zero_le_one (pr_jb_one_le z)) _))
      calc ‖(G z.1) i * fderiv ℝ (f t) z (0, EuclideanSpace.single i 1)‖
          = ‖(G z.1) i‖ * ‖fderiv ℝ (f t) z (0, EuclideanSpace.single i 1)‖ := norm_mul _ _
        _ ≤ ‖G z.1‖ * ((C1 * japaneseBracket z ^ (-(8 : ℝ))) * K) :=
            mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
        _ = C1 * K * ‖G z.1‖ * japaneseBracket z ^ (-(8 : ℝ)) := by ring
  have he (z : Phase) : f t z * ⟪velocityScore f t z, G z.1⟫_ℝ =
      ∑ i : Fin 3, (G z.1) i * fderiv ℝ (f t) z (0, EuclideanSpace.single i 1) := by
    rw [w1_variant_general_score_inner hp hD]
    exact pr_clm_expand ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) (G z.1)
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hint2 i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact pr_integral_coeff_lineDeriv (c := fun z => (G z.1) i) (F := f t)
    (dir := (0, EuclideanSpace.single i 1)) hD (fun z s => by simp) (hint1 i) (hint2 i)


end RieszChaos.ProofsB
