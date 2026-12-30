module

public import RieszChaos.ProofsB.SoftReverse.SdkCen1

/-! # Centring of the regularised linearised kernel at a fixed time (prefix `sdk_`) -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.SoftUniform

lemma sdk_velocity_pointwise {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {t : ℝ} (ht : t ∈ softTimeInterval T)
    (G : Pos → Pos) (z : Phase) :
    g t z * ⟪velocityScore g t z, G z.1⟫_ℝ =
      ∑ i : Fin 3, (G z.1) i * fderiv ℝ (g t) z (0, EuclideanSpace.single i 1) := by
  rw [sdk_score_inner hD ht z (G z.1)]
  exact pr_clm_expand ((fderiv ℝ (g t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) (G z.1)

/-- The velocity integration by parts: `∫ ⟪ψ_t(z), G(x)⟫ dμ_t = 0` for a function of the position. -/
lemma sdk_velocity_centring {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {t : ℝ} (ht : t ∈ softTimeInterval T)
    {G : Pos → Pos} (hGm : Measurable G)
    (hG : Integrable (fun x : Pos => ‖G x‖ * (1 + ‖x‖) ^ (-(4 : ℝ)))) :
    ∫ z : Phase, ⟪velocityScore g t z, G z.1⟫_ℝ ∂(vlasovMeasure g t) = 0 := by
  rw [sdk_vlasov_integral hD ht]
  simp_rw [smul_eq_mul]
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hD1 : Differentiable ℝ (g t) := (hD.regularity.slice_contDiff t ht).differentiable (by simp)
  have hcD : Continuous (fderiv ℝ (g t)) :=
    (hD.regularity.slice_contDiff t ht).continuous_fderiv (by simp)
  have hdec := sdk_decay hD t ht
  have hmG : ∀ i : Fin 3, Measurable (fun z : Phase => (G z.1) i) := fun i =>
    (EuclideanSpace.proj i : Pos →L[ℝ] ℝ).continuous.measurable.comp (hGm.comp measurable_fst)
  have hint1 : ∀ i : Fin 3, Integrable (fun z : Phase => (G z.1) i * g t z) := by
    intro i
    refine pr_integrable_of_G_bound (M := C) hG ?_ hC0 ?_
    · exact ((hmG i).mul (sdk_cont hD ht).measurable).aestronglyMeasurable
    · intro z
      have h1 : ‖(G z.1) i‖ ≤ ‖G z.1‖ := PiLp.norm_apply_le _ _
      calc ‖(G z.1) i * g t z‖ = ‖(G z.1) i‖ * ‖g t z‖ := norm_mul _ _
        _ ≤ ‖G z.1‖ * (C * japaneseBracket z ^ (-(8 : ℝ))) :=
            mul_le_mul h1 (hdec z).1 (norm_nonneg _) (norm_nonneg _)
        _ = C * ‖G z.1‖ * japaneseBracket z ^ (-(8 : ℝ)) := by ring
  have hint2 : ∀ i : Fin 3, Integrable (fun z : Phase =>
      (G z.1) i * fderiv ℝ (g t) z (0, EuclideanSpace.single i 1)) := by
    intro i
    set K := ‖((0 : Pos), (EuclideanSpace.single i (1 : ℝ) : Pos))‖ with hKdef
    refine pr_integrable_of_G_bound (M := C * K) hG ?_ (mul_nonneg hC0 (norm_nonneg _)) ?_
    · exact ((hmG i).mul ((hcD.clm_apply continuous_const).measurable)).aestronglyMeasurable
    · intro z
      have h1 : ‖(G z.1) i‖ ≤ ‖G z.1‖ := PiLp.norm_apply_le _ _
      have h2 : ‖fderiv ℝ (g t) z (0, EuclideanSpace.single i 1)‖ ≤
          (C * japaneseBracket z ^ (-(8 : ℝ))) * K := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        exact mul_le_mul (hdec z).2 le_rfl (norm_nonneg _)
          (mul_nonneg hC0 (Real.rpow_nonneg (le_trans zero_le_one (pr_jb_one_le z)) _))
      calc ‖(G z.1) i * fderiv ℝ (g t) z (0, EuclideanSpace.single i 1)‖
          = ‖(G z.1) i‖ * ‖fderiv ℝ (g t) z (0, EuclideanSpace.single i 1)‖ := norm_mul _ _
        _ ≤ ‖G z.1‖ * ((C * japaneseBracket z ^ (-(8 : ℝ))) * K) :=
            mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
        _ = C * K * ‖G z.1‖ * japaneseBracket z ^ (-(8 : ℝ)) := by ring
  simp_rw [sdk_velocity_pointwise hD ht G]
  rw [integral_finsetSum _ (fun i _ => hint2 i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact pr_integral_coeff_lineDeriv (c := fun z => (G z.1) i) (F := g t)
    (dir := (0, EuclideanSpace.single i 1)) hD1 (fun z s => by simp) (hint1 i) (hint2 i)

lemma sdk_bounded_integrable {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {t : ℝ} (ht : t ∈ softTimeInterval T)
    {G : Pos → Pos} (hGm : Measurable G) {M : ℝ}
    (hGb : ∀ y, ‖G y‖ ≤ M) (x : Pos) :
    Integrable (fun z : Phase => g t z • G (x - z.1)) (volume : Measure Phase) := by
  refine Integrable.mono' ((hD.classical.integrable t ht).norm.const_mul M) ?_
    (Filter.Eventually.of_forall fun z => ?_)
  · exact ((sdk_cont hD ht).measurable.smul
      (hGm.comp (measurable_const.sub measurable_fst))).aestronglyMeasurable
  · rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (hGb _) (norm_nonneg _)).trans_eq (mul_comm _ _)

lemma sdk_fubini_bounded {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {t : ℝ} (ht : t ∈ softTimeInterval T)
    {G : Pos → Pos} (hGm : Measurable G) {M : ℝ}
    (hGb : ∀ y, ‖G y‖ ≤ M) (x : Pos) :
    ∫ z : Phase, g t z • G (x - z.1) = ∫ y : Pos, spatialDensity g t y • G (x - y) := by
  have hF := sdk_bounded_integrable hD ht hGm hGb x
  have hF' : Integrable (fun z : Phase => g t z • G (x - z.1))
      ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    rw [← Measure.volume_eq_prod]; exact hF
  rw [Measure.volume_eq_prod, integral_prod _ hF']
  congr 1
  funext y
  simp only [spatialDensity]
  exact integral_smul_const _ _

lemma sdk_mean_integrable {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {t : ℝ} (ht : t ∈ softTimeInterval T)
    {G : Pos → Pos} (hGm : Measurable G) {M : ℝ}
    (hGb : ∀ y, ‖G y‖ ≤ M) (x : Pos) :
    Integrable (fun z' : Phase => G (x - z'.1) - ∫ y : Pos, spatialDensity g t y • G (x - y))
      (vlasovMeasure g t) := by
  rw [sdk_vlasov_integrable hD ht]
  have e : (fun z' : Phase => g t z' • (G (x - z'.1) -
        ∫ y : Pos, spatialDensity g t y • G (x - y))) =
      fun z' => g t z' • G (x - z'.1) - g t z' • ∫ y : Pos, spatialDensity g t y • G (x - y) := by
    funext z'; rw [smul_sub]
  rw [e]
  exact (sdk_bounded_integrable hD ht hGm hGb x).sub ((hD.classical.integrable t ht).smul_const _)

lemma sdk_mean_second_bounded {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) {t : ℝ} (ht : t ∈ softTimeInterval T)
    {G : Pos → Pos} (hGm : Measurable G) {M : ℝ}
    (hGb : ∀ y, ‖G y‖ ≤ M) (x : Pos) :
    ∫ z' : Phase, (G (x - z'.1) - ∫ y : Pos, spatialDensity g t y • G (x - y))
      ∂(vlasovMeasure g t) = 0 := by
  rw [sdk_vlasov_integral hD ht]
  simp_rw [smul_sub]
  rw [integral_sub (sdk_bounded_integrable hD ht hGm hGb x)
    ((hD.classical.integrable t ht).smul_const _),
    sdk_fubini_bounded hD ht hGm hGb x, integral_smul_const,
    sdk_mass_one hD ht, one_smul, sub_self]

end RieszChaos.ProofsB
