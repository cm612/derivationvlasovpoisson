module

public import RieszChaos.ProofsB.Cut.SourceWeightedRows

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

/-- Weighted first and second row estimates yield the two raw source
norms after integrating the weight over the fixed mark. -/
theorem cut_source_weighted_moments {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Q : Phase → Phase → ℝ} (hQ : Measurable (Function.uncurry Q))
    {g : Phase → ℝ} (hg : Measurable g) (hg₀ : ∀ z, 0 ≤ g z)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hg₂ : MemLp g 2 μ) (hCg : eLpNorm g 2 μ ≤ ENNReal.ofReal C)
    (hfirst : ∀ z, (∫⁻ w, ENNReal.ofReal |Q z w| ∂μ) ≤ ENNReal.ofReal (B * g z))
    (hsecond : ∀ z, (∫⁻ w, ENNReal.ofReal (Q z w ^ 2) ∂μ) ≤ ENNReal.ofReal (A ^ 2 * g z ^ 2)) :
    let J := fun z => ∫ w, Q z w ∂μ
    (∀ z, Integrable (Q z) μ) ∧
    MemLp (Function.uncurry Q) 2 (μ.prod μ) ∧
    eLpNorm (Function.uncurry Q) 2 (μ.prod μ) ≤ ENNReal.ofReal (A*C) ∧
    MemLp J 2 μ ∧ eLpNorm J 2 μ ≤ ENNReal.ofReal (B*C) := by
  intro J
  have hrow (z : Phase) : Integrable (Q z) μ ∧ (∫ w, |Q z w| ∂μ) ≤ B * g z := by
    have hm : Measurable (fun w : Phase => (z,w)) := measurable_const.prodMk measurable_id
    exact cut_discard_row_abs_integrable (hQ.comp hm) (mul_nonneg hB (hg₀ z)) (hfirst z)
  have hJ : Measurable J := hQ.stronglyMeasurable.integral_prod_right'.measurable
  have hJb : ∀ᵐ z ∂μ, ‖J z‖ ≤ ‖B • g z‖ := ae_of_all _ fun z => by
    change ‖∫ w, Q z w ∂μ‖ ≤ ‖B * g z‖
    rw [Real.norm_of_nonneg (mul_nonneg hB (hg₀ z))]
    exact (norm_integral_le_integral_norm (Q z)).trans
      (by simpa only [Real.norm_eq_abs] using (hrow z).2)
  have hJ₂ : MemLp J 2 μ := (hg₂.const_smul B).mono hJ.aestronglyMeasurable hJb
  have hJB : eLpNorm J 2 μ ≤ ENNReal.ofReal (B*C) := calc
    _ ≤ eLpNorm (B • g) 2 μ := eLpNorm_mono_ae hJ.aestronglyMeasurable hJb
    _ ≤ _ := by
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hB, ENNReal.ofReal_mul hB]
      exact mul_le_mul' le_rfl hCg
  have hgSq := (memLp_two_iff_integrable_sq hg₂.aestronglyMeasurable).1 hg₂
  have hbnd : (∫⁻ z, ENNReal.ofReal (g z ^ 2) ∂μ) ≤ ENNReal.ofReal (C^2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hgSq (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (cut_source_square_bound hg₂ hC hCg)
  have hprod : (∫⁻ p : Phase × Phase, ENNReal.ofReal (Q p.1 p.2 ^ 2) ∂(μ.prod μ)) ≤
      ENNReal.ofReal ((A*C)^2) := calc
    _ = ∫⁻ z, ∫⁻ w, ENNReal.ofReal (Q z w ^ 2) ∂μ ∂μ :=
      lintegral_prod _ ((hQ.pow_const 2).ennreal_ofReal).aemeasurable
    _ ≤ ∫⁻ z, ENNReal.ofReal (A ^ 2 * g z ^ 2) ∂μ := lintegral_mono hsecond
    _ = ENNReal.ofReal (A^2) * ∫⁻ z, ENNReal.ofReal (g z ^ 2) ∂μ := by
      simp_rw [ENNReal.ofReal_mul (sq_nonneg A)]
      exact lintegral_const_mul _ ((hg.pow_const 2).ennreal_ofReal)
    _ ≤ _ := by
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg A)]
      exact mul_le_mul' le_rfl hbnd
  have hi : Integrable (fun p : Phase × Phase => Q p.1 p.2 ^ 2) (μ.prod μ) := by
    refine ⟨(hQ.pow_const 2).aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have he (p : Phase × Phase) : ‖Q p.1 p.2 ^ 2‖ₑ = ENNReal.ofReal (Q p.1 p.2 ^ 2) := by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    simp_rw [he]
    exact hprod.trans_lt ENNReal.ofReal_lt_top
  exact ⟨fun z => (hrow z).1, (memLp_two_iff_integrable_sq hQ.aestronglyMeasurable).2 hi,
    indc_eLpNorm_two_le _ _ (mul_nonneg hA hC) hQ.aestronglyMeasurable hprod, hJ₂,hJB⟩

end RieszChaos.ProofsB
