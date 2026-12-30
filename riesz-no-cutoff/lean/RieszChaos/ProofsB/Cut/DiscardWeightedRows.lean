module

public import RieszChaos.ProofsB.Cut.SourceWeightedMoment

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

/-- A first-moment row bound with a square-integrable mark weight can
be integrated over the fixed mark or used for the fluctuating projection. -/
theorem cut_discard_weighted_first {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P : Phase → Phase → ℝ} (hP : Measurable (Function.uncurry P))
    {g : Phase → ℝ} (hg₀ : ∀ z, 0 ≤ g z) {B G : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G)
    (hg : MemLp g 2 μ) (hGn : eLpNorm g 2 μ ≤ ENNReal.ofReal G)
    (hrow : ∀ z, (∫⁻ w, ENNReal.ofReal |P z w| ∂μ) ≤ ENNReal.ofReal (B * g z)) :
    let J := fun z => ∫ w, P z w ∂μ
    let m := ∫ z, J z ∂μ
    let J₀ := fun z => J z - m
    Integrable (Function.uncurry P) (μ.prod μ) ∧
    (∫ p : Phase × Phase, |P p.1 p.2| ∂(μ.prod μ)) ≤ B*G ∧
    Measurable J₀ ∧ MemLp J₀ 2 μ ∧ (∫ z, J₀ z ∂μ = 0) ∧
    (∫ z, J₀ z ^ 2 ∂μ) ≤ (2*(B*G))^2 := by
  intro J m J₀
  have hjrow (z : Phase) : Integrable (P z) μ ∧ (∫ w, |P z w| ∂μ) ≤ B * g z := by
    have hm : Measurable (fun w : Phase => (z,w)) := measurable_const.prodMk measurable_id
    exact cut_discard_row_abs_integrable (hP.comp hm) (mul_nonneg hB (hg₀ z)) (hrow z)
  have hgI := hg.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hg₁ : (∫ z, g z ∂μ) ≤ G :=
    (le_abs_self _).trans (cut_source_mean_bound hg hG hGn)
  have hGlin : (∫⁻ z, ENNReal.ofReal (g z) ∂μ) ≤ ENNReal.ofReal G := by
    rw [← ofReal_integral_eq_lintegral_ofReal hgI (ae_of_all _ hg₀)]
    exact ENNReal.ofReal_le_ofReal hg₁
  have hmeas : Measurable (fun p : Phase × Phase => ENNReal.ofReal |P p.1 p.2|) :=
    hP.abs.ennreal_ofReal
  have hpair : (∫⁻ p : Phase × Phase, ENNReal.ofReal |P p.1 p.2| ∂(μ.prod μ)) ≤
      ENNReal.ofReal (B*G) := calc
    _ = ∫⁻ z, ∫⁻ w, ENNReal.ofReal |P z w| ∂μ ∂μ := lintegral_prod _ hmeas.aemeasurable
    _ ≤ ∫⁻ z, ENNReal.ofReal (B*g z) ∂μ := lintegral_mono hrow
    _ = ENNReal.ofReal B * ∫⁻ z, ENNReal.ofReal (g z) ∂μ := by
      simp_rw [ENNReal.ofReal_mul hB]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul hB]
      exact mul_le_mul' le_rfl hGlin
  have hPint : Integrable (Function.uncurry P) (μ.prod μ) := by
    refine ⟨hP.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp only [Real.eNorm_eq_ofReal_abs, Function.uncurry]
    exact hpair.trans_lt ENNReal.ofReal_lt_top
  have hP₁ : (∫ p : Phase × Phase, |P p.1 p.2| ∂(μ.prod μ)) ≤ B*G := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB hG)).1
    change ENNReal.ofReal (∫ p, |Function.uncurry P p| ∂(μ.prod μ)) ≤ _
    rw [ofReal_integral_eq_lintegral_ofReal hPint.abs (ae_of_all _ fun _ => abs_nonneg _)]
    exact hpair
  have hBg : MemLp (fun z => B * g z) 2 μ := hg.const_mul B
  have hBgn : eLpNorm (fun z => B * g z) 2 μ ≤ ENNReal.ofReal (B*G) := by
    change eLpNorm (B • g) 2 μ ≤ _
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hB, ENNReal.ofReal_mul hB]
    exact mul_le_mul' le_rfl hGn
  obtain ⟨hJm,_,_,hJ₂,hJ₀,hJb⟩ := cut_discard_projection_of_row
    hP hBg (mul_nonneg hB hG) hBgn (fun z => by
      rw [Real.norm_of_nonneg (mul_nonneg hB (hg₀ z))]
      exact (hjrow z).2)
  exact ⟨hPint,hP₁,hJm,hJ₂,hJ₀,hJb⟩

end RieszChaos.ProofsB
