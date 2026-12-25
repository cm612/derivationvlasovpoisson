module

public import RieszChaos.ProofsB.Dense.CanonicalDatum
public import RieszChaos.ProofsB.Dense.AffinityDomination

/-! # Pointwise density ratios pass to the exact observed laws -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter
open scoped ENNReal

theorem dense_tensor_law_dominated (k : ℕ) {f g : Phase → ℝ}
    (hf : Measurable f) (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ z, f z ≤ C*g z) :
    productMeasure (oneParticleMeasure f) k ≤ ENNReal.ofReal (C^k) •
      productMeasure (oneParticleMeasure g) k := by
  have hm : Measurable (fun Z : Config k => ∏ i, ENNReal.ofReal (g (Z i))) :=
    Finset.measurable_prod Finset.univ fun i _ => (hg.comp (measurable_pi_apply i)).ennreal_ofReal
  rw [productMeasure_eq_withDensity hf,productMeasure_eq_withDensity hg,← withDensity_smul _ hm]
  apply withDensity_mono
  filter_upwards with Z
  change (∏ i : Fin k, ENNReal.ofReal (f (Z i))) ≤
    ENNReal.ofReal (C^k) * ∏ i : Fin k, ENNReal.ofReal (g (Z i))
  calc
    _ ≤ ∏ i : Fin k, ENNReal.ofReal C * ENNReal.ofReal (g (Z i)) := by
      apply Finset.prod_le_prod'
      intro i hi
      rw [← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal (h (Z i))
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      ENNReal.ofReal_pow hC]

theorem dense_marginal_law_dominated {N k : ℕ} (hk : k ≤ N)
    (S : ℝ → Config N → Config N) (t : ℝ) (hS : Measurable (S t))
    {f g : Phase → ℝ} (hf : Measurable f) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ z, f z ≤ C*g z) :
    marginalLaw S f t k hk ≤ ENNReal.ofReal (C^N) • marginalLaw S g t k hk := by
  have h₁ := dense_tensor_law_dominated N hf hg C hC h
  change initialProductLaw f N ≤ ENNReal.ofReal (C^N) • initialProductLaw g N at h₁
  have h₂ := Measure.map_mono h₁ hS
  rw [Measure.map_smul _ hS.aemeasurable] at h₂
  have hproj : Measurable (fun Z : Config N => fun i : Fin k => Z (Fin.castLE hk i)) :=
    Measurable.of_eval (fun _=>measurable_pi_apply _)
  have H := Measure.map_mono h₂ hproj
  rw [Measure.map_smul _ hproj.aemeasurable] at H
  exact H

theorem dense_reference_marginal_dominated {N k : ℕ} (hN : 1 ≤ N)
    (choice : FixedQChoice) {f g : ℝ → Phase → ℝ} {t : ℝ}
    (hf : Measurable (f t)) (hg : Measurable (g t))
    (C : ℝ) (hC : 1 ≤ C) (h : ∀ z, f t z ≤ C*g t z) :
    fixedReferenceMarginalLaw choice f N k t ≤ ENNReal.ofReal (C^k) •
      fixedReferenceMarginalLaw choice g N k t := by
  have hC₀ := zero_le_one.trans hC
  apply dense_tensor_law_dominated k (measurable_fixedQ choice hf) (measurable_fixedQ choice hg) C hC₀
  intro z
  cases choice
  · exact h z
  · rw [fixedQ_mixture, fixedQ_mixture, mul_add]
    have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
    have hNp : (0:ℝ) < N := zero_lt_one.trans_le hN'
    have hα : 0 ≤ 1-(N:ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hN')
    refine add_le_add ?_ (le_mul_of_one_le_left (mul_nonneg (inv_nonneg.mpr hNp.le) (fixedW_pos z).le) hC)
    simpa [mul_left_comm C _] using mul_le_mul_of_nonneg_left (h z) hα

end RieszChaos.ProofsB
