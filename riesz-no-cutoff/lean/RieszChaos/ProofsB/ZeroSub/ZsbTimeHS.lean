module

public import RieszChaos.ProofsB.VarSup.ProcessPrimitiveHS

/-! # Hilbert–Schmidt control using the absolute time integral -/
@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Function
open scoped ENNReal

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

theorem zsb_hs_of_dom {G : Phase → Phase → ℝ≥0∞} {K : Phase → Phase → ℝ}
    {C : ℝ} (hm : Measurable (uncurry K)) (hC : 0 ≤ C)
    (hG : (∫⁻ p : Phase × Phase, G p.1 p.2 ^ 2 ∂μ.prod μ) ≤ ENNReal.ofReal C)
    (h : ∀ x y, ‖K x y‖ₑ ≤ G x y) :
    IsHilbertSchmidtKernel μ K ∧ kernelHSNorm μ K ≤ Real.sqrt C := by
  have hb : (∫⁻ p : Phase × Phase, ENNReal.ofReal ((K p.1 p.2)^2) ∂μ.prod μ) ≤
      ENNReal.ofReal C := by
    refine (lintegral_mono fun p => ?_).trans hG
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.enorm_eq_ofReal_abs]
    exact pow_le_pow_left (h p.1 p.2) 2
  have hn : ∀ᵐ p : Phase × Phase ∂μ.prod μ, 0 ≤ (K p.1 p.2)^2 :=
    ae_of_all _ fun p => sq_nonneg _
  have hi : Integrable (fun p : Phase × Phase => (K p.1 p.2)^2) (μ.prod μ) :=
    ⟨(hm.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hn).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at hb
  exact ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi,
    Real.sqrt_le_sqrt ((ENNReal.ofReal_le_ofReal_iff hC).mp hb)⟩

theorem zsb_time_hs {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (A : ℝ → VarSupOp μ) (K : ℝ → Phase → Phase → ℝ)
    (ha : ContinuousOn A (Icc a b))
    (hm : Measurable (fun p : ℝ × Phase × Phase => K p.1 p.2.1 p.2.2))
    (hr : ∀ s ∈ Icc a b, RepresentsIntegralOperator (K s) (A s))
    (hG : (∫⁻ p : Phase × Phase, (∫⁻ s in Icc a b, ‖K s p.1 p.2‖ₑ)^2 ∂μ.prod μ) ≤
      ENNReal.ofReal C) :
    ∃ h : IsHilbertSchmidt (∫ s in a..b, A s), hsNorm _ h ≤ Real.sqrt C := by
  let ν := (volume : Measure ℝ).restrict (Icc a b)
  let G (x y : Phase) := ∫⁻ s, ‖K s x y‖ₑ ∂ν
  let J (x y : Phase) := ∫ s, K s x y ∂ν
  have hg : Measurable (uncurry G) := hm.eNorm.lintegral_prod_left'
  have hj : Measurable (uncurry J) := hm.stronglyMeasurable.integral_prod_left'.measurable
  obtain ⟨hJ,hb⟩ := zsb_hs_of_dom (G := G) hj hC hG
    (fun x y => eNorm_integral_le_lintegral_eNorm _)
  have hreal : IsHilbertSchmidtKernel μ (fun x y => (G x y).toReal) := by
    refine (zsb_hs_of_dom (G := G) (K := fun x y => (G x y).toReal) hg.ennreal_toReal hC hG (fun x y => ?_)).1
    rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  have hfin : ∀ᵐ p : Phase × Phase ∂μ.prod μ, G p.1 p.2 < ⊤ :=
    (ae_lt_top (hg.pow_const 2) (hG.trans_lt ENNReal.ofReal_lt_top).ne).mono fun _ h =>
      (ENNReal.pow_lt_top_iff.mp h).resolve_right (by decide)
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  have hrep := varSup_integral_rep ν A K ha.integrableOn_Icc
    ((ae_restrict_mem measurableSet_Icc).mono hr)
    (varSup_joint ν K hm G hg (fun _ _ => le_rfl) hfin (.inr hreal)) (.inr hJ)
  have hh := Proofs.isHilbertSchmidt_of_representsIntegralOperator_proof hJ hrep
  exact ⟨hh,(hsNorm_le_kernelHSNorm_of_representsIntegralOperator hJ hrep hh).trans hb⟩

#print axioms zsb_hs_of_dom
#print axioms zsb_time_hs

end RieszChaos.ProofsB
