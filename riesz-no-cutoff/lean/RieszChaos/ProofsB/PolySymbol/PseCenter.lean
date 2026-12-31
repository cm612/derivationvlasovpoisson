module

public import RieszChaos.ProofsB.Cut.SymbolCenter

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory

/-- The first norm of the separately centred kernel costs at most four
copies of the first norm of the symmetric source kernel. -/
theorem pse_center_first {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : Phase → Phase → ℝ} (hs : ∀ z w, K z w = K w z)
    (hK : Measurable (Function.uncurry K)) (hi : ∀ z, Integrable (K z) μ)
    (hK₁ : Integrable (Function.uncurry K) (μ.prod μ)) :
    (∫ p : Phase × Phase, |separatelyCentredKernel μ K p.1 p.2| ∂(μ.prod μ)) ≤
      4 * ∫ p : Phase × Phase, |K p.1 p.2| ∂(μ.prod μ) := by
  let J : Phase → ℝ := fun z => ∫ w, K z w ∂μ
  let m : ℝ := ∫ z, J z ∂μ
  let F : Phase × Phase → ℝ := fun p => |K p.1 p.2|
  let A : Phase × Phase → ℝ := fun p => |J p.1|
  let B : Phase × Phase → ℝ := fun p => |J p.2|
  let M : Phase × Phase → ℝ := fun _ => |m|
  have hJ : Integrable J μ := hK₁.integral_prod_left
  have hF : Integrable F (μ.prod μ) := hK₁.abs
  have hA : Integrable A (μ.prod μ) := hJ.abs.comp_fst μ
  have hB : Integrable B (μ.prod μ) := hJ.abs.comp_snd μ
  have hM : Integrable M (μ.prod μ) := integrable_const _
  have hq : Integrable (Function.uncurry (separatelyCentredKernel μ K)) (μ.prod μ) :=
    (cut_symbol_center hs hK hi hK₁).2.1
  have hJbound : (∫ z, |J z| ∂μ) ≤ ∫ p, F p ∂(μ.prod μ) := by
    rw [integral_prod F hF]
    exact integral_mono hJ.abs hF.integral_prod_left fun z =>
      abs_integral_le_integral_abs (f := K z)
  have hAbound : (∫ p, A p ∂(μ.prod μ)) ≤ ∫ p, F p ∂(μ.prod μ) := by
    rw [integral_prod A hA]
    simpa only [A, integral_const, probReal_univ, one_smul] using hJbound
  have hBbound : (∫ p, B p ∂(μ.prod μ)) ≤ ∫ p, F p ∂(μ.prod μ) := by
    rw [integral_prod_symm B hB]
    simpa only [B, integral_const, probReal_univ, one_smul] using hJbound
  have hMbound : (∫ p, M p ∂(μ.prod μ)) ≤ ∫ p, F p ∂(μ.prod μ) := by
    have hm : |m| ≤ ∫ z, |J z| ∂μ := abs_integral_le_integral_abs
    simpa only [M, integral_const, probReal_univ, one_smul] using hm.trans hJbound
  calc
    _ ≤ ∫ p, F p + A p + B p + M p ∂(μ.prod μ) := by
      apply integral_mono hq.abs (((hF.add hA).add hB).add hM)
      intro p
      have hswap : (∫ w, K w p.2 ∂μ) = J p.2 :=
        integral_congr_ae (ae_of_all _ fun w => hs w p.2)
      change |K p.1 p.2 - J p.1 - (∫ w, K w p.2 ∂μ) + m| ≤ _
      rw [hswap]
      have h₁ := abs_add_le (K p.1 p.2) (-J p.1)
      have h₂ := abs_add_le (K p.1 p.2 - J p.1) (-J p.2)
      have h₃ := abs_add_le (K p.1 p.2 - J p.1 - J p.2) m
      rw [← sub_eq_add_neg, abs_neg] at h₁ h₂
      change _ ≤ |K p.1 p.2| + |J p.1| + |J p.2| + |m|
      linarith
    _ = (∫ p, F p ∂(μ.prod μ)) + (∫ p, A p ∂(μ.prod μ)) +
        (∫ p, B p ∂(μ.prod μ)) + (∫ p, M p ∂(μ.prod μ)) := by
      change (∫ p, (F + A + B + M) p ∂(μ.prod μ)) = _
      rw [integral_add' ((hF.add hA).add hB) hM, integral_add' (hF.add hA) hB,
        integral_add' hF hA]
    _ ≤ _ := by
      change _ ≤ 4 * (∫ p, F p ∂(μ.prod μ))
      linarith

#print axioms pse_center_first

end RieszChaos.ProofsB
