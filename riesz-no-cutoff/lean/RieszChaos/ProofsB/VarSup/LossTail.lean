module

public import RieszChaos.ProofsB.VarSup.CountRep
public import RieszChaos.ProofsB.VarSup.Uniform

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

/-- A summable pointwise majorant gives a uniformly bounded kernel for the
sum of the represented operators. -/
theorem varSup_loss_tail {μ : Measure Phase} [IsProbabilityMeasure μ]
    (A : ℕ → VarSupOp μ) (K : ℕ → Phase → Phase → ℝ)
    (ha : Summable (fun n => ‖A n‖))
    (hr : ∀ n, RepresentsIntegralOperator (K n) (A n))
    (hm : ∀ n, Measurable (Function.uncurry (K n)))
    (b : ℕ → ℝ) (hb : Summable b) (hb0 : ∀ n, 0 ≤ b n)
    (hk : ∀ n x z, |K n x z| ≤ b n) :
    ∃ (L : Phase → Phase → ℝ) (S : ℝ≥0∞), VarSupUniform μ L S ∧
      RepresentsIntegralOperator L (∑' n, A n) ∧ ∀ x z, ‖L x z‖ₑ ≤ S := by
  let L (x z : Phase) := ∑' n, K n x z
  let S := ENNReal.ofReal (∑' n, b n)
  have hS : S < ⊤ := ENNReal.ofReal_lt_top
  have hsum (x z : Phase) : (∑' n, ‖K n x z‖ₑ) ≤ S := by
    rw [show S = ∑' n, ENNReal.ofReal (b n) from ENNReal.ofReal_tsum_of_nonneg hb0 hb]
    exact ENNReal.tsum_le_tsum fun n => by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hk n x z)
  have hL (x z : Phase) : ‖L x z‖ₑ ≤ S :=
    eNorm_tsum_le_tsum_eNorm.trans (hsum x z)
  have hG : (∫⁻ _ : Phase × Phase, S ^ 2 ∂μ.prod μ) < ⊤ := by
    simpa using ENNReal.pow_lt_top (n := 2) hS
  refine ⟨L, S, ⟨Measurable.tsum hm, hS, ?_, ?_⟩, ?_, hL⟩
  · intro x
    calc
      (∫⁻ z, ‖L x z‖ₑ ∂μ) ≤ ∫⁻ _ : Phase, S ∂μ := lintegral_mono (hL x)
      _ = S := by simp
  · intro z
    calc
      (∫⁻ x, ‖L x z‖ₑ ∂μ) ≤ ∫⁻ _ : Phase, S ∂μ := lintegral_mono (fun x => hL x z)
      _ = S := by simp
  · exact varSup_count_rep A K ha hr hm (fun _ _ => S) measurable_const hG hsum

end RieszChaos.ProofsB
