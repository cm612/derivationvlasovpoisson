module

public import RieszChaos.ProofsB.SchattenReduction

/-! # Fourth-power sums of an `S_4` operator along a Hilbert basis -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For a unit vector `b`, `‖Y b‖² ≤ ‖Y† Y b‖`. -/
lemma mas_sq_le_adjoint_comp (Y : E →L[ℝ] E) (b : E) (hb : ‖b‖ = 1) :
    ‖Y b‖ ^ 2 ≤ ‖(ContinuousLinearMap.adjoint Y ∘L Y) b‖ := by
  have h1 : ⟪ContinuousLinearMap.adjoint Y (Y b), b⟫_ℝ = ‖Y b‖ ^ 2 := by
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  have h2 := real_inner_le_norm (ContinuousLinearMap.adjoint Y (Y b)) b
  rw [hb, mul_one] at h2
  have h3 : (ContinuousLinearMap.adjoint Y ∘L Y) b = ContinuousLinearMap.adjoint Y (Y b) := rfl
  rw [h3, ← h1]
  exact h2

/-- Fourth-power sum of an `S_4` operator along an arbitrary Hilbert basis:
`∑ ‖Y b_i‖⁴ ≤ schatten4Norm Y ^ 4`, and the family is summable. -/
lemma mas_four_sum {ι : Type*} (b : HilbertBasis ι ℝ E) {Y : E →L[ℝ] E} (h : IsSchatten4 Y) :
    Summable (fun i => ‖Y (b i)‖ ^ 4) ∧ ∑' i, ‖Y (b i)‖ ^ 4 ≤ schatten4Norm Y h ^ 4 := by
  have hHS : IsHilbertSchmidt (ContinuousLinearMap.adjoint Y ∘L Y) := h
  have hsum : Summable (fun i => ‖(ContinuousLinearMap.adjoint Y ∘L Y) (b i)‖ ^ 2) :=
    ps_IsHilbertSchmidt_summable_along hHS b
  have hle : ∀ i, ‖Y (b i)‖ ^ 4 ≤ ‖(ContinuousLinearMap.adjoint Y ∘L Y) (b i)‖ ^ 2 := by
    intro i
    have h1 := mas_sq_le_adjoint_comp Y (b i) (b.orthonormal.norm_eq_one i)
    have h0 : 0 ≤ ‖Y (b i)‖ ^ 2 := sq_nonneg _
    calc ‖Y (b i)‖ ^ 4 = (‖Y (b i)‖ ^ 2) ^ 2 := by ring
      _ ≤ ‖(ContinuousLinearMap.adjoint Y ∘L Y) (b i)‖ ^ 2 := pow_le_pow_left₀ h0 h1 2
  have hs4 : Summable (fun i => ‖Y (b i)‖ ^ 4) :=
    Summable.of_nonneg_of_le (fun i => by positivity) hle hsum
  refine ⟨hs4, ?_⟩
  have hx : 0 ≤ hsNorm (ContinuousLinearMap.adjoint Y ∘L Y) hHS := hsNorm_nonneg _ hHS
  have hsq := Real.sq_sqrt hx
  have hS : schatten4Norm Y h ^ 4 = hsNorm (ContinuousLinearMap.adjoint Y ∘L Y) hHS ^ 2 := by
    unfold schatten4Norm
    calc Real.sqrt (hsNorm (ContinuousLinearMap.adjoint Y ∘L Y) hHS) ^ 4
        = (Real.sqrt (hsNorm (ContinuousLinearMap.adjoint Y ∘L Y) hHS) ^ 2) ^ 2 := by ring
      _ = hsNorm (ContinuousLinearMap.adjoint Y ∘L Y) hHS ^ 2 := by rw [hsq]
  rw [hS, hsNorm_sq_eq_tsum_basis b hHS]
  exact Summable.tsum_le_tsum hle hs4 hsum

end RieszChaos.ProofsB
