module

public import RieszChaos.ProofsB.Cut.SourceWeightedRows
public import RieszChaos.ProofsB.Cut.AsmRefMoments
public import RieszChaos.ProofsB.Cut.DiscardMixtureBounds

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory RieszChaos.Proofs
open scoped ENNReal

/-- A velocity envelope for polynomially weighted mixture densities, uniform in N. -/
theorem pse_polynomial_weight (D : CutTrial)
    (hmix : CutMixture D.α D.T D.g D.flow.Φ D.F) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∀ s ∈ profileTimeInterval D.T, ∀ z : Phase,
      ENNReal.ofReal (D.F N s z * japaneseBracket z ^ k) ≤ cut_chart_weight C (velocity z) := by
  obtain ⟨C,hC,h⟩ := cut_mix_density_bracket D hmix (k+8)
  refine ⟨C,hC,fun N s hs z => ENNReal.ofReal_le_ofReal ?_⟩
  have h0 := japaneseBracket_pos z
  have hb : japaneseBracket z ^ (-(8 : ℝ)) ≤ (1 + ‖velocity z‖^2)^(-(4:ℝ)) := by
    rw [show (-(8:ℝ)) = (2:ℝ)*(-(4:ℝ)) by norm_num, Real.rpow_mul h0.le,
      Real.rpow_two, japaneseBracket_sq]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
    change 1 + ‖z.2‖ ^ 2 ≤ 1 + (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
    linarith [sq_nonneg ‖z.1‖]
  refine (mul_le_mul_of_nonneg_right (h N s hs z).2 (pow_nonneg h0.le k)).trans ?_
  rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add h0,
    show -(((k+8:ℕ):ℝ)) + (k:ℝ) = -8 by push_cast; ring]
  exact mul_le_mul_of_nonneg_left hb hC

#print axioms pse_polynomial_weight

end RieszChaos.ProofsB
