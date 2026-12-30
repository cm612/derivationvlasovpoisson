module

public import RieszChaos.ProofsB.Cut.RepSymTrial
public import RieszChaos.ProofsB.Cut.RepOrdinaryTrial

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory

/-- The remaining E1 statement for mixture trials. -/
def cut_E1_mixture : Prop := ∀ D : CutTrial,
  shortProofThreshold ≤ D.α → CutMixture D.α D.T D.g D.flow.Φ D.F →
  (∀ N, D.a N = velocityScore (D.F N)) →
  cut_uniform D (fun N => signH D.row N * signRstar D.row N ^ (2 * (D.row.d : ℝ)))
    fun n N s B => ∀ i j : Fin N, i ≠ j →
      let X := fun Z => (∫ u in (0 : ℝ)..signH D.row N, |cut_raw D n N s i j u Z|)^2
      Integrable X (productLaw (D.F N) s N) ∧ (∫ Z, X Z ∂productLaw (D.F N) s N) ≤ B

/-- The two ordinary-law regimes are discharged by the actual chart. -/
theorem cut_repeat_cases : cut_E1 ↔ cut_E1_mixture := by
  constructor
  · intro h D _ _ _
    exact h D
  · intro h D
    rcases D.regime with ⟨hF, hf, ⟨hs, ha⟩ | ⟨_, _, a, ha, haeq⟩⟩ | ⟨hr, hm, ha⟩
    · exact cut_repeat_ordinary_trial D ⟨hs, hF, ha⟩
    · exact cut_repeat_polynomial_trial D hf hF ha haeq
    · exact h D hr hm ha

end RieszChaos.ProofsB
