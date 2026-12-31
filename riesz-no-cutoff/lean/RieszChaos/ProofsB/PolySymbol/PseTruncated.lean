module

public import RieszChaos.ProofsB.PolySymbol.PseGrowth
public import RieszChaos.ProofsB.PolySymbol.PseTelescope
public import RieszChaos.ProofsB.PolySymbol.PseOuter

@[expose] public section

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

/-- For a phase-truncated polynomial symbol under the mixture law, the
outer term has bounded scaled error and the three kernels telescope to
the full centred symbol. The bounds are uniform in the truncation radius. -/
theorem pse_truncated_trial (D : CutTrial) (hα : D.α = 2)
    (hr : D.row = scalesRowCoulomb)
    (hmix : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {a : ℝ → Phase → Pos} (ha : UniformPolynomialSymbolBounds D.T a)
    {R : ℕ → ℝ} (hA : ∀ N, 1 ≤ N →
      D.a N = mthree_truncated_symbol D.χ (R N) a) :
    cut_symbol_outer_data D ∧
      ∀ N, 1 ≤ N → ∀ s ∈ profileTimeInterval D.T, ∀ z w : Phase,
        cut_symbol_full D N s z w =
          cut_symbol_shell_kernel D N s z w + cut_small D N s z w +
            cut_symbol_outer D N s z w := by
  obtain ⟨k, M, hM, hGrowth⟩ := pse_truncated_growth ha D.hχ
  have hMeas : ∀ N, 1 ≤ N → ∀ s ∈ profileTimeInterval D.T, Measurable (D.a N s) := by
    intro N hN s hs
    rw [hA N hN]
    exact (mthree_truncated_symbol_smooth ha D.hχ (R N) s hs).continuous.measurable
  have hDiff : ∀ N, 1 ≤ N → ∀ s ∈ profileTimeInterval D.T, ∀ z w : Phase,
      ‖D.a N s z - D.a N s w‖ ≤ M * japaneseBracket z ^ k * japaneseBracket w ^ k := by
    intro N hN s hs z w
    rw [hA N hN]
    exact hGrowth (R N) s hs z w
  refine ⟨pse_symbol_outer_bound D hmix hM hMeas hDiff, ?_⟩
  intro N hN s hs z w
  exact pse_symbol_telescope D hα hr hN hmix hM (hMeas N hN) (hDiff N hN) hs z w

#print axioms pse_truncated_trial

end RieszChaos.ProofsB
