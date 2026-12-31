module

public import RieszChaos.ProofsB.S3.MixGoodAssembly
public import RieszChaos.ProofsB.S3.GoodRowUniform

/-!
# The good event under the mixture law

For every `CutTrial`, the one-row good event `PredictionGoodRow` has
complement probability at most `N^{-A}` under the law `F N`, eventually in
`N` and uniformly in `s ∈ [0,T]`.  The proof splits on `CutTrial.regime`:
the profile case uses the existing uniform S3 estimate, and the mixture
case uses the law-separated S1/S2 and concentration estimates of the
`MixGood*` files.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.ProofsB

open RieszChaos

theorem mix_good_row (D : CutTrial) :
    ∀ A : ℝ, 0 < A → ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      (productLaw (D.F N) s N).real
        {Z : Config N | ¬ PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z}
        ≤ (N : ℝ) ^ (-A) := by
  intro A hA
  -- Branch on the two disjuncts without fixing the arity of the mixture
  -- conjunct: the pinned baseline writes it as
  -- `shortProofThreshold ≤ α ∧ CutMixture ... ∧ ∀ N, ...`, while the later
  -- upstream simplification removed the first conjunct.
  rcases D.regime with hprof | hmix
  · -- profile regime: `F N = g`
    have h := prediction_good_probability_row_uniform D.hα D.hrow D.hd
      hprof.2.1 D.frame D.hχ A
    filter_upwards [h] with N hN s hs
    rw [show D.F N = D.g from hprof.1 N]
    exact hN s hs
  · -- mixture regime
    have hMix : CutMixture D.α D.T D.g D.flow.Φ D.F := by
      tauto
    obtain ⟨G, hG⟩ := mixGData_of_cutMixture hMix
    have hS : MixSetup D.α D.T D.g D.flow.Φ D.F G :=
      mixSetup_of_cutTrial D hMix hG
    have hIn : MixPredictionInputsRow D.α D.T D.g D.F D.χ D.flow D.row :=
      mixPredictionInputsRow_of_mixSetup hS D.hχ D.hrow D.hd D.flow rfl
    exact mix_prediction_row_good_probability_of_inputs_uniform hS D.hrow D.hd
      D.hχ hIn A

end RieszChaos.ProofsB
