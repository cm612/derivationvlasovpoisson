module

public import RieszChaos.ProofsB.S3.MixGoodMain
public import RieszChaos.ProofsB.S3.MixGoodConstProfile
public import RieszChaos.ProofsB.S3.MixGoodConstMixAssembly

/-!
# Arbitrary-constant good-row bound

The exact arbitrary-constant form of `mix_good_row`: for every fixed `c > 0`
and every `A > 0`, eventually in `N` and uniformly in `s ∈ [0,T]`, the
`PredictionGoodRow c` bad event has product-law mass at most `N^{-A}`.
The fixed-`c` constants are absorbed by the same eventual threshold and the
existing `N^κ` positive-exponent margins, via the threshold-scaled versions
of the profile and mixture assemblies.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.ProofsB

open RieszChaos

theorem mix_good_const (D : CutTrial) (c : ℝ) (hc : 0 < c) :
    ∀ A : ℝ, 0 < A → ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      (productLaw (D.F N) s N).real
        {Z : Config N | ¬ PredictionGoodRow c D.α D.T D.g D.χ D.row D.flow s N Z}
        ≤ (N : ℝ) ^ (-A) := by
  intro A hA
  rcases D.regime with hprof | hmix
  · -- profile regime: `F N = g`
    have hα2 : D.α ≤ 2 := row_alpha_le_two_of_d_le D.hrow D.hd
    have hIn : PredictionInputsRow D.α D.T D.g D.χ D.flow D.row :=
      predictionInputsRow_of_S1_S2 D.hα D.hrow D.hd hprof.2.1 D.frame D.hχ
    have h := prediction_row_good_probability_of_inputs_uniform_scale
      hc D.hα hα2 D.hrow hprof.2.1 D.frame D.hχ hIn A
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
    exact mix_prediction_row_good_probability_of_inputs_uniform_scale
      hc hS D.hrow D.hd D.hχ hIn A

/-- Compatibility wrapper at `c = 1`, with exactly the statement of the
accepted `mix_good_row` (under a collision-free name). -/
theorem mix_good_row_compat (D : CutTrial) :
    ∀ A : ℝ, 0 < A → ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      (productLaw (D.F N) s N).real
        {Z : Config N | ¬ PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z}
        ≤ (N : ℝ) ^ (-A) := by
  intro A hA
  exact mix_good_const D 1 (by norm_num) A hA

end RieszChaos.ProofsB
