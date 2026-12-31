module

public import RieszChaos.ProofsB.SignCore.SgmM4

/-! C1 (`sgmc_meas`), part 2: the good sets and the dominating function. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

lemma sgmm_bracket (N : ℕ) (c : ℝ) :
    MeasurableSet {Z : Config N | ∀ i : Fin N, japaneseBracket (Z i) < c} := by
  have hcont : Continuous fun z : Phase => japaneseBracket z := by
    unfold japaneseBracket phaseNormSq
    fun_prop
  have hm (i : Fin N) : MeasurableSet {Z : Config N | japaneseBracket (Z i) < c} :=
    measurableSet_lt (hcont.measurable.comp (measurable_pi_apply i)) measurable_const
  rw [show {Z : Config N | ∀ i : Fin N, japaneseBracket (Z i) < c} =
    ⋂ i : Fin N, {Z : Config N | japaneseBracket (Z i) < c} by ext Z; simp]
  exact MeasurableSet.iInter hm

lemma sgmm_goodrow (D : CutTrial) (C : ℝ) {s : ℝ}
    (hs : s ∈ Icc 0 D.T) {N : ℕ} (hN : 1 ≤ N) :
    MeasurableSet {Z : Config N | PredictionGoodRow C D.α D.T D.g D.χ D.row D.flow s N Z} :=
  sgmm_path_good_meas D C hs hN

lemma sgmm_sgmGood (D : CutTrial) {N : ℕ} (hN : 1 ≤ N) {s : ℝ}
    (hs : s ∈ Icc 0 D.T) (δ₀ : ℝ) : MeasurableSet (sgmGood D N s δ₀) := by
  unfold sgmGood
  exact (sgmm_goodrow D (1 / 2) hs hN).inter (sgmm_bracket N ((N : ℝ) ^ δ₀ / 2))

lemma sgmm_sgmcSet (D : CutTrial) {r N : ℕ} (hN : 1 ≤ N)
    (n : ℕ) {s : ℝ} (hs : s ∈ Icc 0 D.T) (blocks : Fin r → SignBlock N) (κ δ₀ : ℝ) :
    MeasurableSet (sgmcSet D κ δ₀ blocks s) := by
  unfold sgmcSet cut_tri_good_marks cut_chart_good
  refine MeasurableSet.inter (MeasurableSet.inter (sgmm_goodrow D 1 hs hN)
    (sgmm_bracket N ((N : ℝ) ^ δ₀))) ?_
  have heq : {Z : Config N | ∀ e, 0 ≤ sgmcW₀ D κ blocks s Z e ∧ sgmcW₀ D κ blocks s Z e ≤ 1} =
      ⋂ e, ({Z : Config N | 0 ≤ sgmcW₀ D κ blocks s Z e} ∩
        {Z : Config N | sgmcW₀ D κ blocks s Z e ≤ 1}) := by
    ext Z; simp
  rw [heq]
  refine MeasurableSet.iInter fun e => MeasurableSet.inter ?_ ?_
  · exact measurableSet_le measurable_const (sgmm_cutW D κ blocks s e)
  · exact measurableSet_le (sgmm_cutW D κ blocks s e) measurable_const

end RieszChaos.ProofsB
