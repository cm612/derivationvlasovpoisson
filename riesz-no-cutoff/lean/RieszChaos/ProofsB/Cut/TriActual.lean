module

public import RieszChaos.ProofsB.Cut.TriConfigurations
public import RieszChaos.ProofsB.Cut.RepRowApply
public import RieszChaos.ProofsB.Cut.TreePair

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter
open scoped InnerProductSpace

/-- An actual nonzero multiplier is supported on the predicted encounter. -/
theorem cut_tri_raw_support (D : CutTrial) (n N : ℕ) (s : ℝ) (i j : Fin N)
    (u : ℝ) (Z : Config N) (hN : 1 ≤ N) (h : cut_raw D n N s i j u Z ≠ 0) :
    ‖cut_tree_position D n N s i j u Z‖ ≤ 2 * signRstar D.row N := by
  by_contra! hc
  let Y := cut_tree_position D n N s i j u Z
  have hR := signRstar_pos D.row hN
  have hA := signA_pos D.row hN
  have hχR : D.χ (‖Y‖ / signRstar D.row N) = 0 := D.hχ.eq_zero _
    ((le_div_iff₀ hR).2 hc.le)
  have hχA : D.χ (‖Y‖ / signA D.row N) = 0 := D.hχ.eq_zero _
    ((le_div_iff₀ hA).2 ((mul_le_mul_of_nonneg_left
      (signA_le_signRstar D.hrow hN) (by norm_num)).trans hc.le))
  have hF : predictionForce D.α D.χ D.row N Y = 0 := by
    simp [predictionForce, hχR, hχA]
  apply h
  unfold cut_raw cutPredictedSymbol
  change ⟪_, predictionForce D.α D.χ D.row N Y⟫_ℝ * _ = _
  rw [hF, inner_zero_right, zero_mul]

/-- Actual active predictors satisfy the initial-variable relation
uniformly on the one-row good event, with explicit velocity dependence. -/
theorem cut_tri_raw_ballistic_row (D : CutTrial) (hg : BaseProfile D.α D.T D.g)
    {n : ℕ} (hn : 0 < n) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
      ∀ u ∈ Icc (20 * signm D.row N) (signH D.row N), ∀ (i j : Fin N) (Z : Config N),
        i ≠ j → PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z →
        cut_raw D n N s i j u Z ≠ 0 →
        ∀ V : ℝ, ‖velocity (Z i) - velocity (Z j)‖ ≤ V →
          ‖position (Z i) - position (Z j) + u • (velocity (Z i) - velocity (Z j))‖ ≤
            C * (1 + V) * (signRstar D.row N + u * signH D.row N ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := cut_repeat_predicted_ballistic_row D.flow D.hα hg D.hχ D.hrow D.hd hn
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (1 : ℕ)] with N hNbound hN
  intro s hs u hu i j Z hij hgood hL V hV
  have hu' : u ∈ Icc 0 (signH D.row N) :=
    ⟨(mul_nonneg (by norm_num) (signm_pos D.row hN).le).trans hu.1, hu.2⟩
  exact hNbound s hs u hu' i j Z hij hgood (cut_tri_raw_support D n N s i j u Z hN hL) V hV

end RieszChaos.ProofsB
