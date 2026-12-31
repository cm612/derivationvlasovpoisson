module
public import RieszChaos.ProofsB.Cut.PathClose
public import RieszChaos.ProofsB.Cut.TriActual

public import RieszChaos.ProofsB.Cut.TriConfigurations
public import RieszChaos.ProofsB.Cut.RepRowApply
public import RieszChaos.ProofsB.Cut.TreePair

@[expose] public section

namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Function
open scoped Topology ENNReal

theorem cut_path_tri_raw_ballistic_row (D : CutTrial) (hg : SgcPath D.α D.T D.g)
    {n : ℕ} (hn : 0 < n) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
      ∀ u ∈ Icc (20 * signm D.row N) (signH D.row N), ∀ (i j : Fin N) (Z : Config N),
        i ≠ j → PredictionGoodRow 1 D.α D.T D.g D.χ D.row D.flow s N Z →
        cut_raw D n N s i j u Z ≠ 0 →
        ∀ V : ℝ, ‖velocity (Z i) - velocity (Z j)‖ ≤ V →
          ‖position (Z i) - position (Z j) + u • (velocity (Z i) - velocity (Z j))‖ ≤
            C * (1 + V) * (signRstar D.row N + u * signH D.row N ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := cut_path_repeat_predicted_ballistic_row D.flow D.hα hg D.hχ D.hrow D.hd hn
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (1 : ℕ)] with N hNbound hN
  intro s hs u hu i j Z hij hgood hL V hV
  have hu' : u ∈ Icc 0 (signH D.row N) :=
    ⟨(mul_nonneg (by norm_num) (signm_pos D.row hN).le).trans hu.1, hu.2⟩
  exact hNbound s hs u hu' i j Z hij hgood (cut_tri_raw_support D n N s i j u Z hN hL) V hV

end RieszChaos.ProofsB
