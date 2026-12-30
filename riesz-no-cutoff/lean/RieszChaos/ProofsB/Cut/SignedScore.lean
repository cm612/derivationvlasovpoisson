module

public import RieszChaos.ProofsB.Cut.TrialTransfer

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter Set

theorem cut_block_score (D : CutTrial) (hD : cut_is_score D)
    {n N : ℕ} (hN : 1 ≤ N) {s u : ℝ} (hs : s ∈ Icc 0 D.T)
    (hu : u ∈ Icc 0 (signH D.row N)) (b : SignBlock N) (Z : Config N) :
    cut_block_value D n b s u Z = SignBlock.value D.row D.χ D.flow n b s u Z := by
  have hsu : s + u ∈ profileTimeInterval D.T :=
    ⟨add_nonneg hs.1 hu.1, add_le_add hs.2 (hu.2.trans (signH_le_one'' D.row D.hrow hN))⟩
  have h (i j : Fin N) : cut_raw D n N s i j u Z =
      predictionL D.row D.χ D.flow n s i j u Z := by
    simp only [cut_raw, cutPredictedSymbol, flowClamp_eq_of_mem hsu, hD.2.2 N, predictionL]
  cases b <;> simp only [cut_block_value, SignBlock.value, h]

end RieszChaos.ProofsB
