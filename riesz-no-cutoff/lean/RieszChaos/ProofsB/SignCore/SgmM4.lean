module

public import RieszChaos.ProofsB.SignCore.SgmM1
public import RieszChaos.ProofsB.Cut.PathGood
public import RieszChaos.ProofsB.Cut.PathTrial

/-! C1 neighbour: the good set for any constant `C`, from the path structure of every trial. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric

theorem sgmm_path_good_meas (D : CutTrial) (C : ℝ) {s : ℝ} (hs : s ∈ Icc 0 D.T) {N : ℕ}
    (hN : 1 ≤ N) :
    MeasurableSet {Z : Config N | PredictionGoodRow C D.α D.T D.g D.χ D.row D.flow s N Z} := by
  have heq : {Z : Config N | PredictionGoodRow C D.α D.T D.g D.χ D.row D.flow s N Z} =
      ⋂ (j : Fin 2), ⋂ (i : Fin N), ⋂ (j₁ : Fin N), ⋂ (j₂ : Fin N),
        {Z : Config N | PredictionRowGoodAt C D.α D.T D.g D.χ D.row D.flow s N j i j₁ j₂ Z} := by
    ext Z
    simp [PredictionGoodRow]
  rw [heq]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun j₁ => MeasurableSet.iInter fun j₂ =>
      cut_path_row_meas C D.hα (cut_path_trial D) D.hχ D.row D.hrow D.flow hs hN j i j₁ j₂

end RieszChaos.ProofsB
