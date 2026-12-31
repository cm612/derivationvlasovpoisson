module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S11.OneRow.OneRowGood
public import RieszChaos.ProofsB.TwoLaw.S10OneRowM1GoodRowAux

/-! Version for two laws of
`RieszChaos.ProofsB.S11.OneRow.OneRowGood`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

lemma oneRow_good_measurableSet_gen (C : ℝ) {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hf : GPath α T f) (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row)
    (flow : IndependentVlasovFlow α T f) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (N : ℕ) :
    MeasurableSet {Z : Config N | PredictionGoodRow C α T f χ row flow s N Z} := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hEq : {Z : Config 0 | PredictionGoodRow C α T f χ row flow s 0 Z} =
        Set.univ := by
      ext Z
      constructor
      · intro _; exact Set.mem_univ Z
      · intro _ j i; exact Fin.elim0 i
    rw [hEq]
    exact MeasurableSet.univ
  · exact RieszChaos.ProofsB.S10.M1.measurableSet_PredictionGoodRow_gen C hα hf hχ
      row hrow flow hs hN

lemma goodIndRow_mul_integrable_gen {lawN : ℕ → ℝ → Phase → ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {row : ScalesRow} {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ}
    (hmeas : MeasurableSet
      {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z})
    {F : Config N → ℝ} (hF : Integrable F (productLaw (lawN N) s N)) :
    Integrable (fun Z => goodIndRow α T f χ row flow s N Z * F Z)
      (productLaw (lawN N) s N) := by
  have hgm : AEStronglyMeasurable (goodIndRow α T f χ row flow s N)
      (productLaw (lawN N) s N) :=
    (goodIndRow_measurable hmeas).aestronglyMeasurable
  have hb : ∀ᵐ Z ∂(productLaw (lawN N) s N),
      ‖goodIndRow α T f χ row flow s N Z‖ ≤ 1 := by
    filter_upwards with Z
    rw [Real.norm_eq_abs, abs_of_nonneg (goodIndRow_mem_Icc Z).1]
    exact (goodIndRow_mem_Icc Z).2
  have := hF.bdd_mul hgm hb
  refine this.congr (Filter.Eventually.of_forall (fun Z => ?_))
  ring

end RieszChaos.ProofsB.S11
