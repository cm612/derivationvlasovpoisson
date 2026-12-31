module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M7Score.ScorePartsRow

/-! Version for two laws of
`RieszChaos.ProofsB.M7Score.ScorePartsRow`:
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

noncomputable def m7sc_scoreGoodPartRow_gen (lawN : ℕ → ℝ → Phase → ℝ) (symA : ℕ → ℝ → Phase → Pos) (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      ∫ u in (0 : ℝ)..(signH row N),
        ∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              |RieszChaos.ProofsB.cut_LT flow (symA N) χ row n s i j u Z|)
          ∂(productLaw (lawN N) s N)

end RieszChaos.ProofsB.S11
