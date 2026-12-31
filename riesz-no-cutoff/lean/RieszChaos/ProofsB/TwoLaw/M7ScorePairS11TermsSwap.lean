module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M7Score.Pair.S11TermsSwap

/-! Version for two laws of
`RieszChaos.ProofsB.M7Score.Pair.S11TermsSwap`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

lemma m7sc_integral_goodTerm_swap_gen {lawN : ℕ → ℝ → Phase → ℝ} {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} (A : Config N → ℝ) (hA : Integrable
      (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u A) (productLaw (lawN N) s N)) :
    (∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u A Z
        ∂(productLaw (lawN N) s N)) =
      ∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N j i u A Z
        ∂(productLaw (lawN N) s N) := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
  exact m7sc_goodTerm_swap A Z

end RieszChaos.ProofsB.S11
