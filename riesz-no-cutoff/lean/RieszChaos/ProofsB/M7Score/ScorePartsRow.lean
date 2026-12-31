module

public import RieszChaos.ProofsB.M7Score.S11RowMigrateDefs
public import RieszChaos.ProofsB.Cut.CutMicroRows

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

/-- One-row score good part with the legacy `transEta/switchCij` cutoffs
(definitionally equal to `cutEta/cutSwitch`). -/
noncomputable def m7sc_scoreGoodPartRow (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      ∫ u in (0 : ℝ)..(signH row N),
        ∫ Z : Config N,
          goodIndRow α T f χ row flow s N Z *
            ((1 - transEta χ row N u * switchCij χ row N i j Z) *
              |RieszChaos.ProofsB.cut_LT flow (velocityScore f) χ row n s i j u Z|)
          ∂(productLaw f s N)

end RieszChaos.ProofsB.S11
