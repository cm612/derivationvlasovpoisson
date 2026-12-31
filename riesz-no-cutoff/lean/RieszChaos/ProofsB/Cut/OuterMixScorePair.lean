module

public import RieszChaos.ProofsB.Cut.OuterMixScore
public import RieszChaos.ProofsB.Cut.AnnulusSource

@[expose] public section
namespace RieszChaos.ProofsB

open scoped InnerProductSpace

noncomputable def cut_outer_soft_pair (D : CutTrial) (N : ℕ) (a r s : ℝ) (z w : Phase) : ℝ :=
  ⟪cut_outer_soft_score (r^40) (D.F N) s z, cut_annulus D.α D.χ a r (position z-position w) -
    cut_annulus_field D.α D.χ a r (D.F N) s (position z)⟫_ℝ

end RieszChaos.ProofsB
