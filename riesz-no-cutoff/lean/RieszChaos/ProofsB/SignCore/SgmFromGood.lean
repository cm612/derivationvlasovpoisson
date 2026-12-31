module

public import RieszChaos.ProofsB.SignCore.SgmLast
public import RieszChaos.ProofsB.SignCore.SgmI5

/-! # The signed estimate from the neighbourhood, the data, the factors and the good event -/

@[expose] public section
namespace RieszChaos.ProofsB

/-- The signed estimate for one trial; for mixtures the score bound is needed in addition. -/
theorem sgm_signed_of_good (D : CutTrial) (h1 : sgm_nbhd D) (h2 : sgm_data D) (h3 : sgm_factor D)
    (hs : CutMixture D.α D.T D.g D.flow.Φ D.F → cut_path_score_at D) (h4 : sgm_good_const D) :
    cut_signed_at D :=
  sgm_signed_of_inputs D h1 h2 h3 (sgm_bad_of_good D hs h4)

end RieszChaos.ProofsB
