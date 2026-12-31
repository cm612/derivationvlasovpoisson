module

public import RieszChaos.ProofsB.SignCore.SgmC4
public import RieszChaos.ProofsB.SignCore.SgmEnv
public import RieszChaos.ProofsB.SignCore.SgfFinal

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

/-- The signed estimate for a trial from the four analytic inputs. -/
theorem sgm_signed_of_inputs (D : CutTrial) (h1 : sgm_nbhd D) (h2 : sgm_data D)
    (h3 : sgm_factor D) (h4 : sgm_bad D) : cut_signed_at D :=
  sgmc_assembly D (sgm_pos_all D) (sgm_envelope_all D) h1 h2 h3 h4

/-- Lemma `lem:sign` from the four analytic inputs. -/
theorem sgm_sign_of_inputs (h1 : ∀ D, sgm_nbhd D) (h2 : ∀ D, sgm_data D)
    (h3 : ∀ D, sgm_factor D) (h4 : ∀ D, sgm_bad D) : cut_sign_input :=
  sgf_lemma_sign fun D => sgm_signed_of_inputs D (h1 D) (h2 D) (h3 D) (h4 D)

end RieszChaos.ProofsB
