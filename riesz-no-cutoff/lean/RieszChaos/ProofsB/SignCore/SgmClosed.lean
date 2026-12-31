module

public import RieszChaos.ProofsB.SignCore.SgmFromGood
public import RieszChaos.ProofsB.SignCore.SgeFinal
public import RieszChaos.ProofsB.S3.MixGoodConstMain
public import RieszChaos.ProofsB.Cut.MixGrowth

/-! # The signed cancellation estimate for every trial, and `lem:sign` -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

/-- The bound outside the good set, for the ordinary laws and for the mixtures. -/
theorem sgm_bad_all (D : CutTrial) : sgm_bad D := by
  have h4 : sgm_good_const D := fun c hc => mix_good_const D c hc
  rcases D.regime with ⟨hF, hf, _⟩ | ⟨hm, ha⟩
  · exact sgm_bad_ordinary D hF hf h4
  · exact sgmi_bad_of_mixture D hm (fun hε => cut_mix_score_phase_growth D hm ha hε) h4

/-- The signed cancellation estimate, for the ordinary laws, the mixtures and the symbols. -/
theorem cut_signed_all (D : CutTrial) : cut_signed_at D :=
  sgm_signed_of_inputs D (sge_nbhd D) (sge_data_target D) (sge_factor_target D) (sgm_bad_all D)

theorem cut_sign_input_closed : cut_sign_input := sgf_lemma_sign cut_signed_all

end RieszChaos.ProofsB
