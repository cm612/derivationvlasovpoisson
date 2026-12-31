module

public import RieszChaos.ProofsB.CutBIII.PB.ProfileCore

/-!
# Chosen profile bounds for an arbitrary `CutTrial`

Explicit witnesses `CE` and `M` for the profile field bound and the shifted
flow Lipschitz bound, used to state polynomial-in-`N` derivative estimates.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology Real InnerProductSpace

namespace RieszChaos.ProofsB.CutBIII.PB

open RieszChaos
open RieszChaos.ProofsB

noncomputable def trialCore (D : CutTrial) : CutProfileCore D.α D.T D.g D.flow.Φ :=
  profileCore_of_trial D

noncomputable def trialCE (D : CutTrial) : ℝ :=
  Classical.choose (trialCore D).field_bound

lemma trialCE_spec (D : CutTrial) :
    0 ≤ trialCE D ∧ ∀ t ∈ profileTimeInterval D.T, ∀ x : Pos,
      ‖rieszField D.α D.g t x‖ ≤ trialCE D :=
  Classical.choose_spec (trialCore D).field_bound

noncomputable def trialM (D : CutTrial) : ℝ :=
  Classical.choose (trialCore D).shifted_lip

lemma trialM_spec (D : CutTrial) :
    0 ≤ trialM D ∧ ∀ r ∈ profileTimeInterval D.T, ∀ s ∈ profileTimeInterval D.T,
      ∀ z z' : Phase, dist (D.flow.Φ r s z) (D.flow.Φ r s z') ≤
        trialM D * dist z z' :=
  Classical.choose_spec (trialCore D).shifted_lip

end RieszChaos.ProofsB.CutBIII.PB
