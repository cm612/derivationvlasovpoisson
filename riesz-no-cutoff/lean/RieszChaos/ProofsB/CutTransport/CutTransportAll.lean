module

public import RieszChaos.ProofsB.CutTransport.FinC2

/-! # The transport estimate for every trial

`cut_transport_all` is the estimate used by `Estimates.Micro` and `Variants.ZeroDensity`. It covers the
three regimes of `CutTrial`: the score of the profile, a general symbol of polynomial growth, and
the score of a mixture with the flat profile. -/

set_option autoImplicit false

public section

namespace RieszChaos.ProofsB

/-- The transport estimate holds for every trial, without any hypothesis. -/
theorem cut_transport_all (D : CutTrial) : cut_transport_at D :=
  FinC.fic_cut_transport_at D

end RieszChaos.ProofsB
