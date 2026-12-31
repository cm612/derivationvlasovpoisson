module

public import RieszChaos.Setting.Linearised
public import RieszChaos.Infra.TraceLog

/-! # zsp_3_trace, fourth clause: `m(-P_{t,t}) = 0`

If the propagator is the identity at the terminal time, `P_{t,t} = 1 - U_{t,t}^* U_{t,t} = 0`
and the trace-log functional vanishes at the zero operator. -/

@[expose] public section

namespace RieszChaos.ProofsB

open RieszChaos

lemma zsp3_m_diag {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (UR : ℝ → ℝ → E →L[ℝ] E) (t : ℝ) (hid : UR t t = 1) :
    RieszChaos.m (-P_R UR t t) = 0 := by
  have h0 : -P_R UR t t = 0 := by
    unfold P_R
    rw [hid]
    ext x
    simp
  rw [h0, RieszChaos.m_zero]

end RieszChaos.ProofsB
