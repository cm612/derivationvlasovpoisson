module
public import RieszChaos.ProofsB.Mid.MidRawCorrectionTransport
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
/-- Derivative of the true distinct-triple correction from the
individual shifted-path derivatives, preserving the exact N^-1
normalization. -/
theorem mid_raw_correction_sum_derivative {T : ℝ} (hT : 0<T) {N : ℕ}
    (S : ℝ → Config N → Config N) (p : ℝ→Phase→Phase→ℝ) (A : ℝ→Phase→Phase→Pos)
    {s : ℝ} (hs : s∈profileTimeInterval T) (Z : Config N) (H : Fin N→Fin N→Fin N→ℝ)
    (hH : ∀ i j k,i≠j→i≠k→j≠k→
      HasDerivWithinAt (fun r=>
        p r ((S (r-s) Z i).1,(S (r-s) Z i).2+(N:ℝ)⁻¹•A r (S (r-s) Z i) (S (r-s) Z k)) (S (r-s) Z j)-
        p r (S (r-s) Z i) (S (r-s) Z j)) (H i j k) (profileTimeInterval T) s) :
    particleTransportDerivative T S (midRawCorrection p A) s Z=(N:ℝ)⁻¹*midTripleSum H := by
  have hD : HasDerivWithinAt (fun r=>midRawCorrection p A r (S (r-s) Z))
      ((N:ℝ)⁻¹*midTripleSum H) (profileTimeInterval T) s := by
    unfold midRawCorrection midTripleSum
    apply HasDerivWithinAt.const_mul
    apply HasDerivWithinAt.fun_sum
    intro i hi
    apply HasDerivWithinAt.fun_sum
    intro j hj
    apply HasDerivWithinAt.fun_sum
    intro k hk
    by_cases h : i≠j ∧ i≠k ∧ j≠k
    · simp only [if_pos h]
      exact hH i j k h.1 h.2.1 h.2.2
    · simp only [if_neg h]
      exact hasDerivWithinAt_const _ _ _
  exact hD.derivWithin ((uniqueDiffOn_Icc (by linarith : (0:ℝ)<T+1)) s hs)
end RieszChaos.ProofsB
