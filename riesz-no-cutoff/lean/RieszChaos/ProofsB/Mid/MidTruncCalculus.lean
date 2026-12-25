module

public import RieszChaos.ProofsB.Mid.MidSeparateTrunc
public import RieszChaos.ProofsB.MicTrunc

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- The actual M7 cutoff is also an absolute-value contraction.
This preserves the first-norm estimate after either N9 truncation. -/
theorem mid_trunc_abs_le_abs {lam : ℝ} (hlam : 0<lam) (x : ℝ) :
    |micTrunc micLambda lam x|≤|x| := by
  have H (y : ℝ) : |micLambda y|≤|y| := by
    unfold micLambda
    have H := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=y) (C:=1)
      (f:=micPhi) (fun t _=>by rw [Real.norm_eq_abs,abs_of_nonneg (micPhi_nonneg t)]; exact micPhi_le_one t)
    simpa [Real.norm_eq_abs] using H
  rw [micTrunc,abs_mul,abs_of_pos hlam]
  exact (mul_le_mul_of_nonneg_left (H _) hlam.le).trans_eq (by rw [abs_div,abs_of_pos hlam]; field_simp)

/-- The two observable inputs may be summed before or after cutoff.
No extra transport regularity is needed for the sum. -/
theorem mid_transport_add {N : ℕ} {T : ℝ} {S : ℝ → Config N → Config N}
    (P Z : ConfigObservable N) (hP : TransportDifferentiable T S P) (hZ : TransportDifferentiable T S Z) :
    TransportDifferentiable T S (fun t X=>P t X+Z t X) := by
  intro s hs X hX
  exact (hP s hs X hX).add (hZ s hs X hX)

/-- Addition commutes with the actual one-dimensional path derivative
at every collision-free configuration and every allowed time. -/
theorem mid_transport_derivative_add {N : ℕ} {T : ℝ} {S : ℝ → Config N → Config N}
    (hT : 0<T) (P Z : ConfigObservable N)
    (hP : TransportDifferentiable T S P) (hZ : TransportDifferentiable T S Z)
    {s : ℝ} (hs : s∈profileTimeInterval T) {X : Config N} (hX : IsCollisionFree X) :
    particleTransportDerivative T S (fun t X=>P t X+Z t X) s X=
      particleTransportDerivative T S P s X+particleTransportDerivative T S Z s X := by
  unfold particleTransportDerivative
  have Hp := (hP s hs X hX).hasDerivWithinAt
  have Hz := (hZ s hs X hX).hasDerivWithinAt
  exact (Hp.add Hz).derivWithin (uniqueDiffOn_Icc (by linarith : (0:ℝ)<T+1) s hs)

end RieszChaos.ProofsB
