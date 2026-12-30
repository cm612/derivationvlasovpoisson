module

public import RieszChaos.ProofsB.Cut.MovingIdentity

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter

noncomputable def cut_moving_total (D : CutTrial) (n N : ℕ) (s : ℝ) (Z : Config N) :=
  (N:ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
    cut_moving_integral D n N s i j Z

/-- Endpoint cancellation for the exact microscopic correction, including symbols
which are only continuous in time. -/
theorem cut_moving_residual (D : CutTrial) (hf : cut_flow_smooth D)
    (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (ha : cut_moving_symbol D N)
    (s : ℝ) (hs : s ∈ profileTimeInterval D.T) (Z : Config N) (hZ : IsCollisionFree Z) :
    particleTransportDerivative D.T (D.S N) (cut_primitive D n N) s Z +
      pairKernelAverage (cut_Q D N s) Z = cut_moving_total D n N s Z := by
  have huniq : UniqueDiffWithinAt ℝ (profileTimeInterval D.T) s :=
    uniqueDiffOn_Icc (show (0:ℝ) < D.T+1 by linarith [D.hT]) s hs
  have hd : HasDerivWithinAt (fun t => cut_primitive D n N t (D.S N (t-s) Z))
      ((N:ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
        (-cut_raw D n N s i j 0 Z + cut_moving_integral D n N s i j Z))
      (profileTimeInterval D.T) s :=
    (HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ =>
      (cut_moving_pair_transport D hf n hN ha s i j Z hZ).hasDerivWithinAt).const_mul _
  rw [particleTransportDerivative,hd.derivWithin huniq,← cut_asm_zero_pair D n s hs Z]
  unfold cut_moving_total
  simp only [Finset.sum_add_distrib,Finset.sum_neg_distrib,mul_add,mul_neg]
  abel

end RieszChaos.ProofsB
