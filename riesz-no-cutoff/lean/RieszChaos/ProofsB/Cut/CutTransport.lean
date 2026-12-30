module

public import RieszChaos.ProofsB.Cut.CutRegularity
public import RieszChaos.Estimates.MicroDefs

@[expose] public section

namespace RieszChaos.ProofsB

/-- Along a differentiable Newton trajectory the tapered correction is
transport differentiable when the integrand is jointly `C¹`. -/
theorem cut_transport_P_conditional {N : ℕ} {T : ℝ} {row : ScalesRow}
    {L : ℝ → Fin N → Fin N → ℝ → Config N → ℝ}
    {S : ℝ → Config N → Config N}
    (hh : 0 ≤ signH row N)
    (hL : ∀ i j, ContDiff ℝ 1 (fun p : (ℝ × Config N) × ℝ => L p.1.1 i j p.2 p.1.2))
    (hS : ∀ s ∈ profileTimeInterval T, ∀ Z : Config N, IsCollisionFree Z →
      DifferentiableWithinAt ℝ (fun t => S (t - s) Z) (profileTimeInterval T) s) :
    TransportDifferentiable T S (cutP row L) := by
  intro s hs Z hZ
  have h := (cut_smooth_P_conditional hh hL).differentiable (by norm_num) (s, S (s - s) Z)
  let A : ℝ → ℝ × Config N := fun t => (t, S (t - s) Z)
  have hA : DifferentiableWithinAt ℝ A (profileTimeInterval T) s :=
    differentiableWithinAt_id.prodMk (hS s hs Z hZ)
  have hc := h.comp_differentiableWithinAt s hA
  change DifferentiableWithinAt ℝ (Function.uncurry (cutP row L) ∘ A) (profileTimeInterval T) s
  exact hc

end RieszChaos.ProofsB
