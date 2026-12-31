module

public import RieszChaos.ProofsB.Cut.CutMicroRows
public import RieszChaos.ProofsB.Cut.TrpMixture

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped InnerProductSpace

/-- The score of the law of a mixture trial is bounded at each time, and its velocity mean
vanishes. -/
def cut_mix_centring_at (D : CutTrial) : Prop :=
  ∀ N, 1 ≤ N → ∀ s ∈ Icc 0 D.T, ∃ L : ℝ, 0 ≤ L ∧
    (∀ z, ‖velocityScore (D.F N) s z‖ ≤ L) ∧
    (∀ {G : Pos → Pos}, Measurable G →
      Integrable (fun x : Pos => ‖G x‖ * (1+‖x‖)^(-(4:ℝ))) →
      ∫ z : Phase, ⟪velocityScore (D.F N) s z,G z.1⟫_ℝ ∂vlasovMeasure (D.F N) s = 0)

end RieszChaos.ProofsB
