module
public import RieszChaos.ProofsB.Cut.OuterMixTarget

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped InnerProductSpace

def cut_outer_soft_window (D : CutTrial) : Prop :=
  ∃ R₀ > 0, ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop,
    ∀ a r : ℝ, 0 < a → a ≤ r → r ≤ 2*a → r ≤ R₀ → (N:ℝ)^(-(17/100:ℝ)) ≤ r →
    let Q := bKernel (cut_outer_soft_pair D N a r)
    ∃ P : ConfigObservable N, SmoothSymmetricCorrection D.T (D.S N) P ∧
    ∀ s ∈ Icc 0 D.T, MicroIntegrable D.T (D.F N) (D.S N) P Q s ∧
      cut_sub_stage_error D N P Q s ≤ C*r^cut_outer_power

end RieszChaos.ProofsB
