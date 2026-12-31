module
public import RieszChaos.ProofsB.Cut.OuterMixScorePair
public import RieszChaos.ProofsB.Cut.OuterMixWindow
public import RieszChaos.ProofsB.IndDResid

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory

/-- Reserve two ten-thousandths of the radial exponent for the score bounds. -/
noncomputable def cut_outer_mix_d : ℝ := 728/10000

def cut_outer_mix_target (D : CutTrial) : Prop :=
  ∃ h₀ > 0, h₀ ≤ 1 ∧ ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop,
    ∀ a r h b s : ℝ, 0 < a → a ≤ r → r ≤ 2*a → r ≤ h → h ≤ h₀ →
      (N:ℝ)^(-(17/100:ℝ)) ≤ r → 0 < b → b ≤ 1 → s ∈ Icc 0 D.T →
      let d := cut_outer_mix_d
      let Q := bKernel (cut_outer_soft_pair D N a r)
      let P : ConfigObservable N := mshPClamp D.T h Q D.flow.Φ
      MicroIntegrable D.T (D.F N) (D.S N) P Q s ∧
      configL1Norm (D.F N) s (fun Z : Config N =>
        particleTransportDerivative D.T (D.S N) P s Z + pairKernelAverage (Q s) Z) ≤
        C * (h ^ (-(1 / 2 : ℝ)) * r ^ d + N * h ^ 2 * r ^ d * b ^ (1 + d) +
          (N : ℝ) ^ (-(1 / 2 : ℝ)) * h ^ (3 / 2 : ℝ) * r ^ (-1 + d) * b ^ (-1 / 2 + d))

end RieszChaos.ProofsB
