module
public import RieszChaos.ProofsB.Cut.OuterMixTarget
public import RieszChaos.ProofsB.Cut.OuterMixResidual
public import RieszChaos.ProofsB.Cut.OuterMixBalance

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter

def cut_outer_mix_triple (D : CutTrial) : Prop :=
  ∃ H > 0, ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop,
    ∀ a r h b s : ℝ, 0 < a → a ≤ r → r ≤ 2*a → r ≤ h → h ≤ H →
    (N:ℝ)^(-(17/100:ℝ)) ≤ r → 0 < b → b ≤ 1 → s ∈ Icc 0 D.T →
    let d := cut_outer_mix_d
    let U := midForceTriple (N:=N) (cut_outer_soft_g D N a r h s) (ind_kout D.α (D.F N) b s)
    Integrable U (productLaw (D.F N) s N) ∧ configL1Norm (D.F N) s U ≤
      C*(h^(-(1/2:ℝ))*r^d+(N:ℝ)^(-(1/2:ℝ))*h^(3/2:ℝ)*r^(-1+d)*b^(-1/2+d))

end RieszChaos.ProofsB
