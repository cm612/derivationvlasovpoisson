module

public import RieszChaos.ProofsB.E3.Defs
public import RieszChaos.ProofsB.E3.GronwallMeas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- Step 4 (Grönwall on the backward Volterra inequality). -/
theorem eq_softgrad_gronwall
    {G : ℝ → ℝ} {A K a b : ℝ}
    (hab : a ≤ b) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hG0 : ∀ s ∈ Set.Icc a b, 0 ≤ G s)
    (hGint : IntervalIntegrable G volume a b)
    (hbound : ∀ s ∈ Set.Icc a b, G s ≤ A + K * ∫ u in s..b, G u)
    {s : ℝ} (hs : s ∈ Set.Icc a b) :
    G s ≤ A * (1 + K * (b - a) * Real.exp (K * (b - a))) :=
  SoftGrad.volterra_gronwall_integrable (G := G) hab hA hK hG0 hGint hbound hs

end RieszChaos.ProofsB.E3
