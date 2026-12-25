module

public import RieszChaos.ProofsB.ECM1GradAll
public import RieszChaos.Soft.ExactCoulombDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos

/-- Closed exact-Coulomb operator existence node: the canonical kernel
`m6CanonP` has the full-range `C / d_N` value bound and the full-range
`C / d_N^3` phase-derivative bound, so the frozen record
`ExactCoulombOperators` exists. -/
theorem exists_exactCoulombOperators_proof {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (hb : ExactCoulombBase σ T0 χ f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    Nonempty (ExactCoulombOperators T0 f χ σ Φ) :=
  ProofsB.M6.m6_exists_exactCoulombOperators_of_kernel_bounds hb hΦ
    (ProofsB.M6.m2_canonP_bound_all hb hΦ)
    (ProofsB.M6.m2_canonP_fderiv_all hb hΦ)

end RieszChaos
