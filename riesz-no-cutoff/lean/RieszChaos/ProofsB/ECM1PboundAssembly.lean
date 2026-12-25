module
public import RieszChaos.ProofsB.ECM1Pbound
public import RieszChaos.ProofsB.ECM1OperatorsWeak

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.M6

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- Assembly of the frozen exact-Coulomb operator record from the two uniform
analytic bounds.  The full-range `C / d_N` bound is unconditional
(`m4_canonP_bounded_all`); the sole remaining input is the full-range
`C / d_N^3` phase-derivative bound on `m6CanonP`. -/
theorem m6_exists_exactCoulombOperators_of_phase_deriv_bound
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (hb : ExactCoulombBase σ T0 χ f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    (hPgrad : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
        ‖fderiv ℝ (fun p : Phase × Phase => m6CanonP hb hΦ N s t p.1 p.2) (z, z')‖ ≤
          C / (softCutoffScale σ N) ^ 3) :
    Nonempty (ExactCoulombOperators T0 f χ σ Φ) :=
  m6_exists_exactCoulombOperators_of_kernel_bounds hb hΦ (m4_canonP_bounded_all hb hΦ) hPgrad

end RieszChaos.ProofsB.M6
