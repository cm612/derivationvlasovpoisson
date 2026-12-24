module

public import RieszChaos.Proofs.Propagator
public import RieszChaos.ProofsB.InterfaceAudit
public import RieszChaos.Setting.Linearised

/-!
# Smooth kernel families (step 0 of the direct route to `kp_exists_kernel`)
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.Proofs

/-- A family of kernels `K r z z'`, indexed by the time `r ∈ S`, that is continuous,
bounded, `C¹` in the phase variables with bounded and continuous derivative, and
separately centred with respect to `μ`. -/
structure SmoothKernelFamily (μ : Measure Phase) (S : Set ℝ) (K : ℝ → Phase → Phase → ℝ) :
    Prop where
  cont : ContinuousOn (fun p : ℝ × (Phase × Phase) => K p.1 p.2.1 p.2.2) (S ×ˢ univ)
  bdd : ∃ C, 0 ≤ C ∧ ∀ r ∈ S, ∀ z z', |K r z z'| ≤ C
  diff : ∀ r ∈ S, ContDiff ℝ 1 (fun p : Phase × Phase => K r p.1 p.2)
  dcont : ContinuousOn
    (fun p : ℝ × (Phase × Phase) => fderiv ℝ (fun q : Phase × Phase => K p.1 q.1 q.2) p.2)
    (S ×ˢ univ)
  dbdd : ∃ C, 0 ≤ C ∧ ∀ r ∈ S, ∀ p,
    ‖fderiv ℝ (fun q : Phase × Phase => K r q.1 q.2) p‖ ≤ C
  centred : ∀ r ∈ S, IsSeparatelyCentredKernel μ (K r)

end RieszChaos.Proofs

end
