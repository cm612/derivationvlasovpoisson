module

public import RieszChaos.ProofsB.ECM1WeakChainDiff

/-! # Phase regularity of the propagator kernel `kpC` (prefix `sdx_`)

`kpC hK Tx t s` is the continuous kernel of `pr_U Tx t s - 1` (`kpC_represents`); here we record its
`C¹` regularity in the phase pair and a bound on its phase derivative, uniform for times in `[-R,R]`. -/

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.M6

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}

/-- `kpC t s` is `C¹` in the phase pair, for all times. -/
theorem sdx_kpC_contDiff (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) :
    ∀ t s : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase => kpC hK Tx t s p.1 p.2) :=
  fun t s => kpC_contDiff hK hTc hM t s

/-- Locally uniform bound of the phase derivative of `kpC`. -/
theorem sdx_kpC_fderiv_bound (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) {R : ℝ} (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (-R) R, ∀ s ∈ Icc (-R) R, ∀ x : Phase × Phase,
      ‖fderiv ℝ (fun y : Phase × Phase => kpC hK Tx t s y.1 y.2) x‖ ≤ B :=
  kpC_fderiv_bound hK hTc hM hR

end RieszChaos.ProofsB
