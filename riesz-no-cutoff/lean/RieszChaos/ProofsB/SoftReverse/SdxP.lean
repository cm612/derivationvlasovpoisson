module

public import RieszChaos.ProofsB.ECM1WeakChainAdjoint
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! # Phase regularity of the two-point kernel `kp10P` (prefix `sdx_`)

`kp10P hK Tx s t` is the kernel `-(c + cᵀ + cᵀ c)` of `P_R` with `c = kpC t s`. It is `C¹` in the phase
pair with a locally uniform derivative bound, and the phase derivative is jointly measurable in `(s,t,p)`. -/

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.M6

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}

/-- `kp10P s t` is `C¹` in the phase pair, for all `s,t`. -/
theorem sdx_kp10P_contDiff (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) :
    ∀ s t : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase => kp10P hK Tx s t p.1 p.2) :=
  fun s t => kp11_kp10P_contDiff hK hTc hM s t

/-- Locally uniform bound of the phase derivative of `kp10P` for `s,t ∈ [-R,R]`. -/
theorem sdx_kp10P_fderiv_bound (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) {R : ℝ} (hR : 0 ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc (-R) R, ∀ t ∈ Icc (-R) R, ∀ x : Phase × Phase,
      ‖fderiv ℝ (fun p : Phase × Phase => kp10P hK Tx s t p.1 p.2) x‖ ≤ B :=
  kp11_kp10P_fderiv_bdd hK hTc hM hR

/-- Joint measurability of `((s,t),p) ↦ D_p kp10P s t`. -/
theorem sdx_kp10P_fderiv_measurable (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) :
    Measurable (fun p : (ℝ × ℝ) × (Phase × Phase) =>
      fderiv ℝ (fun q : Phase × Phase => kp10P hK Tx p.1.1 p.1.2 q.1 q.2) p.2) := by
  have hcont : Continuous (fun p : (ℝ × ℝ) × (Phase × Phase) =>
      kp10P hK Tx p.1.1 p.1.2 p.2.1 p.2.2) := kp10_joint_cont hK hTc hM
  exact measurable_fderiv_with_param ℝ
    (f := fun st : ℝ × ℝ => fun q : Phase × Phase => kp10P hK Tx st.1 st.2 q.1 q.2) hcont

end RieszChaos.ProofsB
