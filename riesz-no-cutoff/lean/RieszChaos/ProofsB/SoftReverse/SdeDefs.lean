module

public import RieszChaos.ProofsB.SoftReverse.SdyDefs
public import RieszChaos.ProofsB.SoftReverse.SdoDefs
public import RieszChaos.Setting.Measures
public import RieszChaos.Setting.Empirical

/-! # Definitions for the path expansion of the regularised log-likelihood (prefix `sde_`)

Notation: `ξ s Z i = Φ 0 s (S s Z i)` are the Vlasov coordinates of the particles at time `s`,
`sdeK s z w` is the derivative of the flow applied to the force `K^d(x_z - x_w) - E_s(x_z)`,
`sdeE s z` is the derivative of the flow applied to the field `E_s(x_z)`, and `sdeErr` is the
error functional of the second-order expansion of `Λ_N`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- The Vlasov coordinates `ξ_s(Z)_i = Φ_{0,s}(S_s Z)_i` of the particle configuration at time `s`. -/
noncomputable def sdeξ {N : ℕ} (Φ : ℝ → ℝ → Phase → Phase) (S : ℝ → Config N → Config N)
    (s : ℝ) (Z : Config N) : Config N :=
  fun i => Φ 0 s (S s Z i)

/-- The kernel `sdeK s z w = D(Φ_{0,s})(Φ_{s,0} z) (0, K^d(x_z - x_w) - E_s(x_z))`. -/
noncomputable def sdeK (χ : ℝ → ℝ) (d : ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (z w : Phase) : Phase :=
  (fderiv ℝ (fun y => Φ 0 s y) (Φ s 0 z))
    (0, regularisedKernel 2 χ d (sdyX Φ s z w) - regularisedRieszField 2 χ d g s (position (Φ s 0 z)))

/-- The field `sdeE s z = D(Φ_{0,s})(Φ_{s,0} z) (0, E_s(x_z))`. -/
noncomputable def sdeE (χ : ℝ → ℝ) (d : ℝ) (g : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (s : ℝ) (z : Phase) : Phase :=
  (fderiv ℝ (fun y => Φ 0 s y) (Φ s 0 z)) (0, regularisedRieszField 2 χ d g s (position (Φ s 0 z)))

/-- The first marginal derivative `D₁Q(z,w) = ∂_z Q(z,w)`, a linear form on phase space. -/
noncomputable def sdeD1 (Q : Phase → Phase → ℝ) (z w : Phase) : Phase →L[ℝ] ℝ :=
  fderiv ℝ (fun a : Phase => Q a w) z

/-- The kernel `(T*Q + QT)(z,z') = ∫ (W_s(w,z) Q(w,z') + Q(z,w) W_s(w,z')) dμ(w)`. -/
noncomputable def sdeTQ (μ : Measure Phase) (W : ℝ → Phase → Phase → ℝ) (s : ℝ)
    (Q : Phase → Phase → ℝ) (z z' : Phase) : ℝ :=
  ∫ w, (W s w z * Q w z' + Q z w * W s w z') ∂μ

/-- The error functional
`sdeErr s Q ξ = N⁻² ∑_i ∑_{j≠i} ∑_{k≠i} D₁Q(ξ_i,ξ_j)(sdeK s ξ_i ξ_k)
  - N⁻² ∑_i ∑_{j≠i} D₁Q(ξ_i,ξ_j)(sdeE s ξ_i)
  + pairKernelAverage (T*Q+QT) ξ + ∫∫ Q(z,z') W_s(z,z') dμ dμ`. -/
noncomputable def sdeErr {N : ℕ} (χ : ℝ → ℝ) (d : ℝ) (g : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (μ : Measure Phase) (W : ℝ → Phase → Phase → ℝ)
    (s : ℝ) (Q : Phase → Phase → ℝ) (ξ : Config N) : ℝ :=
  ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
      sdeD1 Q (ξ i) (ξ j) (sdeK χ d g Φ s (ξ i) (ξ k))
    - ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      sdeD1 Q (ξ i) (ξ j) (sdeE χ d g Φ s (ξ i))
    + pairKernelAverage (sdeTQ μ W s Q) ξ
    + ∫ z, (∫ z', Q z z' * W s z z' ∂μ) ∂μ

end RieszChaos.ProofsB
