module

public import ChaosF.Section4.Proofs.TrpCen
public import ChaosF.Section4.Proofs.TrpMean
public import ChaosF.Section4.Proofs.PriceImpulseUnion

/-! # Part F, far force (definitions, file TrjFarD0) at a fixed time: sums over the targets of a centred kernel, for one colouring

Abstract setting: `μ` a probability on `Phase`, `Φ : Phase → Phase → Pos` bounded, measurable, `∫ Φ(z,z') dμ(z') = 0`.
`J` = the sources, `A` = the targets, disjoint; `W(Z,z) = ∑_{j ∈ J} Φ(z,Z_j)`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset
open scoped ENNReal

variable {N : ℕ}

/-- The force at `z` of the sources `J`. -/
noncomputable def trfW (Φ : Phase → Phase → Pos) (J : Finset (Fin N)) (Z : Fin N → Phase) (z : Phase) : Pos :=
  ∑ j ∈ J, Φ z (Z j)

/-- The averaged Gram kernel `G(z',z'') = ∫ ⟪Φ(z,z'),Φ(z,z'')⟫ dμ(z)`. -/
noncomputable def trfG2 (μ : Measure Phase) (Φ : Phase → Phase → Pos) (z' z'' : Phase) : ℝ :=
  ∫ z, inner ℝ (Φ z z') (Φ z z'') ∂μ

/-- The threshold of the degenerate sum over at most `N` labels. -/
noncomputable def trfThr (N : ℕ) (B M s : ℝ) : ℝ :=
  Real.exp 1 * (RepulsiveChaos.pcCg * (8 * (N * (Real.sqrt s * Real.sqrt (B * M)) + N * (s * M) +
    Real.sqrt N * (s ^ (3 / 2 : ℝ) * Real.sqrt (B * M)) + s ^ 2 * B)))

/-- The hypotheses on the kernel: `β` the cap, `v` the second moments, `B, M` the bounds of the Gram kernel. -/
structure TrfKer (μ : Measure Phase) (Φ : Phase → Phase → Pos) (β v B M : ℝ) : Prop where
  meas : Measurable (Function.uncurry Φ)
  cap : ∀ z z', ‖Φ z z'‖ ≤ β
  cen : ∀ z, ∫ z', Φ z z' ∂μ = 0
  row : ∀ z, ∫ z', ‖Φ z z'‖ ^ 2 ∂μ ≤ v
  col : ∀ z', ∫ z, ‖Φ z z'‖ ^ 2 ∂μ ≤ v
  gram : ∀ z' z'', |trfG2 μ Φ z' z''| ≤ 8 * B
  gram1 : ∀ z', ∫ z'', |trfG2 μ Φ z' z''| ∂μ ≤ 8 * M

end ChaosF.Proofs
