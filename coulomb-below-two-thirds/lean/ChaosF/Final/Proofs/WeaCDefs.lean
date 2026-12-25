module

public import ChaosF.Final.Proofs.WeaDefs

/-! # Part W2: the two cut-off field definitions of the split (moved from `WeaSplit.lean`, identical bodies). -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set
open scoped ENNReal ContDiff

/-- The cut field `E_eps(x) = ∫ f(z) K_eps(x - z.1) dz` (phase-space integral, `K_eps = coreForce`). -/
noncomputable def weaCutField (ζ : ℝ → ℝ) (ε : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (x : Pos) : Pos :=
  ∫ z : Phase, f t z • coreForce ζ ε (x - z.1)

/-- The cut convolution `(K_eps * J)(x) = ∫ K_eps(x - y) . J(y) dy`. -/
noncomputable def weaCutConv (ζ : ℝ → ℝ) (ε : ℝ) (J : Pos → Pos) (x : Pos) : ℝ :=
  ∫ y : Pos, inner ℝ (coreForce ζ ε (x - y)) (J y)

end ChaosF
