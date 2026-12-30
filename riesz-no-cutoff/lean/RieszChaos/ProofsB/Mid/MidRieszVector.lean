module
public import Mathlib.Analysis.InnerProductSpace.Dual
public import RieszChaos.ProofsB.Mid.MidN7IKActual
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
/-- The real Riesz isometry from scalar velocity covectors to the
vector gradients used in the manuscript. -/
noncomputable def midRieszCLM : (Pos→L[ℝ] ℝ)→L[ℝ] Pos :=
  (InnerProductSpace.toDual ℝ Pos).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem mid_riesz_apply (D : Pos→L[ℝ] ℝ) (w : Pos) : ⟪midRieszCLM D,w⟫_ℝ=D w :=
  InnerProductSpace.toDual_symm_apply

theorem mid_riesz_norm (D : Pos→L[ℝ] ℝ) : ‖midRieszCLM D‖=‖D‖ :=
  (InnerProductSpace.toDual ℝ Pos).symm.norm_map D
end RieszChaos.ProofsB
