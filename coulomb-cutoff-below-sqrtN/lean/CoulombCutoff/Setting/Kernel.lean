module

public import CoulombCutoff.Setting.PhaseSpace

/-!
# The Coulomb kernel

Realises the kernel `K(x) = ω x / |x|³` of rev4 §1 / rev3 §1 (`ω = 1` repulsive,
`ω = -1` attractive), node A.Set.3. Junk value: `coulombKernel ω 0 = 0`.
-/

@[expose] public section

namespace CoulombCutoff

/-- The Coulomb kernel `K(x) = ω x / |x|³` (A.Set.3), with `coulombKernel ω 0 = 0`. -/
noncomputable def coulombKernel (ω : ℝ) (x : Pos) : Pos := (ω * (‖x‖ ^ 3)⁻¹) • x

end CoulombCutoff
