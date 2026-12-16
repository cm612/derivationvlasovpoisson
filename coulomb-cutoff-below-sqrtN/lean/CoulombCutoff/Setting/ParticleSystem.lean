module

public import CoulombCutoff.Setting.CutoffKernel
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The particle system

Realises `eq:particles` (R4.1.3): `ẋ_i = v_i`, `v̇_i = (1/N) ∑_{j≠i} K_ε(x_i - x_j)`, node A.Set.7.
Lean form: statements quantify over every flow `Φ` solving the ODE (no `Classical.choose`);
existence is infrastructure I1.
-/

@[expose] public section

namespace CoulombCutoff

/-- Force on particle `i`: `(1/N) ∑_{j≠i} K_ε(x_i - x_j)` (R4.1.3). -/
noncomputable def particleForce {N : ℕ} (Kε : Pos → Pos) (Z : Config N) (i : Fin N) : Pos :=
  (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, Kε ((Z i).1 - (Z j).1)

/-- The vector field of the particle system on `Config N` (R4.1.3; A.Set.7). -/
noncomputable def particleField {N : ℕ} (Kε : Pos → Pos) (Z : Config N) : Config N :=
  fun i => ((Z i).2, particleForce Kε Z i)

/-- `Φ t Z` is the solution at time `t ∈ ℝ` of the particle system started at `Z` (A.Set.7). -/
structure IsParticleFlow {N : ℕ} (Kε : Pos → Pos) (Φ : ℝ → Config N → Config N) : Prop where
  /-- Initial condition. -/
  zero : ∀ Z, Φ 0 Z = Z
  /-- The ODE. -/
  deriv : ∀ Z t, HasDerivAt (fun s => Φ s Z) (particleField Kε (Φ t Z)) t

end CoulombCutoff
