module

public import ChaosF.Setting.General
public import RepulsiveChaos.Step.Virial.Defs

/-! # Part F, Section 2: definitions for `Section2/Virial.lean` -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

export RepulsiveChaos (activeLabels)

/-- The magnitude `F_ij = q |K(x_ij)|` of the pair acceleration. -/
noncomputable def pairAcceleration {N : ℕ} (K : Pos → Pos) (Z : Config N) (i j : Fin N) : ℝ :=
  charge N * ‖K ((Z i).1 - (Z j).1)‖

/-- The exterior acceleration of `i` with respect to the set `m`. -/
noncomputable def exteriorAcceleration {N : ℕ} (K : Pos → Pos) (m : Finset (Fin N)) (Z : Config N) (i : Fin N) : Pos :=
  charge N • ∑ j ∈ Finset.univ.filter (fun j => j ∉ m), K ((Z i).1 - (Z j).1)

end ChaosF
