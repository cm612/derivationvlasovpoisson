module

public import CoulombCutoff.Conventions
public import CoulombCutoff.Setting.PhaseSpace
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# "With parameter `A`": the exceptional-set pattern of rev4 §3

Realises the convention at the start of rev4 §3 (`sec:product`): an estimate holds *with
parameter `A`* if its exception has probability at most `e^{-A p}`, for any fixed `A ≥ 1` and `N`
sufficiently large (here `p = N^{7/50}`, `pScale N`). Supports nodes A.S3.1-A.S3.13.

Lean form: `ParamExceptional A N μ S` says that the set `S ⊆ Config N` has (outer) measure at most
`e^{-A p}` under `μ^{⊗N}`. The quantifier pattern "for every `A ≥ 1` there is `N₀` such that for
`N ≥ N₀`" is written out in each theorem (the order of `∃ N₀`, `∃ C_A` after `∀ A` and before the
data, so that `N₀` is uniform over the admissible `μ`, `f`, `t`, as the later sections need).
Differs from the paper: the outer measure is used (no measurability of exceptional sets, cf. D3).

Main declarations: `ParamExceptional`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The exceptional set `S` has probability at most `e^{-A p}` under `μ^{⊗N}`
("with parameter `A`", rev4 §3; `p = N^{7/50}`). -/
def ParamExceptional (A : ℝ) (N : ℕ) (μ : Measure Phase) (S : Set (Config N)) : Prop :=
  Measure.pi (fun _ : Fin N => μ) S ≤ ENNReal.ofReal (Real.exp (-(A * pScale N)))

end CoulombCutoff
