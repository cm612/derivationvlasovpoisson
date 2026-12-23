module
public import RepulsiveChaos.Setting.Basic

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set
open Classical
open scoped ENNReal

def GridCell := Fin 3 → ℤ

/-- Closed cubes; common boundary is an intersection (not a half-open partition). -/
def closedCube (d : ℝ) (c : GridCell) : Set Pos :=
  {x | ∀ k : Fin 3, d*(c k:ℝ) ≤ x k ∧ x k ≤ d*((c k:ℝ)+1)}

/-- C5: cube-shape product estimate for all disjoint connected occupied sets.
This is the deterministic combinatorial family of shapes, not actual selected
particle paths. Cardinality count and speed sum are separate inequalities. -/
def CubeConnected (d : ℝ) (S : Finset GridCell) : Prop :=
  ∀ c ∈ S, ∀ c' ∈ S, Relation.ReflTransGen
    (fun x y => x ∈ S ∧ y ∈ S ∧ ((closedCube d x) ∩ (closedCube d y)).Nonempty) c c'

def inCubes (d : ℝ) (S : Finset GridCell) (x : Pos) : Prop :=
  ∃ c ∈ S, x ∈ closedCube d c

noncomputable def occupiedLabels {N : ℕ} (d : ℝ) (S : Finset GridCell)
    (Z : Config N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => inCubes d S (Z i).1)

end RepulsiveChaos
