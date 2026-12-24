module
public import RepulsiveChaos.Setting.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Definitions of the convex-analysis interface X1–X5

Moved from `Infra/Convex.lean` with unchanged text; the statements are there, the proofs in `Infra/Convex/*.lean`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter
open scoped ENNReal Topology

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def ConvexLip {d : ℕ} (φ : Space d → ℝ) : Prop :=
  ConvexOn ℝ univ φ ∧ LipschitzWith 1 φ

def supportSlopes {d : ℕ} (φ : Space d → ℝ) (x : Space d) : Set (Space d) :=
  {ξ | ∀ y, φ x + inner ℝ ξ (y-x) ≤ φ y}

def slopeImage {d : ℕ} (φ : Space d → ℝ) (S : Set (Space d)) : Set (Space d) :=
  ⋃ x ∈ S, supportSlopes φ x

def SelfAdjointNonneg {d : ℕ} (L : Space d →L[ℝ] Space d) : Prop :=
  (∀ x y, inner ℝ (L x) y = inner ℝ x (L y)) ∧
  ∀ x, 0 ≤ inner ℝ (L x) x

noncomputable def mapMatrix {d : ℕ} (L : Space d →L[ℝ] Space d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => (L (EuclideanSpace.single j 1)) i

noncomputable def hessianMatrix {d : ℕ} (φ : Space d → ℝ) (x : Space d) :
    Matrix (Fin d) (Fin d) ℝ :=
  mapMatrix (fderiv ℝ (gradient φ) x)

def PSD {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i j, M i j = M j i) ∧
  ∀ x : Space d, 0 ≤ ∑ i, ∑ j, x i * M i j * x j

noncomputable def pairTrace {d : ℕ} (M A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i, ∑ j, M i j * A j i

def AdmissibleTest {d : ℕ} (φ : Space d → ℝ) : Prop :=
  ConvexLip φ ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖fderiv ℝ (gradient φ) x‖ ≤ B

noncomputable def outerMatrix {d : ℕ} (x : Space d) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => x i * x j

noncomputable def spaceTimeVector {d : ℕ} (t : ℝ) (x : Space d) : Space (d+1) :=
  ∑ i : Fin (d+1), EuclideanSpace.single i (Fin.cases t (fun j => x j) i)

noncomputable def sineAngle (v w : Space 3) : ℝ := Real.sqrt (1-(inner ℝ v w)^2)

noncomputable def width {d : ℕ} (K : Set (Space d)) (y : Space d) : ℝ :=
  sSup {r | ∃ ξ ∈ K, ∃ ζ ∈ K, r = inner ℝ (ξ-ζ) y}

noncomputable def cubeIndex (R : ℝ) (offset x : Space 3) : Fin 3 → ℤ :=
  fun i => Int.floor ((x i - offset i)/R)

/-- X1: finite-site dual functional with positive weights.
    For n=0 it is never used; all statements require n≥1. -/
noncomputable def atomicDual {d n : ℕ} (z : Fin n → Space d) (a b : Fin n → ℝ) : ℝ :=
  (∫ v in Metric.closedBall (0 : Space d) 1,
    sSup (Set.range (fun i : Fin n => inner ℝ (z i) v-b i))) /
    (volume (Metric.closedBall (0 : Space d) 1)).toReal + ∑ i, a i * b i

def winningCell {d n : ℕ} (z : Fin n → Space d) (b : Fin n → ℝ) (i : Fin n) :
    Set (Space d) :=
  {v | v ∈ Metric.closedBall (0 : Space d) 1 ∧
    ∀ j, inner ℝ (z j) v-b j ≤ inner ℝ (z i) v-b i}

end RepulsiveChaos
