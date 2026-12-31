module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Accounting for successive adjoints, abstract form (TeX L1786–1822)

A block is an index `e : ι` with coordinates `κ`. `W E` is the weight of the
connected graphs which join all the blocks of `E`. The class `SgqCl` contains
the functions attached to the blocks `E`: a derivative in a mark of the block
`k` attaches `k`. `P` is the space of all parameters (number of particles, time,
frozen marks), so all constants are uniform in `P`. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

variable {ι κ P : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Partial derivative in the coordinate `c = (block, component)`. -/
noncomputable def sgqPd (c : ι × κ) (g : (ι × κ → ℝ) → ℝ) : (ι × κ → ℝ) → ℝ :=
  fun x => fderiv ℝ g x (Pi.single c 1)

/-- The abstract properties of the graph weights. -/
structure SgqWeight (U : P → Set (ι × κ → ℝ)) (W : P → Finset ι → (ι × κ → ℝ) → ℝ) : Prop where
  isOpen : ∀ p, IsOpen (U p)
  nonneg : ∀ p E x, 0 ≤ W p E x
  one : ∀ p e x, x ∈ U p → W p {e} x = 1
  mul : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ∀ x ∈ U p, ∀ E₁ E₂ : Finset ι, (E₁ ∩ E₂).Nonempty →
    W p E₁ x * W p E₂ x ≤ C * W p (E₁ ∪ E₂) x
  mono : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ∀ x ∈ U p, ∀ E₁ E₂ : Finset ι, E₁.Nonempty → E₁ ⊆ E₂ →
    W p E₂ x ≤ C * W p E₁ x

/-- Smooth functions attached to the blocks `E`, with a scale `b` and `m` derivatives. -/
def SgqCl (U : P → Set (ι × κ → ℝ)) (W : P → Finset ι → (ι × κ → ℝ) → ℝ) (b : P → ℝ) :
    ℕ → Finset ι → (P → (ι × κ → ℝ) → ℝ) → Prop
  | 0, E, g => (∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (g p) (U p)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ∀ x ∈ U p, |g p x| ≤ C * b p * W p E x
  | m + 1, E, g => ((∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (g p) (U p)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ∀ x ∈ U p, |g p x| ≤ C * b p * W p E x) ∧
      ∀ c : ι × κ, SgqCl U W b m (insert c.1 E) (fun p => sgqPd c (g p))

/-- The adjoint, for the density `exp ℓ`, of the field `∑ c, (A⁻¹) c e ∂_c`. -/
noncomputable def sgqAdj (A : (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ)
    (l : (ι × κ → ℝ) → ℝ) (e : ι × κ) (φ : (ι × κ → ℝ) → ℝ) : (ι × κ → ℝ) → ℝ :=
  fun x => -(∑ c, sgqPd c (fun y => (A y)⁻¹ c e * φ y) x)
    - φ x * ∑ c, (A x)⁻¹ c e * sgqPd c l x

/-- Successive adjoints, the head of the list first. -/
noncomputable def sgqAdjs (A : (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ)
    (l : (ι × κ → ℝ) → ℝ) : List (ι × κ) → ((ι × κ → ℝ) → ℝ) → (ι × κ → ℝ) → ℝ
  | [], φ => φ
  | e :: es, φ => sgqAdjs A l es (sgqAdj A l e φ)

/-- The diagonal block of a matrix. -/
def sgqDiag (A : Matrix (ι × κ) (ι × κ) ℝ) (e : ι) : Matrix κ κ ℝ :=
  A.submatrix (fun a => (e, a)) (fun a => (e, a))

/-- Bounds on the differential `A` of the endpoint map and on the logarithm `l`
of the density. `β` is the gain `b'/h`. Only `M` derivatives are controlled. -/
structure SgqData (M : ℕ) (U : P → Set (ι × κ → ℝ)) (W : P → Finset ι → (ι × κ → ℝ) → ℝ)
    (β : P → ℝ) (A : P → (ι × κ → ℝ) → Matrix (ι × κ) (ι × κ) ℝ)
    (l : P → (ι × κ → ℝ) → ℝ) : Prop where
  beta : ∀ p, 0 ≤ β p ∧ β p ≤ 1
  smooth_l : ∀ p, ContDiffOn ℝ (⊤ : ℕ∞) (l p) (U p)
  entry : ∀ m ≤ M, ∀ i j, SgqCl U W (fun _ => 1) m {i.1, j.1} (fun p x => A p x i j)
  symm : ∀ p, ∀ x ∈ U p, ∀ i j c,
    sgqPd c (fun y => A p y i j) x = sgqPd j (fun y => A p y i c) x
  det : ∀ p, ∀ x ∈ U p, IsUnit (A p x).det
  inv : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ∀ x ∈ U p, ∀ i j,
    |(A p x)⁻¹ i j| ≤ C * W p {i.1, j.1} x
  det_diag : ∀ p, ∀ x ∈ U p, ∀ e, IsUnit (sgqDiag (A p x) e).det
  inv_diag : ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ∀ x ∈ U p, ∀ e a a',
    |(sgqDiag (A p x) e)⁻¹ a a'| ≤ C
  volume : ∀ m ≤ M, ∀ e a, SgqCl U W β m {e} (fun p x =>
    ∑ b, ∑ b', (sgqDiag (A p x) e)⁻¹ b b' * sgqPd (e, a) (fun y => A p y (e, b') (e, b)) x)
  density : ∀ m ≤ M, ∀ c, SgqCl U W β m {c.1} (fun p => sgqPd c (l p))

/-- The factors of the blocks (score differences): a derivative in the mark of the
same block gains `β`. -/
structure SgqFactor (M : ℕ) (U : P → Set (ι × κ → ℝ)) (W : P → Finset ι → (ι × κ → ℝ) → ℝ)
    (β : P → ℝ) (Δ : ι → P → (ι × κ → ℝ) → ℝ) : Prop where
  cls : ∀ m ≤ M, ∀ e, SgqCl U W (fun _ => 1) m {e} (Δ e)
  gain : ∀ m ≤ M, ∀ e a, SgqCl U W β m {e} (fun p => sgqPd (e, a) (Δ e p))

/-- Sum over the partitions of the blocks: an isolated block pays `β`, the others
are joined by graphs. -/
noncomputable def sgqPrice (W : Finset ι → ℝ) (β : ℝ) : ℝ :=
  ∑ Q : Finpartition (Finset.univ : Finset ι), ∏ E ∈ Q.parts, if E.card = 1 then β else W E

/-- A family of sets of blocks is connected. -/
def SgqConn (𝓕 : Finset (Finset ι)) : Prop :=
  ∀ 𝓖 ⊆ 𝓕, 𝓖.Nonempty → 𝓖 ≠ 𝓕 → ((𝓖.sup id) ∩ ((𝓕 \ 𝓖).sup id)).Nonempty

open scoped Classical in
/-- The weight generated by elementary weights `w₀ ≤ 1`: sum over the connected
families of sets which cover `E`. -/
noncomputable def sgqHull (w₀ : Finset ι → ℝ) (E : Finset ι) : ℝ :=
  if E.card ≤ 1 then 1 else
    ∑ 𝓕 : Finset (Finset ι), if SgqConn 𝓕 ∧ E ⊆ 𝓕.sup id then ∏ F ∈ 𝓕, w₀ F else 0

end RieszChaos.ProofsB
