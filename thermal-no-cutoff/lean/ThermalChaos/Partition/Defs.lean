module
public import ThermalChaos.Infra.OneSidedDefs
public import ThermalChaos.Infra.FlowDefs

/-! Definitions of the directory `Partition`, moved verbatim from the statement files, so that the proof files can use
them without importing open statements. -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory InformationTheory Set ProbabilityTheory
open scoped ENNReal

/-- Positions of a phase configuration. -/
def configPos {g : Geometry} {N : ℕ} (Z : Config g N) : Fin N → Position g := fun i => (Z i).1

/-- Law of `N` positions of which the first `k` coordinates are prescribed to the values
`x 0, ..., x (k-1)` and the remaining ones are i.i.d. `mu`.  Explicit product integrals replace
conditional expectations given `X_1,...,X_k` (AUDIT E16).  Entries `x i` with `k ≤ i` are unused. -/
noncomputable def markedLaw (g : Geometry) (ρ : Position g → ℝ) (k : ℕ) {N : ℕ}
    (x : Fin N → Position g) : Measure (Fin N → Position g) :=
  Measure.pi fun i => if (i : ℕ) < k then Measure.dirac (x i) else mu g ρ

/-- The prescribed positions (first `k` indices) are pairwise distinct in the periodic metric.
Needed wherever the Coulomb kernel itself is evaluated on two prescribed marks. -/
def MarksDistinct (g : Geometry) (k : ℕ) {N : ℕ} (x : Fin N → Position g) : Prop :=
  ∀ i j : Fin N, i ≠ j → (i : ℕ) < k → (j : ℕ) < k →
    0 < distance g (x i).val (x j).val

/-- `j(x) = (1/r - 1/q)_+`, `r` the periodic distance, `1/q = N` (TeX L470).  Lean's `1/0 = 0`
makes `j(0) = 0`; the paper's value `+∞` at coinciding points is never used: every statement
below that evaluates `j` assumes pairwise positive distances or integrates against a law with no
atoms. -/
noncomputable def jKernel (g : Geometry) (N : ℕ) (x : Pos) : ℝ :=
  max (1 / distance g x 0 - (q N)⁻¹) 0

/-- `h = H_a - j` extended continuously at the singular set (TeX L470-471).  On `r < q` one has
`H_a - j = 1/q - (|·|⁻¹ * ν_a)(x)`, whence the value at `r = 0`; elsewhere `h = shortGreen - j`
(`shortGreen` is `H_a`, periodised in the torus: `Infra/Green.lean`). -/
noncomputable def hKernel (g : Geometry) (a : ℝ) (N : ℕ) (x : Pos) : ℝ :=
  if distance g x 0 = 0 then (q N)⁻¹ - smoothGreen (.trap 1) a 0
  else shortGreen g a x - jKernel g N x

/-- Pairwise positive periodic distance of an array of positions (no coincidences). -/
def PosDistinct (g : Geometry) {N : ℕ} (X : Fin N → Position g) : Prop :=
  ∀ i j : Fin N, i ≠ j → 0 < distance g (X i).val (X j).val

/-- `L := B_g`, the centred sum of the smooth part (TeX L476). -/
noncomputable def Lval (g : Geometry) (a : ℝ) (ρ : Position g → ℝ) {N : ℕ}
    (X : Fin N → Position g) : ℝ :=
  Bkernel (mu g ρ) (fun x y : Position g => smoothGreen g a (x.val - y.val)) N X

/-- `D := B_h`, centred sum of the capped short-range part (TeX L476). -/
noncomputable def Dval (g : Geometry) (a : ℝ) (ρ : Position g → ℝ) {N : ℕ}
    (X : Fin N → Position g) : ℝ :=
  Bkernel (mu g ρ) (fun x y : Position g => hKernel g a N (x.val - y.val)) N X

/-- `J := q Σ_{i<j} j(X_i - X_j)` (TeX L476), not centred. -/
noncomputable def Jval (g : Geometry) {N : ℕ} (X : Fin N → Position g) : ℝ :=
  q N * ∑ i, ∑ j ∈ Finset.Ioi i, jKernel g N ((X i).val - (X j).val)

/-- Row sum `q Σ_{j≠i} h(X_i - X_j)` and `R := max_i` of it (TeX L471).  For `N = 0` the
supremum is the junk value `0`; every statement uses `N ≥ 2`. -/
noncomputable def rowSum (g : Geometry) (a : ℝ) {N : ℕ} (X : Fin N → Position g)
    (i : Fin N) : ℝ :=
  q N * ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), hKernel g a N ((X i).val - (X j).val)

noncomputable def Rval (g : Geometry) (a : ℝ) {N : ℕ} (X : Fin N → Position g) : ℝ :=
  ⨆ i, rowSum g a X i

end ThermalChaos
