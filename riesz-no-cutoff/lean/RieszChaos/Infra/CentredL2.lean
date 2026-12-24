module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Group.Submodule
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# The centred real Hilbert space `HH = L²₀(μ)`

This module formalises the real Hilbert space `HH := L²₀(f_in)` implicit in
`Coulomb-subcritical-rev1.tex`, lines 132–138: `HH` is the space of real
`L²(μ)` classes with zero average, where `μ` is the reference finite measure
(`f_in dz` in the paper, a probability measure; any finite measure is enough
for the construction below).  The subscript zero of TeX 134–135 is realised
literally as the kernel of the continuous integration functional on
`L²(μ)`, not as an abstract substitute.

The construction uses the finite-measure fact that the constant class `1`
belongs to real `L²(μ)`; the integration functional is then the continuous
linear functional `f ↦ ⟪1, f⟫`.  Its closed kernel is a submodule of
`L²(μ)`, equipped here with the restricted normed additive, real inner-product
and complete-space instances.  The coercion to `L²(μ)`, the zero-average
membership criterion, the zero element and a concrete nonzero element (for
counting measure on `Bool`) are provided.  There are no open existence
obligations in this module.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace RieszChaos

universe u

variable {α : Type u} [MeasurableSpace α]

/-- The continuous linear integration functional `f ↦ ∫ x, f x ∂μ` on the
real `L²(μ)` space for a finite measure `μ`.  It is realised as the inner
product with the constant class `1 ∈ L²(μ)`, which exists because `μ` is
finite; no extra continuous-linear-functional existence hypothesis is
needed.  (TeX 132–138, especially the zero-average space of TeX 133–135.) -/
noncomputable def integralCLM₂ (μ : Measure α) [IsFiniteMeasure μ] :
    Lp ℝ 2 μ →L[ℝ] ℝ :=
  innerSL ℝ (Lp.const 2 μ (1 : ℝ))

/-- The continuous linear functional `integralCLM₂ μ` agrees with the
Bochner integral of the representative of `f`.  (TeX 132–138, especially the
zero-average condition of TeX 134–135.) -/
@[simp]
theorem integralCLM₂_apply (μ : Measure α) [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) :
    integralCLM₂ μ f = ∫ x, f x ∂μ := by
  rw [integralCLM₂, innerSL_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const (μ := μ) (p := 2) (c := (1 : ℝ))] with x hx
  rw [hx]
  simp

/-- The submodule `L²₀(μ) ⊂ L²(μ)` of `L²(μ)` classes with zero Bochner
integral, i.e. the paper's real Hilbert space `HH := L²₀(f_in)` whose
subscript zero means zero average.  (TeX 132–138, in particular
TeX 133–135.) -/
noncomputable def centredL2 (μ : Measure α) [IsFiniteMeasure μ] :
    Submodule ℝ (Lp ℝ 2 μ) :=
  LinearMap.ker (integralCLM₂ μ).toLinearMap

/-- A class `f ∈ L²(μ)` belongs to `centredL2 μ` if and only if its Bochner
integral vanishes.  (TeX 133–135.) -/
@[simp]
theorem mem_centredL2_iff (μ : Measure α) [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) :
    f ∈ centredL2 μ ↔ ∫ x, f x ∂μ = 0 := by
  rw [centredL2, LinearMap.mem_ker]
  change integralCLM₂ μ f = 0 ↔ ∫ x, f x ∂μ = 0
  rw [integralCLM₂_apply]

/-- The submodule `L²₀(μ)` is closed in `L²(μ)`, as the kernel of the
continuous integration functional.  (TeX 133–135.) -/
instance isClosed_centredL2 (μ : Measure α) [IsFiniteMeasure μ] :
    IsClosed (centredL2 μ : Set (Lp ℝ 2 μ)) := by
  rw [centredL2]
  exact ContinuousLinearMap.isClosed_ker (integralCLM₂ μ)

/-- The subtype `L²₀(μ)` carries the restricted normed additive-group
structure from `L²(μ)`.  (TeX 133–135.) -/
noncomputable instance normedAddCommGroup_centredL2 (μ : Measure α) [IsFiniteMeasure μ] :
    NormedAddCommGroup (centredL2 μ) :=
  Submodule.normedAddCommGroup (centredL2 μ)

/-- The subtype `L²₀(μ)` carries the restricted real inner-product structure
from `L²(μ)`.  (TeX 133–135.) -/
noncomputable instance innerProductSpace_centredL2 (μ : Measure α) [IsFiniteMeasure μ] :
    InnerProductSpace ℝ (centredL2 μ) :=
  Submodule.innerProductSpace (centredL2 μ)

/-- The subtype `L²₀(μ)` is a complete metric space, since it is a closed
submodule of the complete space `L²(μ)`.  (TeX 133–135.) -/
noncomputable instance completeSpace_centredL2 (μ : Measure α) [IsFiniteMeasure μ] :
    CompleteSpace (centredL2 μ) :=
  (isClosed_centredL2 μ).completeSpace_coe

/-- The space `L²₀(μ)` is nonempty: it contains the zero class, witnessing
non-vacuity of the zero-average construction.  (TeX 134–135.) -/
instance nonempty_centredL2 (μ : Measure α) [IsFiniteMeasure μ] :
    Nonempty (centredL2 μ) :=
  ⟨⟨0, (centredL2 μ).zero_mem⟩⟩

/-- The zero class of `L²(μ)` has zero integral and hence lies in `L²₀(μ)`.
(TeX 134–135.) -/
@[simp]
theorem zero_mem_centredL2 (μ : Measure α) [IsFiniteMeasure μ] :
    (0 : Lp ℝ 2 μ) ∈ centredL2 μ :=
  (centredL2 μ).zero_mem

namespace CentredL2

/-- The canonical coercion of an element of `L²₀(μ)` to its underlying
`L²(μ)` class.  (TeX 133–135.) -/
def toLp (μ : Measure α) [IsFiniteMeasure μ] (f : centredL2 μ) : Lp ℝ 2 μ :=
  f.1

/-- The named coercion `CentredL2.toLp` agrees with the subtype coercion to
`L²(μ)`.  (TeX 133–135.) -/
@[simp]
theorem coe_toLp (μ : Measure α) [IsFiniteMeasure μ] (f : centredL2 μ) :
    (CentredL2.toLp μ f : Lp ℝ 2 μ) = (f : Lp ℝ 2 μ) := rfl

/-- The norm on `L²₀(μ)` is inherited from the ambient `L²(μ)` norm.
(TeX 133–135.) -/
@[simp]
theorem norm_coe (μ : Measure α) [IsFiniteMeasure μ] (f : centredL2 μ) :
    ‖(f : Lp ℝ 2 μ)‖ = ‖f‖ := rfl

/-- The inner product on `L²₀(μ)` is inherited from the ambient `L²(μ)`
inner product.  (TeX 133–135.) -/
@[simp]
theorem inner_coe (μ : Measure α) [IsFiniteMeasure μ] (f g : centredL2 μ) :
    ⟪(f : Lp ℝ 2 μ), (g : Lp ℝ 2 μ)⟫_ℝ = ⟪f, g⟫_ℝ := rfl

/-- Every element of `L²₀(μ)` has zero Bochner integral.  (TeX 134–135.) -/
theorem integral_eq_zero (μ : Measure α) [IsFiniteMeasure μ] (f : centredL2 μ) :
    ∫ x, (f : Lp ℝ 2 μ) x ∂μ = 0 :=
  (mem_centredL2_iff μ (f : Lp ℝ 2 μ)).1 f.2

end CentredL2

/-- Counting measure on `Bool` is finite; it supplies an explicit model in
which `L²₀(μ)` has a nonzero element.  (TeX 134–135.) -/
noncomputable abbrev boolTestMeasure : Measure Bool := Measure.count

/-- The sign function on `Bool`, taking value `1` at `true` and `-1` at
`false`; its integral against counting measure is zero.  (TeX 134–135.) -/
def boolCentredFn : Bool → ℝ := fun b => if b then 1 else -1

/-- The sign function on `Bool` is square-integrable for counting measure.
(TeX 134–135.) -/
lemma boolCentredFn_memLp : MemLp boolCentredFn 2 boolTestMeasure := by
  unfold boolTestMeasure
  refine MemLp.of_bound ?_ 1 ?_
  · exact (measurable_of_finite boolCentredFn).aestronglyMeasurable
  · filter_upwards with b
    cases b <;> simp [boolCentredFn]

/-- The `L²` class of the sign function on `Bool` under counting measure.
(TeX 134–135.) -/
noncomputable def boolCentredLp : Lp ℝ 2 boolTestMeasure :=
  boolCentredFn_memLp.toLp boolCentredFn

/-- The sign class on `Bool` has zero counting integral, so it is an element
of `L²₀(μ)`.  (TeX 134–135.) -/
lemma boolCentredLp_mem : boolCentredLp ∈ centredL2 boolTestMeasure := by
  rw [mem_centredL2_iff]
  unfold boolCentredLp
  have h := boolCentredFn_memLp.coeFn_toLp
  rw [integral_congr_ae (μ := boolTestMeasure) h]
  unfold boolTestMeasure boolCentredFn
  simp [integral_count]

/-- The sign class on `Bool` is not the zero class in `L²(μ)`.
(TeX 134–135.) -/
lemma boolCentredLp_ne_zero : boolCentredLp ≠ 0 := by
  intro hzero
  have hae : boolCentredFn =ᵐ[boolTestMeasure] 0 := by
    have h1 := boolCentredFn_memLp.coeFn_toLp
    have h2 : (boolCentredLp : Bool → ℝ) =ᵐ[boolTestMeasure] 0 :=
      (MeasureTheory.Lp.eq_zero_iff_ae_eq_zero).mp hzero
    exact h1.symm.trans h2
  have hall : ∀ b, boolCentredFn b = 0 := by
    unfold boolTestMeasure at hae
    exact MeasureTheory.Measure.ae_count_iff.mp hae
  have := hall true
  simp [boolCentredFn] at this

/-- `L²₀(μ)` has a nonzero element in the concrete model `Bool` with
counting measure, in addition to containing zero.  (TeX 134–135.) -/
theorem exists_nonzero_centredL2 :
    ∃ f : centredL2 boolTestMeasure, f ≠ 0 := by
  refine ⟨⟨boolCentredLp, boolCentredLp_mem⟩, ?_⟩
  intro h
  exact boolCentredLp_ne_zero (congrArg Subtype.val h)

end RieszChaos
