module

public import RieszChaos.ProofsB.SoftReverse.RvsFinB

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {X : Type} [Fintype X]

/-! ### Cell averaging operator

For a finite measurable partition `c : Ω → X` of `(Ω, μ)` (cells `c⁻¹{x}`) we use the
normalised cell indicators `rvsCv x z = 1_{c z = x} / √(μ(cell x))`, the cell-pair
coefficients `rvsFinM F x y = (∫_{cell x × cell y} F) / (√μ(cell x) √μ(cell y))`, and the
averaged kernel `rvsPr F z w = Σ_{x,y} rvsCv x z · rvsFinM F x y · rvsCv y w`. -/

/-- `√μ(cell x)`. -/
noncomputable def rvsSq (μ : Measure Ω) (c : Ω → X) (x : X) : ℝ :=
  Real.sqrt (μ.real (c ⁻¹' {x}))

/-- Normalised cell indicator. -/
noncomputable def rvsCv (μ : Measure Ω) (c : Ω → X) (x : X) (z : Ω) : ℝ :=
  if c z = x then (rvsSq μ c x)⁻¹ else 0

/-- Product cell `cell x × cell y`. -/
def rvsA (c : Ω → X) (x y : X) : Set (Ω × Ω) := (c ⁻¹' {x}) ×ˢ (c ⁻¹' {y})

/-- Cell-pair coefficient of a kernel. -/
noncomputable def rvsFinM (μ : Measure Ω) (c : Ω → X) (F : Ω × Ω → ℝ) (x y : X) : ℝ :=
  (∫ q, (rvsA c x y).indicator F q ∂(μ.prod μ)) * ((rvsSq μ c x)⁻¹ * (rvsSq μ c y)⁻¹)

/-- Averaged kernel. -/
noncomputable def rvsPr (μ : Measure Ω) (c : Ω → X) (F : Ω × Ω → ℝ) (z w : Ω) : ℝ :=
  ∑ x, ∑ y, rvsCv μ c x z * rvsFinM μ c F x y * rvsCv μ c y w

lemma rvsCell_meas (c : Ω → X) (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) (x : X) :
    MeasurableSet (c ⁻¹' {x}) := hc x

lemma rvsCv_meas (μ : Measure Ω) (c : Ω → X) (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) (x : X) :
    Measurable (rvsCv μ c x) := by
  unfold rvsCv
  exact Measurable.ite (hc x) measurable_const measurable_const

lemma rvsSq_sq (μ : Measure Ω) (c : Ω → X) (x : X) :
    (rvsSq μ c x)⁻¹ ^ 2 = (μ.real (c ⁻¹' {x}))⁻¹ := by
  unfold rvsSq
  rw [inv_pow, Real.sq_sqrt measureReal_nonneg]

lemma rvsSq_mul_inv (μ : Measure Ω) (c : Ω → X) (x : X) :
    (rvsSq μ c x)⁻¹ * rvsSq μ c x = if μ.real (c ⁻¹' {x}) = 0 then 0 else 1 := by
  unfold rvsSq
  by_cases h : μ.real (c ⁻¹' {x}) = 0
  · simp [h]
  · have hpos : 0 < Real.sqrt (μ.real (c ⁻¹' {x})) :=
      Real.sqrt_pos.2 (lt_of_le_of_ne measureReal_nonneg (Ne.symm h))
    simp [h, inv_mul_cancel₀ hpos.ne']

/-- Sums over a finite measurable partition. -/
lemma rvsIntegral_fibres {β : Type*} [MeasurableSpace β] {Y : Type} [Fintype Y]
    (ν : Measure β) {g : β → Y} (hg : ∀ y, MeasurableSet (g ⁻¹' {y})) (F : β → ℝ)
    (hF : Integrable F ν) :
    ∫ b, F b ∂ν = ∑ y, ∫ b, (g ⁻¹' {y}).indicator F b ∂ν := by
  have hpt : F = fun b => ∑ y, (g ⁻¹' {y}).indicator F b := by
    funext b
    rw [Finset.sum_eq_single (g b)]
    · simp [Set.indicator]
    · intro y _ hy
      have : b ∉ g ⁻¹' {y} := fun h => hy (by simpa using h.symm)
      simp [Set.indicator, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_lhs => rw [hpt]
  rw [integral_finsetSum]
  intro y _
  exact hF.indicator (hg y)

lemma rvsA_meas (c : Ω → X) (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) (x y : X) :
    MeasurableSet (rvsA c x y) := (hc x).prod (hc y)

/-- The product cells partition `Ω × Ω`. -/
lemma rvsIntegral_prod_cells (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → X)
    (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) (F : Ω × Ω → ℝ) (hF : Integrable F (μ.prod μ)) :
    ∫ q, F q ∂(μ.prod μ) = ∑ x, ∑ y, ∫ q, (rvsA c x y).indicator F q ∂(μ.prod μ) := by
  have hset : ∀ x y : X, (fun q : Ω × Ω => (c q.1, c q.2)) ⁻¹' {(x, y)} = rvsA c x y := by
    intro x y; ext q; simp [rvsA, Prod.ext_iff]
  have hg : ∀ p : X × X, MeasurableSet ((fun q : Ω × Ω => (c q.1, c q.2)) ⁻¹' {p}) := by
    intro p
    obtain ⟨x, y⟩ := p
    rw [hset]; exact rvsA_meas c hc _ _
  have h := rvsIntegral_fibres (μ.prod μ) hg F hF
  rw [h, Fintype.sum_prod_type]
  simp only [hset]

end RieszChaos.ProofsB
