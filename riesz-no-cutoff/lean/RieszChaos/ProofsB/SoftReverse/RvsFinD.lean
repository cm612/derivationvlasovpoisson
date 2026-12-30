module

public import RieszChaos.ProofsB.SoftReverse.RvsFinC

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω] {X : Type} [Fintype X]

/-- Cell-pair value `K x y = (√μ(x))⁻¹ (√μ(y))⁻¹ M x y`; the averaged kernel equals `K x y`
on the product cell `cell x × cell y`. -/
noncomputable def rvsK (μ : Measure Ω) (c : Ω → X) (F : Ω × Ω → ℝ) (x y : X) : ℝ :=
  (rvsSq μ c x)⁻¹ * (rvsSq μ c y)⁻¹ * rvsFinM μ c F x y

lemma rvsPr_eq (μ : Measure Ω) (c : Ω → X) (F : Ω × Ω → ℝ) (z w : Ω) :
    rvsPr μ c F z w = rvsK μ c F (c z) (c w) := by
  unfold rvsPr rvsK
  rw [Finset.sum_eq_single (c z)]
  · rw [Finset.sum_eq_single (c w)]
    · simp only [rvsCv, if_true]
      ring
    · intro y _ hy
      simp [rvsCv, Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    simp [rvsCv, Ne.symm hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The averaged kernel is a finite sum of cell-indicators. -/
lemma rvsPr_eq_sum (μ : Measure Ω) (c : Ω → X) (F : Ω × Ω → ℝ) (q : Ω × Ω) :
    rvsPr μ c F q.1 q.2 = ∑ x, ∑ y, (rvsA c x y).indicator (fun _ => rvsK μ c F x y) q := by
  rw [rvsPr_eq]
  rw [Finset.sum_eq_single (c q.1)]
  · rw [Finset.sum_eq_single (c q.2)]
    · simp [rvsA]
    · intro y _ hy
      simp [rvsA, Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    simp [rvsA, Ne.symm hx]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma rvsPr_on_cell (μ : Measure Ω) (c : Ω → X) (F : Ω × Ω → ℝ) {x y : X} {q : Ω × Ω}
    (hq : q ∈ rvsA c x y) : rvsPr μ c F q.1 q.2 = rvsK μ c F x y := by
  rw [rvsPr_eq]
  have h1 : c q.1 = x := hq.1
  have h2 : c q.2 = y := hq.2
  rw [h1, h2]

lemma rvsPr_meas (μ : Measure Ω) (c : Ω → X) (hc : ∀ x, MeasurableSet (c ⁻¹' {x}))
    (F : Ω × Ω → ℝ) : Measurable (fun q : Ω × Ω => rvsPr μ c F q.1 q.2) := by
  have : (fun q : Ω × Ω => rvsPr μ c F q.1 q.2) =
      fun q => ∑ x, ∑ y, (rvsA c x y).indicator (fun _ => rvsK μ c F x y) q := by
    funext q; exact rvsPr_eq_sum μ c F q
  rw [this]
  refine Finset.measurable_sum _ fun x _ => Finset.measurable_sum _ fun y _ => ?_
  exact measurable_const.indicator (rvsA_meas c hc x y)

/-- The product cell has `μ ⊗ μ`-measure `μ(cell x) μ(cell y)`. -/
lemma rvsA_real {μ : Measure Ω} [IsProbabilityMeasure μ] (c : Ω → X) (x y : X) :
    (μ.prod μ).real (rvsA c x y) = μ.real (c ⁻¹' {x}) * μ.real (c ⁻¹' {y}) := by
  unfold rvsA
  rw [measureReal_def, measureReal_def, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]

/-- Bound on the cell coefficient: `|K| ≤ B` whenever `|F| ≤ B`. -/
lemma rvsK_bound {μ : Measure Ω} [IsProbabilityMeasure μ] (c : Ω → X)
    (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) {F : Ω × Ω → ℝ}
    {B : ℝ} (hB0 : 0 ≤ B) (hFB : ∀ q, |F q| ≤ B) (x y : X) :
    |rvsK μ c F x y| ≤ B := by
  unfold rvsK rvsFinM
  have hI : |∫ q, (rvsA c x y).indicator F q ∂(μ.prod μ)| ≤
      B * ((μ.prod μ).real (rvsA c x y)) := by
    have hint : Integrable ((rvsA c x y).indicator (fun _ => B)) (μ.prod μ) :=
      (integrable_const B).indicator (rvsA_meas c hc x y)
    have h1 : ‖∫ q, (rvsA c x y).indicator F q ∂(μ.prod μ)‖ ≤
        ∫ q, (rvsA c x y).indicator (fun _ => B) q ∂(μ.prod μ) := by
      refine norm_integral_le_of_norm_le hint (ae_of_all _ fun q => ?_)
      by_cases hq : q ∈ rvsA c x y
      · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, Real.norm_eq_abs]
        exact hFB q
      · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]
        simp
    rw [integral_indicator_const B (rvsA_meas c hc x y), smul_eq_mul, Real.norm_eq_abs] at h1
    linarith
  rw [rvsA_real c] at hI
  set p := μ.real (c ⁻¹' {x}) with hp
  set r := μ.real (c ⁻¹' {y}) with hr
  have hpos : 0 ≤ p := measureReal_nonneg
  have hpos' : 0 ≤ r := measureReal_nonneg
  show |(Real.sqrt p)⁻¹ * (Real.sqrt r)⁻¹ *
    ((∫ q, (rvsA c x y).indicator F q ∂(μ.prod μ)) * ((Real.sqrt p)⁻¹ * (Real.sqrt r)⁻¹))| ≤ B
  rcases eq_or_lt_of_le hpos with hp0 | hp0
  · rw [← hp0]; simp [hB0]
  rcases eq_or_lt_of_le hpos' with hr0 | hr0
  · rw [← hr0]; simp [hB0]
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.2 hp0
  have ht : 0 < Real.sqrt r := Real.sqrt_pos.2 hr0
  have hs2 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hpos
  have ht2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hpos'
  have eq : (Real.sqrt p)⁻¹ * (Real.sqrt r)⁻¹ *
      ((∫ q, (rvsA c x y).indicator F q ∂(μ.prod μ)) * ((Real.sqrt p)⁻¹ * (Real.sqrt r)⁻¹)) =
      (∫ q, (rvsA c x y).indicator F q ∂(μ.prod μ)) / (Real.sqrt p ^ 2 * Real.sqrt r ^ 2) := by
    field_simp
  rw [eq, hs2, ht2, abs_div, abs_of_pos (mul_pos hp0 hr0), div_le_iff₀ (mul_pos hp0 hr0)]
  linarith

end RieszChaos.ProofsB
