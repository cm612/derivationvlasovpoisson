module

public import RieszChaos.ProofsB.SoftReverse.RvsFinE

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

lemma rvsA_zero {μ : Measure Ω} [IsProbabilityMeasure μ] (c : Ω → X) (x y : X)
    (h : μ.real (c ⁻¹' {x}) = 0 ∨ μ.real (c ⁻¹' {y}) = 0) : (μ.prod μ) (rvsA c x y) = 0 := by
  unfold rvsA
  rw [Measure.prod_prod]
  rcases h with h | h
  · rw [(measureReal_eq_zero_iff).1 h, zero_mul]
  · rw [(measureReal_eq_zero_iff).1 h, mul_zero]

lemma rvsIntA_null {β : Type*} [MeasurableSpace β] {ν : Measure β} {A : Set β}
    (hA : MeasurableSet A) (h : ν A = 0) (F : β → ℝ) :
    ∫ q, A.indicator F q ∂ν = 0 := by
  rw [integral_indicator hA]
  exact setIntegral_measure_zero _ h

/-- Real-variable form of the cell Cauchy–Schwarz step. -/
lemma rvsCellIneq (I J p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r) (hJ : 0 ≤ J)
    (hCS : I ^ 2 ≤ p * r * J) : (I * (p⁻¹ * r⁻¹)) ^ 2 * (p * r) ≤ J := by
  rcases eq_or_lt_of_le hp with hp0 | hp0
  · rw [← hp0]; simp [hJ]
  rcases eq_or_lt_of_le hr with hr0 | hr0
  · rw [← hr0]; simp [hJ]
  have e : (I * (p⁻¹ * r⁻¹)) ^ 2 * (p * r) = I ^ 2 / (p * r) := by
    field_simp
  rw [e, div_le_iff₀ (mul_pos hp0 hr0)]
  linarith

/-- The cell coefficient `M x y` is `I / (√p √r)`-type: `rvsK = I (p⁻¹ r⁻¹)`. -/
lemma rvsK_eq_I (μ : Measure Ω) (c : Ω → X) (F : Ω × Ω → ℝ) (x y : X) :
    rvsK μ c F x y = (∫ q, (rvsA c x y).indicator F q ∂(μ.prod μ)) *
      ((μ.real (c ⁻¹' {x}))⁻¹ * (μ.real (c ⁻¹' {y}))⁻¹) := by
  unfold rvsK rvsFinM
  have h1 := rvsSq_sq μ c x
  have h2 := rvsSq_sq μ c y
  calc (rvsSq μ c x)⁻¹ * (rvsSq μ c y)⁻¹ *
        ((∫ q, (rvsA c x y).indicator F q ∂(μ.prod μ)) * ((rvsSq μ c x)⁻¹ * (rvsSq μ c y)⁻¹))
      = (∫ q, (rvsA c x y).indicator F q ∂(μ.prod μ)) *
          ((rvsSq μ c x)⁻¹ ^ 2 * (rvsSq μ c y)⁻¹ ^ 2) := by ring
    _ = _ := by rw [h1, h2]

/-- `(√μ(x))⁻¹ · M(x,y)` times `√μ(y)` returns the integral (the centring identity). -/
lemma rvsM_mul_sq (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → X)
    (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) (F : Ω × Ω → ℝ) (x y : X) :
    rvsFinM μ c F x y * rvsSq μ c y =
      (rvsSq μ c x)⁻¹ * ∫ q, (rvsA c x y).indicator F q ∂(μ.prod μ) := by
  by_cases hy : μ.real (c ⁻¹' {y}) = 0
  · have hI : ∫ q, (rvsA c x y).indicator F q ∂(μ.prod μ) = 0 :=
      rvsIntA_null (rvsA_meas c hc x y) (rvsA_zero c x y (Or.inr hy)) F
    have hs : rvsSq μ c y = 0 := by
      unfold rvsSq; rw [hy, Real.sqrt_zero]
    rw [hs, hI]; simp
  · have hsy : (rvsSq μ c y)⁻¹ * rvsSq μ c y = 1 := by
      rw [rvsSq_mul_inv, if_neg hy]
    unfold rvsFinM
    calc (∫ q, (rvsA c x y).indicator F q ∂(μ.prod μ)) * ((rvsSq μ c x)⁻¹ * (rvsSq μ c y)⁻¹) *
          rvsSq μ c y
        = (rvsSq μ c x)⁻¹ * (∫ q, (rvsA c x y).indicator F q ∂(μ.prod μ)) *
          ((rvsSq μ c y)⁻¹ * rvsSq μ c y) := by ring
      _ = _ := by rw [hsy, mul_one]

/-- Centring: `Σ_y M(x,y) √μ(y) = 0` for every `x` when the kernel is centred in the
second variable. -/
lemma rvsM_centre (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → X)
    (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) {F : Ω × Ω → ℝ} (hF : Integrable F (μ.prod μ))
    (hcent : ∀ z, ∫ w, F (z, w) ∂μ = 0) (x : X) :
    ∑ y, rvsFinM μ c F x y * rvsSq μ c y = 0 := by
  rw [Finset.sum_congr rfl (fun y _ => rvsM_mul_sq μ c hc F x y)]
  rw [← Finset.mul_sum, rvsSum_y c hc hF x, rvsIntB_eq F hF x (hc x)]
  simp [hcent]

/-- Symmetry of the cell coefficients for a symmetric kernel. -/
lemma rvsM_symm (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → X)
    (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) {F : Ω × Ω → ℝ}
    (hsym : ∀ p : Ω × Ω, F p.swap = F p) (x y : X) :
    rvsFinM μ c F x y = rvsFinM μ c F y x := by
  unfold rvsFinM
  have key : ∫ q, (rvsA c x y).indicator F q ∂(μ.prod μ) =
      ∫ q, (rvsA c y x).indicator F q ∂(μ.prod μ) := by
    have h := integral_prod_swap ((rvsA c x y).indicator F) (μ := μ) (ν := μ)
    rw [← h]
    congr 1
    funext q
    by_cases hq : q ∈ rvsA c y x
    · have hq' : q.swap ∈ rvsA c x y := ⟨hq.2, hq.1⟩
      simp only [Set.indicator_of_mem hq, Set.indicator_of_mem hq', hsym]
    · have hq' : q.swap ∉ rvsA c x y := fun h => hq ⟨h.2, h.1⟩
      simp only [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq']
  rw [key]; ring

/-- Linearity of the cell coefficients in the kernel. -/
lemma rvsM_add (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → X)
    (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) {F G : Ω × Ω → ℝ}
    (hF : Integrable F (μ.prod μ)) (hG : Integrable G (μ.prod μ)) (x y : X) :
    rvsFinM μ c (fun p => F p + G p) x y = rvsFinM μ c F x y + rvsFinM μ c G x y := by
  unfold rvsFinM
  have hA := rvsA_meas c hc x y
  have hfun : (rvsA c x y).indicator (fun p => F p + G p) =
      fun p => (rvsA c x y).indicator F p + (rvsA c x y).indicator G p := by
    funext p
    by_cases hp : p ∈ rvsA c x y
    · simp only [Set.indicator_of_mem hp]
    · simp only [Set.indicator_of_notMem hp, add_zero]
  rw [hfun, integral_add (hF.indicator hA) (hG.indicator hA)]
  ring

lemma rvsM_smul (μ : Measure Ω) (c : Ω → X) (a : ℝ) (F : Ω × Ω → ℝ) (x y : X) :
    rvsFinM μ c (fun p => a * F p) x y = a * rvsFinM μ c F x y := by
  unfold rvsFinM
  have hfun : (rvsA c x y).indicator (fun p => a * F p) =
      fun p => a * (rvsA c x y).indicator F p := by
    funext p
    by_cases hp : p ∈ rvsA c x y
    · simp only [Set.indicator_of_mem hp]
    · simp only [Set.indicator_of_notMem hp, mul_zero]
  rw [hfun, integral_const_mul]
  ring

lemma rvsPr_add (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → X)
    (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) {F G : Ω × Ω → ℝ}
    (hF : Integrable F (μ.prod μ)) (hG : Integrable G (μ.prod μ)) (z w : Ω) :
    rvsPr μ c (fun p => F p + G p) z w = rvsPr μ c F z w + rvsPr μ c G z w := by
  unfold rvsPr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [rvsM_add μ c hc hF hG]
  ring

lemma rvsPr_sub_fun_eq (μ : Measure Ω) (c : Ω → X) (H Φ : Ω × Ω → ℝ) :
    rvsPr μ c H = rvsPr μ c (fun p => (H p - Φ p) + Φ p) := by
  congr 1
  funext p
  ring

end RieszChaos.ProofsB
