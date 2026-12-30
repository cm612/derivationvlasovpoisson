module

public import RieszChaos.ProofsB.SoftReverse.RvsFinF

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

lemma rvsRowIneq (I J p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r) (hJ : 0 ≤ J)
    (hCS : I ^ 2 ≤ p * r * J) : I ^ 2 * (p⁻¹) ^ 2 * r⁻¹ ≤ p⁻¹ * J := by
  rcases eq_or_lt_of_le hp with hp0 | hp0
  · rw [← hp0]; simp [hJ]
  rcases eq_or_lt_of_le hr with hr0 | hr0
  · rw [← hr0]; simp [hJ, mul_nonneg (inv_nonneg.2 hp) hJ]
  have e : I ^ 2 * (p⁻¹) ^ 2 * r⁻¹ ≤ (p * r * J) * (p⁻¹) ^ 2 * r⁻¹ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCS (by positivity))
      (inv_nonneg.2 hr)
  have e2 : (p * r * J) * (p⁻¹) ^ 2 * r⁻¹ = p⁻¹ * J := by
    field_simp
  linarith

/-- Term bound for the row sums. -/
lemma rvsRow_term (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → X)
    (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) {F : Ω × Ω → ℝ}
    (hF : Integrable F (μ.prod μ)) (hF2 : Integrable (fun q => F q ^ 2) (μ.prod μ))
    (x0 y : X) :
    ((rvsSq μ c x0)⁻¹ * rvsFinM μ c F x0 y) ^ 2 ≤
      (μ.real (c ⁻¹' {x0}))⁻¹ * ∫ q, (rvsA c x0 y).indicator (fun q => F q ^ 2) q ∂(μ.prod μ) := by
  have hCS := rvsCS_ind (ν := μ.prod μ) (rvsA_meas c hc x0 y) hF hF2
  rw [rvsA_real c] at hCS
  have hJ : 0 ≤ ∫ q, (rvsA c x0 y).indicator (fun q => F q ^ 2) q ∂(μ.prod μ) :=
    integral_nonneg fun q => Set.indicator_nonneg (fun q _ => sq_nonneg _) q
  have e : ((rvsSq μ c x0)⁻¹ * rvsFinM μ c F x0 y) ^ 2 =
      (∫ q, (rvsA c x0 y).indicator F q ∂(μ.prod μ)) ^ 2 *
        ((μ.real (c ⁻¹' {x0}))⁻¹) ^ 2 * (μ.real (c ⁻¹' {y}))⁻¹ := by
    unfold rvsFinM
    calc ((rvsSq μ c x0)⁻¹ * ((∫ q, (rvsA c x0 y).indicator F q ∂(μ.prod μ)) *
            ((rvsSq μ c x0)⁻¹ * (rvsSq μ c y)⁻¹))) ^ 2
        = (∫ q, (rvsA c x0 y).indicator F q ∂(μ.prod μ)) ^ 2 *
            ((rvsSq μ c x0)⁻¹ ^ 2) ^ 2 * (rvsSq μ c y)⁻¹ ^ 2 := by ring
      _ = _ := by rw [rvsSq_sq, rvsSq_sq]
  rw [e]
  exact rvsRowIneq _ _ _ _ measureReal_nonneg (measureReal_nonneg) hJ hCS

/-- **Row bound**: `Σ_y (Σ_x cv_x(z) M(x,y))² ≤ R²` for every `z`. -/
lemma rvsRow_le (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → X)
    (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) {F : Ω × Ω → ℝ}
    (hF : Integrable F (μ.prod μ)) (hF2 : Integrable (fun q => F q ^ 2) (μ.prod μ))
    {R : ℝ} (hR : ∀ z, ∫ w, F (z, w) ^ 2 ∂μ ≤ R ^ 2) (z : Ω) :
    ∑ y, (∑ x, rvsCv μ c x z * rvsFinM μ c F x y) ^ 2 ≤ R ^ 2 := by
  have hcol : ∀ y, ∑ x, rvsCv μ c x z * rvsFinM μ c F x y =
      (rvsSq μ c (c z))⁻¹ * rvsFinM μ c F (c z) y := by
    intro y
    rw [Finset.sum_eq_single (c z)]
    · simp [rvsCv]
    · intro x _ hx
      simp [rvsCv, Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [hcol]
  set p := μ.real (c ⁻¹' {c z}) with hp_def
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hint : ∫ q, ((c ⁻¹' {c z}) ×ˢ (univ : Set Ω)).indicator (fun q => F q ^ 2) q ∂(μ.prod μ)
      ≤ R ^ 2 * p := by
    rw [rvsIntB_eq (fun q => F q ^ 2) hF2 (c z) (hc _)]
    have hg : Integrable (fun a => ∫ b, F (a, b) ^ 2 ∂μ) μ := hF2.integral_prod_left
    have hpt : ∀ a, (c ⁻¹' {c z}).indicator (fun a => ∫ b, F (a, b) ^ 2 ∂μ) a ≤
        (c ⁻¹' {c z}).indicator (fun _ => R ^ 2) a := by
      intro a
      by_cases ha : a ∈ c ⁻¹' {c z}
      · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha]
        exact hR a
      · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha]
    have hconst : ∫ a, (c ⁻¹' {c z}).indicator (fun _ => R ^ 2) a ∂μ = R ^ 2 * p := by
      rw [integral_indicator_const _ (hc _), smul_eq_mul, mul_comm]
    rw [← hconst]
    exact integral_mono (hg.indicator (hc _)) ((integrable_const _).indicator (hc _)) hpt
  calc ∑ y, ((rvsSq μ c (c z))⁻¹ * rvsFinM μ c F (c z) y) ^ 2
      ≤ ∑ y, (μ.real (c ⁻¹' {c z}))⁻¹ *
          ∫ q, (rvsA c (c z) y).indicator (fun q => F q ^ 2) q ∂(μ.prod μ) :=
        Finset.sum_le_sum fun y _ => rvsRow_term μ c hc hF hF2 (c z) y
    _ = (μ.real (c ⁻¹' {c z}))⁻¹ *
          ∫ q, ((c ⁻¹' {c z}) ×ˢ (univ : Set Ω)).indicator (fun q => F q ^ 2) q ∂(μ.prod μ) := by
        rw [← Finset.mul_sum, rvsSum_y c hc hF2 (c z)]
    _ ≤ R ^ 2 := by
        calc (μ.real (c ⁻¹' {c z}))⁻¹ *
              ∫ q, ((c ⁻¹' {c z}) ×ˢ (univ : Set Ω)).indicator (fun q => F q ^ 2) q ∂(μ.prod μ)
            ≤ (μ.real (c ⁻¹' {c z}))⁻¹ * (R ^ 2 * p) :=
              mul_le_mul_of_nonneg_left hint (inv_nonneg.2 hp0)
          _ ≤ R ^ 2 := by
              rcases eq_or_lt_of_le hp0 with h0 | h0
              · rw [← h0]; simp [sq_nonneg R]
              · have : (μ.real (c ⁻¹' {c z}))⁻¹ * (R ^ 2 * p) = R ^ 2 := by
                  rw [← hp_def]; field_simp
                rw [this]

/-- Cell function as a function on `Ω × Ω`. -/
def rvsCellFn (c : Ω → X) (G : X → X → ℝ) (q : Ω × Ω) : ℝ := G (c q.1) (c q.2)

lemma rvsInt_of_bdd {μ : Measure Ω} [IsProbabilityMeasure μ] {G : Ω × Ω → ℝ}
    (hG : Measurable G) {B : ℝ} (hB : ∀ q, |G q| ≤ B) : Integrable G (μ.prod μ) :=
  Integrable.of_bound hG.aestronglyMeasurable B (ae_of_all _ fun q => by
    rw [Real.norm_eq_abs]; exact hB q)

lemma rvsInt_sq_of_bdd {μ : Measure Ω} [IsProbabilityMeasure μ] {G : Ω × Ω → ℝ}
    (hG : Measurable G) {B : ℝ} (hB : ∀ q, |G q| ≤ B) :
    Integrable (fun q => G q ^ 2) (μ.prod μ) :=
  Integrable.of_bound (C := B ^ 2) (hG.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun q => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h := hB q
      have h2 := sq_abs (G q)
      nlinarith [abs_nonneg (G q)])

/-- Contraction: the averaged kernel is an `L²`-contraction. -/
lemma rvsPr_sq_le (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → X)
    (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) {F : Ω × Ω → ℝ}
    (hF : Integrable F (μ.prod μ)) (hF2 : Integrable (fun q => F q ^ 2) (μ.prod μ))
    {B : ℝ} (hB0 : 0 ≤ B) (hFB : ∀ q, |F q| ≤ B) :
    ∫ q : Ω × Ω, (rvsPr μ c F q.1 q.2) ^ 2 ∂(μ.prod μ) ≤ ∫ q : Ω × Ω, F q ^ 2 ∂(μ.prod μ) := by
  have hPrB : ∀ q : Ω × Ω, |rvsPr μ c F q.1 q.2| ≤ B := fun q => by
    rw [rvsPr_eq]; exact rvsK_bound c hc hB0 hFB _ _
  have hPrI : Integrable (fun q => rvsPr μ c F q.1 q.2 ^ 2) (μ.prod μ) :=
    rvsInt_sq_of_bdd (rvsPr_meas μ c hc F) hPrB
  rw [rvsIntegral_prod_cells μ c hc _ hPrI, rvsIntegral_prod_cells μ c hc _ hF2]
  apply Finset.sum_le_sum; intro x _; apply Finset.sum_le_sum; intro y _
  have hconst : (rvsA c x y).indicator (fun q => rvsPr μ c F q.1 q.2 ^ 2) =
      (rvsA c x y).indicator (fun _ => rvsK μ c F x y ^ 2) := by
    funext q
    by_cases hq : q ∈ rvsA c x y
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, rvsPr_on_cell μ c F hq]
    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]
  rw [hconst, integral_indicator_const _ (rvsA_meas c hc x y), smul_eq_mul, rvsA_real c,
    rvsK_eq_I μ c F x y]
  have hCS := rvsCS_ind (ν := μ.prod μ) (rvsA_meas c hc x y) hF hF2
  rw [rvsA_real c] at hCS
  have hJ : 0 ≤ ∫ q, (rvsA c x y).indicator (fun q => F q ^ 2) q ∂(μ.prod μ) :=
    integral_nonneg fun q => Set.indicator_nonneg (fun q _ => sq_nonneg _) q
  exact (mul_comm _ _).trans_le (rvsCellIneq _ _ _ _ measureReal_nonneg measureReal_nonneg hJ hCS)

/-- The cell-function approximant is a fixed point of the averaging, up to a null set. -/
lemma rvsPr_fix_int (μ : Measure Ω) [IsProbabilityMeasure μ] (c : Ω → X)
    (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) (G : X → X → ℝ) :
    ∫ q : Ω × Ω, (rvsCellFn c G q - rvsPr μ c (rvsCellFn c G) q.1 q.2) ^ 2 ∂(μ.prod μ) = 0 := by
  obtain ⟨B₁, hB₁⟩ := rvsCell_bdd c G
  have hΦB : ∀ q, |rvsCellFn c G q| ≤ |B₁| := fun q => (hB₁ q).trans (le_abs_self _)
  have hPrB : ∀ q : Ω × Ω, |rvsPr μ c (rvsCellFn c G) q.1 q.2| ≤ |B₁| := fun q => by
    rw [rvsPr_eq]; exact rvsK_bound c hc (abs_nonneg _) hΦB _ _
  have hint : Integrable (fun q => (rvsCellFn c G q - rvsPr μ c (rvsCellFn c G) q.1 q.2) ^ 2)
      (μ.prod μ) := by
    refine rvsInt_sq_of_bdd ((rvsCell_fn_meas hc G).sub (rvsPr_meas μ c hc _)) (B := 2 * |B₁|)
      fun q => ?_
    have h1 := hΦB q
    have h2 := hPrB q
    exact (abs_sub _ _).trans (by linarith)
  rw [rvsIntegral_prod_cells μ c hc _ hint]
  apply Finset.sum_eq_zero; intro x _; apply Finset.sum_eq_zero; intro y _
  by_cases hz : μ.real (c ⁻¹' {x}) = 0 ∨ μ.real (c ⁻¹' {y}) = 0
  · exact rvsIntA_null (rvsA_meas c hc x y) (rvsA_zero c x y hz) _
  · push_neg at hz
    have hcell : ∀ q ∈ rvsA c x y, rvsCellFn c G q = G x y := by
      intro q hq
      have h1 : c q.1 = x := hq.1
      have h2 : c q.2 = y := hq.2
      show G (c q.1) (c q.2) = G x y
      rw [h1, h2]
    have hK : rvsK μ c (rvsCellFn c G) x y = G x y := by
      rw [rvsK_eq_I μ c _ x y]
      have hI : ∫ q, (rvsA c x y).indicator (rvsCellFn c G) q ∂(μ.prod μ) =
          (μ.real (c ⁻¹' {x}) * μ.real (c ⁻¹' {y})) * G x y := by
        have hfun : (rvsA c x y).indicator (rvsCellFn c G) =
            (rvsA c x y).indicator (fun _ => G x y) := by
          funext q
          by_cases hq : q ∈ rvsA c x y
          · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, hcell q hq]
          · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]
        rw [hfun, integral_indicator_const _ (rvsA_meas c hc x y), smul_eq_mul, rvsA_real c]
      rw [hI]
      field_simp [hz.1, hz.2]
    have hzero : (rvsA c x y).indicator
        (fun q => (rvsCellFn c G q - rvsPr μ c (rvsCellFn c G) q.1 q.2) ^ 2) = fun _ => 0 := by
      funext q
      by_cases hq : q ∈ rvsA c x y
      · rw [Set.indicator_of_mem hq, rvsPr_on_cell μ c _ hq, hK, hcell q hq]
        simp
      · rw [Set.indicator_of_notMem hq]
    rw [hzero]
    simp

end RieszChaos.ProofsB
