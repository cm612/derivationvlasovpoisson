module

public import RieszChaos.ProofsB.SoftReverse.RvsFinD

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

/-! ### Generic integral estimates -/

section Generic

variable {β : Type*} [MeasurableSpace β] {ν : Measure β}

/-- `|∫_A g| ≤ B ν(A)` when `|g| ≤ B`. -/
lemma rvsIntA_abs_le [IsFiniteMeasure ν] {A : Set β} {g : β → ℝ} {B : ℝ}
    (hA : MeasurableSet A) (hgB : ∀ q, |g q| ≤ B) :
    |∫ q, A.indicator g q ∂ν| ≤ B * ν.real A := by
  have hint : Integrable (A.indicator (fun _ => B)) ν := (integrable_const B).indicator hA
  have h1 : ‖∫ q, A.indicator g q ∂ν‖ ≤ ∫ q, A.indicator (fun _ => B) q ∂ν := by
    refine norm_integral_le_of_norm_le hint (ae_of_all _ fun q => ?_)
    by_cases hq : q ∈ A
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, Real.norm_eq_abs]
      exact hgB q
    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]
      simp
  rw [integral_indicator_const B hA, smul_eq_mul, Real.norm_eq_abs] at h1
  linarith [h1, mul_comm B (ν.real A)]

/-- Cauchy–Schwarz on a measurable set: `(∫_A g)² ≤ ν(A) ∫_A g²`. -/
lemma rvsCS_ind [IsFiniteMeasure ν] {A : Set β} (hA : MeasurableSet A) {g : β → ℝ}
    (hg : Integrable g ν) (hg2 : Integrable (fun q => g q ^ 2) ν) :
    (∫ q, A.indicator g q ∂ν) ^ 2 ≤ ν.real A * ∫ q, A.indicator (fun q => g q ^ 2) q ∂ν := by
  have hi1 : Integrable (A.indicator g) ν := hg.indicator hA
  have hi2 : Integrable (A.indicator (fun q => g q ^ 2)) ν := hg2.indicator hA
  have hi0 : Integrable (A.indicator (fun _ => (1 : ℝ))) ν := (integrable_const 1).indicator hA
  set a := ν.real A with ha_def
  set I1 := ∫ q, A.indicator g q ∂ν with hI1_def
  set I2 := ∫ q, A.indicator (fun q => g q ^ 2) q ∂ν with hI2_def
  have hexp : ∀ t : ℝ, ∫ q, A.indicator (fun q => (g q - t) ^ 2) q ∂ν =
      I2 - 2 * t * I1 + t ^ 2 * a := by
    intro t
    have hpt : (fun q => A.indicator (fun q => (g q - t) ^ 2) q) =
        fun q => (A.indicator (fun q => g q ^ 2) q - (2 * t) * A.indicator g q) +
          t ^ 2 * A.indicator (fun _ => (1 : ℝ)) q := by
      funext q
      by_cases hq : q ∈ A
      · simp only [Set.indicator_of_mem hq]; ring
      · simp only [Set.indicator_of_notMem hq]; ring
    have hX : Integrable (fun q => A.indicator (fun q => g q ^ 2) q - (2 * t) * A.indicator g q) ν :=
      hi2.sub (hi1.const_mul _)
    have hY : Integrable (fun q => t ^ 2 * A.indicator (fun _ => (1 : ℝ)) q) ν :=
      hi0.const_mul _
    rw [hpt, integral_add hX hY, integral_sub hi2 (hi1.const_mul _), integral_const_mul,
      integral_const_mul, integral_indicator_const (1 : ℝ) hA]
    simp only [smul_eq_mul, mul_one]
    ring
  have hnn : ∀ t : ℝ, 0 ≤ I2 - 2 * t * I1 + t ^ 2 * a := fun t => by
    rw [← hexp t]
    exact integral_nonneg fun q => Set.indicator_nonneg (fun q _ => sq_nonneg _) q
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := ν) (s := A)) with ha0 | ha
  · have hν : ν A = 0 := (measureReal_eq_zero_iff).1 ha0.symm
    have hI1z : I1 = 0 := by
      rw [hI1_def, integral_indicator hA]
      exact setIntegral_measure_zero _ hν
    rw [hI1z, show a = 0 from ha0.symm]
    simp
  · have ht := hnn (I1 / a)
    have hd : a * (I1 / a) = I1 := mul_div_cancel₀ I1 ha.ne'
    have key : a * (I2 - 2 * (I1 / a) * I1 + (I1 / a) ^ 2 * a) = a * I2 - I1 ^ 2 := by
      linear_combination (a * (I1 / a) - I1) * hd
    have hfin : 0 ≤ a * I2 - I1 ^ 2 := by
      rw [← key]; exact mul_nonneg ha.le ht
    linarith

/-- Indicator of the second-coordinate-free cell `B = cell × univ`: Fubini. -/
lemma rvsIntB_eq [IsProbabilityMeasure ν] {Y : Type} [Finite Y] {g : β → Y}
    (G : β × β → ℝ) (hG : Integrable G (ν.prod ν)) (x : Y) (hx : MeasurableSet (g ⁻¹' {x})) :
    ∫ q, ((g ⁻¹' {x}) ×ˢ (univ : Set β)).indicator G q ∂(ν.prod ν) =
      ∫ a, (g ⁻¹' {x}).indicator (fun a => ∫ b, G (a, b) ∂ν) a ∂ν := by
  have hB : MeasurableSet ((g ⁻¹' {x}) ×ˢ (univ : Set β)) := hx.prod MeasurableSet.univ
  rw [integral_prod _ (hG.indicator hB)]
  congr 1
  funext a
  by_cases ha : a ∈ g ⁻¹' {x}
  · rw [Set.indicator_of_mem ha]
    congr 1
    funext b
    have hb : (a, b) ∈ (g ⁻¹' {x}) ×ˢ (univ : Set β) := ⟨ha, trivial⟩
    rw [Set.indicator_of_mem hb]
  · rw [Set.indicator_of_notMem ha]
    have : ∀ b, ((g ⁻¹' {x}) ×ˢ (univ : Set β)).indicator G (a, b) = 0 := fun b => by
      have hb : (a, b) ∉ (g ⁻¹' {x}) ×ˢ (univ : Set β) := fun h => ha h.1
      exact Set.indicator_of_notMem hb _
    simp [this]

end Generic

/-! ### Cell structure on `Ω × Ω` -/

section Cells

variable {Ω : Type*} [MeasurableSpace Ω] {X : Type} [Fintype X]

/-- Sum over the second cell index of the product-cell integrals. -/
lemma rvsSum_y {μ : Measure Ω} [IsProbabilityMeasure μ] (c : Ω → X)
    (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) {G : Ω × Ω → ℝ} (hG : Integrable G (μ.prod μ))
    (x : X) :
    ∑ y, ∫ q, (rvsA c x y).indicator G q ∂(μ.prod μ) =
      ∫ q, ((c ⁻¹' {x}) ×ˢ (univ : Set Ω)).indicator G q ∂(μ.prod μ) := by
  rw [← integral_finsetSum _ (fun y _ => hG.indicator (rvsA_meas c hc x y))]
  congr 1
  funext q
  have hB : ∀ y, (rvsA c x y).indicator G q =
      (if c q.2 = y then ((c ⁻¹' {x}) ×ˢ (univ : Set Ω)).indicator G q else 0) := by
    intro y
    by_cases h1 : c q.1 = x <;> by_cases h2 : c q.2 = y <;>
      simp [rvsA, Set.indicator, h1, h2]
  simp only [hB]
  simp [Finset.sum_ite_eq]

end Cells

end RieszChaos.ProofsB
