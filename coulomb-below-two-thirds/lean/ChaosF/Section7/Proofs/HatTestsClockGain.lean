module

public import ChaosF.Section7.Proofs.HatTestsClockProduct
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # From the fixed-time cube factor to the translated hit factor -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open scoped ENNReal

/-- Two powers of the fine-to-coarse radius survive after normalizing
the product of the dwell times. The fixed-time bound may already
include the finite charge for splitting the multiplier gate. -/
theorem hat_tests_clock_gain {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (ν : ι → Measure ℝ) [∀ i, IsFiniteMeasure (ν i)]
    (V : ι → Ω → Set ℝ) (hV : ∀ i, MeasurableSet {a : Ω × ℝ | a.2 ∈ V i a.1})
    (J : ι → Set ℝ) (hJ : ∀ i, MeasurableSet (J i))
    (hsub : ∀ i a, V i a ⊆ J i) (B : Set Ω) (z u : ι → ℝ) (R C D : ℝ)
    (hR : 0 < R) (hC : 0 ≤ C) (hD : 0 ≤ D) (hz : ∀ i, 0 < z i) (hu : ∀ i, 0 < u i)
    (hd : ∀ a ∈ B, ∀ i, ENNReal.ofReal (z i / u i) ≤ ν i (V i a))
    (hJvol : ∀ i, ν i (J i) ≤ ENNReal.ofReal (D * R / u i))
    (hK : ∀ t : ι → ℝ, (∀ i, t i ∈ J i) →
      μ {a | ∀ i, t i ∈ V i a} ≤ ∏ i, ENNReal.ofReal (C * (z i / R)^3)) :
    μ B ≤ ∏ i, ENNReal.ofReal ((C * D) * (z i / R)^2) := by
  let d := fun i => ENNReal.ofReal (z i / u i)
  let a := fun i => ENNReal.ofReal (u i / z i)
  let k := fun i => ENNReal.ofReal (C * (z i / R)^3)
  have hmass := hat_tests_clock_product μ ν V hV J hJ hsub B d hd (∏ i, k i) hK
  have hinv : (∏ i, a i) * (∏ i, d i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    dsimp [a, d]
    rw [← ENNReal.ofReal_mul (div_nonneg (hu i).le (hz i).le)]
    have he : (u i / z i) * (z i / u i) = 1 := by
      field_simp [ne_of_gt (hz i), ne_of_gt (hu i)]
    rw [he, ENNReal.ofReal_one]
  calc
    μ B = (∏ i, a i) * ((∏ i, d i) * μ B) := by rw [← mul_assoc, hinv, one_mul]
    _ ≤ (∏ i, a i) * ((∏ i, k i) * ∏ i, ν i (J i)) := mul_le_mul' le_rfl hmass
    _ = ∏ i, a i * (k i * ν i (J i)) := by simp only [Finset.prod_mul_distrib]
    _ ≤ _ := by
      apply Finset.prod_le_prod'
      intro i _
      refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hJvol i))).trans_eq ?_
      have hz' := hz i
      have hu' := hu i
      dsimp [a, k]
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ C * (z i / R)^3),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ u i / z i)]
      congr 1
      field_simp [ne_of_gt hR, ne_of_gt hz', ne_of_gt hu'] <;> ring

end ChaosF.Proofs
