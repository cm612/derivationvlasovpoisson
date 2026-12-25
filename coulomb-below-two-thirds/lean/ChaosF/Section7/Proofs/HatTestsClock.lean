module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # A suffix clock with a right-endpoint atom -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open scoped ENNReal

/-- Use the physical suffix for time integration, with a single atom
for a hit less than one dwell time from its right endpoint. This works
also when the suffix has zero length and never evaluates a predictor
beyond its physical window. -/
theorem hat_tests_atomic_dwell {E : Type*} [NormedAddCommGroup E]
    (Y : ℝ → E) (a b δ U R : ℝ) (_hδ : 0 ≤ δ) (hU : 0 ≤ U)
    (hR : U * δ ≤ R)
    (hY : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖Y t - Y s‖ ≤ U * (t - s))
    (hM : MeasurableSet {t | ‖Y t‖ ≤ 2 * R})
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hhit : ‖Y t₀‖ ≤ R) :
    ENNReal.ofReal δ ≤
      (volume.restrict (Icc a b) + ENNReal.ofReal δ • Measure.dirac b)
        {t | ‖Y t‖ ≤ 2 * R} := by
  let A := {t | ‖Y t‖ ≤ 2 * R}
  have hclose (t : ℝ) (ht : t ∈ Icc a b) (ht₁ : t₀ ≤ t) (ht₂ : t - t₀ ≤ δ) :
      t ∈ A := by
    have he := (hY t₀ ht₀ t ht ht₁).trans
      ((mul_le_mul_of_nonneg_left ht₂ hU).trans hR)
    have htri := norm_add_le (Y t - Y t₀) (Y t₀)
    rw [sub_add_cancel] at htri
    change ‖Y t‖ ≤ 2 * R
    linarith
  rw [add_apply]
  by_cases h : t₀ + δ ≤ b
  · refine le_trans ?_ le_self_add
    rw [Measure.restrict_apply hM]
    have hs : Icc t₀ (t₀ + δ) ⊆ A ∩ Icc a b := by
      intro t ht
      have ht' : t ∈ Icc a b := ⟨ht₀.1.trans ht.1, ht.2.trans h⟩
      exact ⟨hclose t ht' ht.1 (by linarith [ht.2]), ht'⟩
    calc
      _ = volume (Icc t₀ (t₀ + δ)) := by rw [Real.volume_Icc]; congr 1; ring
      _ ≤ _ := measure_mono hs
  · refine le_trans ?_ le_add_self
    have hb : b ∈ A := hclose b ⟨ht₀.1.trans ht₀.2, le_rfl⟩ ht₀.2
      (by linarith [lt_of_not_ge h])
    rw [smul_apply, Measure.dirac_apply' _ hM, Set.indicator_of_mem hb]
    simp

/-- Adding the atom costs at most its single dwell time. In particular
a coarse support bound of order `R/u` remains of that order. -/
theorem hat_tests_atomic_clock_le (a b δ : ℝ) (J : Set ℝ) (hJ : MeasurableSet J) :
    (volume.restrict (Icc a b) + ENNReal.ofReal δ • Measure.dirac b) J ≤
      volume J + ENNReal.ofReal δ := by
  rw [add_apply, smul_apply, Measure.dirac_apply' _ hJ]
  apply add_le_add (Measure.restrict_le_self _)
  by_cases hb : b ∈ J
  · simp [hb]
  · simp [hb]

end ChaosF.Proofs
