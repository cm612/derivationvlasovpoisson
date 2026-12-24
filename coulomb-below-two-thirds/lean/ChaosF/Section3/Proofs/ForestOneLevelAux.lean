module

public import ChaosF.Section3.Proofs.ForestOneMean
public import ChaosF.Section3.Proofs.ForestOneTail
public import ChaosF.Section3.Proofs.ForestOneCount

/-! # Helper estimates for the forest level bound -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal
open ChaosF S3 VisitTest

namespace ChaosF.Proofs

/-- Polylogarithms are dominated by powers. -/
lemma fl_polylog (m₁ : ℕ) (D : ℝ) (hD : 0 ≤ D) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 2 ≤ N → D * logScale N ^ m₁ ≤ (N : ℝ) ^ δ := by
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = δ / 2 := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hs_def]; linarith
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = s / ((m₁ : ℝ) + 1) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hη_def]; positivity
  have hηm : η * (m₁ : ℝ) ≤ s := by
    rw [hη_def, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨N₁, hN₁⟩ := fo_rpow_ge (D * (2 : ℝ) ^ s / η ^ m₁) s hs
  refine ⟨N₁, fun N hN hN2 => ?_⟩
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < N := by linarith
  rw [fo_logScale]
  obtain ⟨x, hx_def⟩ : ∃ x : ℝ, x = 2 * (N : ℝ) := ⟨_, rfl⟩
  rw [← hx_def]
  have hx1 : 1 ≤ x := by rw [hx_def]; linarith
  have hx0 : 0 ≤ x := by linarith
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hLe : Real.log x ≤ x ^ η / η := Real.log_le_rpow_div hx0 hη
  have hLm : Real.log x ^ m₁ ≤ (x ^ η / η) ^ m₁ := pow_le_pow_left₀ hL0 hLe m₁
  have hpow : (x ^ η) ^ m₁ = x ^ (η * (m₁ : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
  have hxs : x ^ (η * (m₁ : ℝ)) ≤ x ^ s := Real.rpow_le_rpow_of_exponent_le hx1 hηm
  have hxsplit : x ^ s = (2 : ℝ) ^ s * (N : ℝ) ^ s := by
    rw [hx_def, Real.mul_rpow (by norm_num) hN0.le]
  have hLm2 : Real.log x ^ m₁ ≤ (2 : ℝ) ^ s * (N : ℝ) ^ s / η ^ m₁ := by
    calc Real.log x ^ m₁ ≤ (x ^ η / η) ^ m₁ := hLm
      _ = (x ^ η) ^ m₁ / η ^ m₁ := div_pow _ _ _
      _ = x ^ (η * (m₁ : ℝ)) / η ^ m₁ := by rw [hpow]
      _ ≤ x ^ s / η ^ m₁ := div_le_div_of_nonneg_right hxs (by positivity)
      _ = (2 : ℝ) ^ s * (N : ℝ) ^ s / η ^ m₁ := by rw [hxsplit]
  have hNs : D * (2 : ℝ) ^ s / η ^ m₁ ≤ (N : ℝ) ^ s := hN₁ N hN
  have hNs0 : 0 ≤ (N : ℝ) ^ s := Real.rpow_nonneg hN0.le _
  calc D * Real.log x ^ m₁ ≤ D * ((2 : ℝ) ^ s * (N : ℝ) ^ s / η ^ m₁) :=
        mul_le_mul_of_nonneg_left hLm2 hD
    _ = (D * (2 : ℝ) ^ s / η ^ m₁) * (N : ℝ) ^ s := by ring
    _ ≤ (N : ℝ) ^ s * (N : ℝ) ^ s := mul_le_mul_of_nonneg_right hNs hNs0
    _ = (N : ℝ) ^ δ := by
        rw [← Real.rpow_add hN0]; congr 1; rw [hs_def]; ring

/-- The exponent comparison behind the level bound. -/
lemma fl_ratio (N : ℕ) (hN : 1 ≤ N) (A κ e : ℝ) (he : 0 ≤ e) :
    sc ((A - κ) * e) N ≤ sc (-κ * e) N * sc (max A 0 * e) N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold sc
  rw [← Real.rpow_add hN0]
  apply Real.rpow_le_rpow_of_exponent_le hN1
  have := mul_le_mul_of_nonneg_right (le_max_left A 0) he
  nlinarith

lemma fl_sc_mul (N : ℕ) (hN : 0 < N) (x y : ℝ) : sc x N * sc y N = sc (x + y) N := by
  unfold sc
  rw [Real.rpow_add (by exact_mod_cast hN)]

lemma fl_real_bound {α : Type*} [MeasurableSpace α] (μ : Measure α) (N n : ℕ)
    (E : Set (Fin (n + 1) → α)) (X : ℝ) (hX : 0 ≤ X)
    (h : (N : ENNReal) ^ (n + 1) * Measure.pi (fun _ : Fin (n + 1) => μ) E ≤ ENNReal.ofReal X) :
    (N : ℝ) ^ (n + 1) * (Measure.pi (fun _ : Fin (n + 1) => μ) E).toReal ≤ X := by
  have h2 := ENNReal.toReal_le_of_le_ofReal hX h
  rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast] at h2

end ChaosF.Proofs
