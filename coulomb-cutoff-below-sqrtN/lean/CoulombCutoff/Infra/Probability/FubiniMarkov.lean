module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Fubini--Markov for exceptional times

Realises R4.4.17c / E8 (node A.I6.12): if for every `t ∈ [0,T]` the bad event `B_t ⊆ Ω` has
probability `≤ δ`, then the event that the Lebesgue measure of the exceptional times in `[0,T]`
is at least `η` has probability at most `T δ / η`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Fubini + Markov (A.I6.12, R4.4.17c): `P{ω | |{t ∈ [0,T] | (t,ω) ∈ B}| ≥ η} ≤ T δ / η`. -/
theorem measure_exceptional_times_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : Set (ℝ × Ω)) (hB : MeasurableSet B) (T δ η : ℝ) (hT : 0 ≤ T)
    (hη : 0 < η) (h : ∀ t ∈ Set.Icc (0 : ℝ) T, P (Prod.mk t ⁻¹' B) ≤ ENNReal.ofReal δ) :
    P {ω | ENNReal.ofReal η ≤ volume {t | t ∈ Set.Icc (0 : ℝ) T ∧ (t, ω) ∈ B}} ≤
      ENNReal.ofReal (T * δ / η) := by
  set S : Set (ℝ × Ω) := (Set.Icc (0 : ℝ) T ×ˢ Set.univ) ∩ B with hS
  have hSm : MeasurableSet S := (measurableSet_Icc.prod MeasurableSet.univ).inter hB
  have h1 : ∀ ω, volume {t | t ∈ Set.Icc (0 : ℝ) T ∧ (t, ω) ∈ B} =
      volume ((fun t => (t, ω)) ⁻¹' S) := by
    intro ω; congr 1; ext t; simp [hS]
  have h2 : (volume.prod P) S = ∫⁻ ω, volume ((fun t => (t, ω)) ⁻¹' S) ∂P :=
    Measure.prod_apply_symm hSm
  have h3 : (volume.prod P) S = ∫⁻ t, P (Prod.mk t ⁻¹' S) :=
    Measure.prod_apply hSm
  have h4 : (volume.prod P) S ≤ ENNReal.ofReal T * ENNReal.ofReal δ := by
    rw [h3]
    calc ∫⁻ t, P (Prod.mk t ⁻¹' S)
        = ∫⁻ t in Set.Icc (0 : ℝ) T, P (Prod.mk t ⁻¹' S) := by
          rw [← lintegral_indicator measurableSet_Icc]
          refine lintegral_congr fun t => ?_
          by_cases ht : t ∈ Set.Icc (0 : ℝ) T
          · simp [ht]
          · simp [hS, Set.preimage, Set.mem_prod, ht]
      _ ≤ ∫⁻ t in Set.Icc (0 : ℝ) T, ENNReal.ofReal δ := by
          refine setLIntegral_mono measurable_const fun t ht => ?_
          refine le_trans (measure_mono ?_) (h t ht)
          intro x hx; exact hx.2
      _ = ENNReal.ofReal T * ENNReal.ofReal δ := by
          rw [setLIntegral_const, Real.volume_Icc]; simp [mul_comm]
  have hmeas : AEMeasurable (fun ω => volume ((fun t => (t, ω)) ⁻¹' S)) P :=
    (measurable_measure_prodMk_right hSm).aemeasurable
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := P) hmeas (ENNReal.ofReal η)
  simp_rw [h1]
  rw [← h2] at hmarkov
  have hη' : ENNReal.ofReal η ≠ 0 := by simpa using hη
  have hT' : ENNReal.ofReal (T * δ / η) = ENNReal.ofReal T * ENNReal.ofReal δ / ENNReal.ofReal η := by
    rw [ENNReal.ofReal_div_of_pos hη, ENNReal.ofReal_mul hT]
  rw [hT', ENNReal.le_div_iff_mul_le (Or.inl hη') (Or.inl ENNReal.ofReal_ne_top)]
  calc _ = ENNReal.ofReal η * P {ω | ENNReal.ofReal η ≤ volume ((fun t => (t, ω)) ⁻¹' S)} := by
        rw [mul_comm]
    _ ≤ _ := hmarkov.trans h4

end CoulombCutoff
