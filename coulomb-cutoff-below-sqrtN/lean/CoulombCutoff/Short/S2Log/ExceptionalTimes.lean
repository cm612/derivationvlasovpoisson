module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Exceptional times (Theorem 1, step 3)

Realises step 3 of the proof of rev4 Theorem 1 (node A.S2.10): "by Fubini and Markov's
inequality the exceptional times have total length at most `e^{-Bp/2}` except with probability
`O_T(e^{-Bp/2})`".

Lean form: an abstract lemma.  If for each `t ∈ [a, b]` the slice `E_t ⊂ X` of a jointly
measurable `E ⊂ ℝ × X` has `μ`-measure `≤ q²` then `μ {x | vol(E^x ∩ [a,b]) > q} ≤ (b - a) q`.
Applied with `q = e^{-Bp/2}` and `E` the failure event of `Stopping.lean` (its joint
measurability in `(t, Z₀)` is checked at the application, A.S2.13).  Probabilities are
`initialLaw` measures of subsets of the initial variable.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- rev4 Theorem 1, step 3 (A.S2.10): Fubini and Markov for the set of exceptional times. -/
theorem exceptional_times_small {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {E : Set (ℝ × X)} (hE : MeasurableSet E) {a b q : ℝ} (hab : a ≤ b)
    (hq : 0 < q) (hslice : ∀ t ∈ Set.Icc a b, μ {x | (t, x) ∈ E} ≤ ENNReal.ofReal (q ^ 2)) :
    μ {x | ENNReal.ofReal q < volume {t | t ∈ Set.Icc a b ∧ (t, x) ∈ E}} ≤
      ENNReal.ofReal ((b - a) * q) := by
  set S : Set (ℝ × X) := (Set.Icc a b ×ˢ Set.univ) ∩ E with hS
  have hSm : MeasurableSet S := (measurableSet_Icc.prod MeasurableSet.univ).inter hE
  have h1 : ∀ x, volume {t | t ∈ Set.Icc a b ∧ (t, x) ∈ E} =
      volume ((fun t => (t, x)) ⁻¹' S) := by
    intro x; congr 1; ext t; simp [hS]
  have h2 : (volume.prod μ) S = ∫⁻ x, volume ((fun t => (t, x)) ⁻¹' S) ∂μ :=
    Measure.prod_apply_symm hSm
  have h3 : (volume.prod μ) S = ∫⁻ t, μ (Prod.mk t ⁻¹' S) :=
    Measure.prod_apply hSm
  have h4 : (volume.prod μ) S ≤ ENNReal.ofReal (b - a) * ENNReal.ofReal (q ^ 2) := by
    rw [h3]
    calc ∫⁻ t, μ (Prod.mk t ⁻¹' S)
        = ∫⁻ t in Set.Icc a b, μ (Prod.mk t ⁻¹' S) := by
          rw [← lintegral_indicator measurableSet_Icc]
          refine lintegral_congr fun t => ?_
          by_cases ht : t ∈ Set.Icc a b
          · simp [ht]
          · simp [hS, Set.preimage, Set.mem_prod, ht]
      _ ≤ ∫⁻ t in Set.Icc a b, ENNReal.ofReal (q ^ 2) := by
          refine setLIntegral_mono measurable_const fun t ht => ?_
          refine le_trans (measure_mono ?_) (hslice t ht)
          intro x hx; exact hx.2
      _ = ENNReal.ofReal (b - a) * ENNReal.ofReal (q ^ 2) := by
          rw [setLIntegral_const, Real.volume_Icc]; simp [mul_comm]
  have hmeas : AEMeasurable (fun x => volume ((fun t => (t, x)) ⁻¹' S)) μ :=
    (measurable_measure_prodMk_right hSm).aemeasurable
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ) hmeas (ENNReal.ofReal q)
  rw [← h2] at hmarkov
  have hq' : ENNReal.ofReal q ≠ 0 := by simpa using hq
  have hT' : ENNReal.ofReal ((b - a) * q) =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (q ^ 2) / ENNReal.ofReal q := by
    rw [ENNReal.ofReal_mul (sub_nonneg.2 hab)]
    rw [mul_div_assoc]
    congr 1
    rw [ENNReal.eq_div_iff hq' ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hq.le]
    congr 1; ring
  rw [hT', ENNReal.le_div_iff_mul_le (Or.inl hq') (Or.inl ENNReal.ofReal_ne_top)]
  calc _ ≤ ENNReal.ofReal q * μ {x | ENNReal.ofReal q ≤ volume ((fun t => (t, x)) ⁻¹' S)} := by
        rw [mul_comm]; simp_rw [h1]
        exact mul_le_mul' le_rfl (measure_mono (Set.ofPred_subset_ofPred.2 fun x hx => hx.le))
    _ ≤ _ := hmarkov.trans h4

end CoulombCutoff
