module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Generic measure bounds for the stopped rev3 short-average estimate. -/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set
open scoped ENNReal

/-- Restrict a property holding a.e. on the open time interval to any
closed stopped interval. The initial and terminal singleton are null. -/
theorem shortAvg_ae_on_closed_stop {T ts : ℝ} (hts : ts ≤ T) {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), P t) :
    ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) ts)), P t := by
  rw [ae_restrict_iff' measurableSet_Ioo] at hP
  have h0 : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ ({0} : Set ℝ) :=
    (Set.countable_singleton 0).ae_notMem volume
  have hT : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ ({T} : Set ℝ) :=
    (Set.countable_singleton T).ae_notMem volume
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hP, h0, hT] with t hp hz he ht
  have hz' : t ≠ 0 := by simpa using hz
  have he' : t ≠ T := by simpa using he
  exact hp ⟨lt_of_le_of_ne ht.1 hz'.symm, lt_of_le_of_ne (ht.2.trans hts) he'⟩

/-- Integrate the envelope on each side of the time split using a.e.
bounds, without assuming measurability of the totalized remainder. -/
theorem shortAvg_lintegral_split_good_bad_ae {μ : Measure ℝ} {S E : Set ℝ}
    (_hS : MeasurableSet S) (hE : MeasurableSet E)
    {A B : ℝ≥0∞} (cost tail : ℝ → ℝ≥0∞)
    (hgood : ∀ᵐ t ∂μ.restrict S, t ∉ E → cost t ≤ A + tail t)
    (hbad : ∀ᵐ t ∂μ.restrict S, t ∈ E → cost t ≤ B) :
    (∫⁻ t in S, cost t ∂μ) ≤ A*μ S + B*μ E + (∫⁻ t in S, tail t ∂μ) := by
  let U := E.indicator (fun _ : ℝ => B)
  have hU : Measurable U := measurable_const.indicator hE
  have hm : ∀ᵐ t ∂μ.restrict S, cost t ≤ A + U t + tail t := by
    filter_upwards [hgood, hbad] with t hg hb
    by_cases ht : t ∈ E
    · have h₁ : B ≤ A + B := le_add_of_nonneg_left bot_le
      have h₂ : A + B ≤ A + B + tail t := le_add_of_nonneg_right bot_le
      simpa [U, Set.indicator_of_mem ht] using (hb ht).trans (h₁.trans h₂)
    · simpa [U, Set.indicator_of_notMem ht] using hg ht
  refine (lintegral_mono_ae hm).trans ?_
  have hAU : Measurable (fun t => A+U t) := measurable_const.add hU
  rw [lintegral_add_left hAU tail, lintegral_add_left measurable_const U, setLIntegral_const]
  dsimp only [U]
  rw [setLIntegral_indicator hE, setLIntegral_const]
  exact add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl (measure_mono inter_subset_left))) le_rfl

/-- The polynomial term in the stopped-time split uses the size of the
exceptional set, not the length of the whole stopped interval. -/
theorem shortAvg_stopped_lintegral {T ts M : ℝ} (hts : ts ≤ T)
    {E : Set ℝ} (hE : MeasurableSet E) {A δ : ℝ≥0∞} (cost : ℝ → ℝ)
    (tail : ℝ → ℝ≥0∞)
    (hgood : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) ts),
      t ∉ E → ENNReal.ofReal (cost t) ≤ A + tail t)
    (hpoly : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), cost t ≤ M)
    (hrare : volume E ≤ δ) :
    (∫⁻ t in Icc (0 : ℝ) ts, ENNReal.ofReal (cost t)) ≤
      A * ENNReal.ofReal T + ENNReal.ofReal M * δ + (∫⁻ t in Icc (0 : ℝ) ts, tail t) := by
  have hb : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) ts),
      t ∈ E → ENNReal.ofReal (cost t) ≤ ENNReal.ofReal M := by
    filter_upwards [shortAvg_ae_on_closed_stop hts hpoly] with t ht _
    exact ENNReal.ofReal_le_ofReal ht
  refine (shortAvg_lintegral_split_good_bad_ae measurableSet_Icc hE _ tail hgood hb).trans ?_
  refine add_le_add (add_le_add ?_ (mul_le_mul' le_rfl hrare)) le_rfl
  rw [Real.volume_Icc, sub_zero]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hts)


/-- Paying an additional logarithm in a common tail parameter suffices for
all shells. No independence between shell tests is needed. -/
theorem shortAvg_shell_exception_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K : ℕ} (E : ℕ → Set Ω) {a α : ℝ} (hK : (K : ℝ) ≤ Real.exp α)
    (hE : ∀ k ∈ Finset.range K, μ (E k) ≤ ENNReal.ofReal (Real.exp (-(a+α)))) :
    μ (⋃ k ∈ Finset.range K, E k) ≤ ENNReal.ofReal (Real.exp (-a)) := by
  calc
    _ ≤ ∑ k ∈ Finset.range K, μ (E k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.range K, ENNReal.ofReal (Real.exp (-(a+α))) := Finset.sum_le_sum hE
    _ = ENNReal.ofReal ((K : ℝ)*Real.exp (-(a+α))) := by
      rw [Finset.sum_const, Finset.card_range, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-a)) := by
      apply ENNReal.ofReal_le_ofReal
      calc _ ≤ Real.exp α * Real.exp (-(a+α)) :=
              mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring


end CoulombCutoff
