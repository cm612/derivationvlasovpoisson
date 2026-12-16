module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Pinsker's inequality

Realises Pinsker's inequality used to pass from relative entropy to total variation (rev4 §2,
deduction of `eq:tv` from the entropy bound; R4.2.x, E9; node A.I6.8).
Normalisation: Mathlib's `tvDist μ ν = |μ - ν|(univ)` is the `L¹` distance (twice the paper's
`sup_A |μ(A) - ν(A)|`), for which Pinsker reads `tvDist ≤ √(2 KL)`; this is the constant stated
(PLAN S8, D2: the factor `2` relative to the paper is absorbed in `C`).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory InformationTheory Real

/-- Binary Pinsker, case `a ≤ b`: calculus argument (monotonicity in `b`). -/
lemma binary_pinsker_of_le {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b < 1) :
    2 * (a - b) ^ 2 ≤ a * log (a / b) + (1 - a) * log ((1 - a) / (1 - b)) := by
  set φ : ℝ → ℝ := fun t => a * log a - a * log t + (1 - a) * log (1 - a)
    - (1 - a) * log (1 - t) - 2 * (a - t) ^ 2 with hφ
  have hb0 : 0 ≤ b := ha0.trans hab
  have hd : ∀ t, 0 < t → t < 1 →
      HasDerivAt φ (-(a / t) + (1 - a) / (1 - t) + 4 * (a - t)) t := by
    intro t ht0 ht1
    have h1 := ((hasDerivAt_log ht0.ne').const_mul a)
    have h2 := (((hasDerivAt_id t).const_sub 1).log (by simp; linarith)).const_mul (1 - a)
    have h3 := (((hasDerivAt_id t).const_sub a).pow 2).const_mul 2
    have := (((hasDerivAt_const t (a * log a - 0)).add (h1.neg)).add
      (hasDerivAt_const t ((1 - a) * log (1 - a))) |>.sub h2 |>.sub h3)
    convert this using 1
    · ext s; simp [hφ]; ring
    · simp; field_simp; ring
  have hmono : MonotoneOn φ (Set.Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · have h1 : ContinuousOn (fun t : ℝ => a * log t) (Set.Icc a b) := by
        rcases eq_or_lt_of_le ha0 with h | h
        · simp [← h]; exact continuousOn_const
        · exact continuousOn_const.mul (Real.continuousOn_log.mono (fun t ht => by
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; exact (h.trans_le ht.1).ne'))
      have h2 : ContinuousOn (fun t : ℝ => (1 - a) * log (1 - t)) (Set.Icc a b) :=
        continuousOn_const.mul (Real.continuousOn_log.comp (by fun_prop) (fun t ht => by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.2]))
      simp only [hφ]
      fun_prop
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd t (ha0.trans_lt ht.1) (ht.2.trans hb1)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := ha0.trans_lt ht.1
      have ht1 : t < 1 := ht.2.trans hb1
      rw [(hd t ht0 ht1).deriv]
      have e : -(a / t) + (1 - a) / (1 - t) + 4 * (a - t)
          = (t - a) * (1 - 4 * t * (1 - t)) / (t * (1 - t)) := by
        field_simp; ring
      rw [e]
      have : 0 ≤ 1 - 4 * t * (1 - t) := by nlinarith [sq_nonneg (2 * t - 1)]
      have : 0 < 1 - t := by linarith
      have : 0 ≤ t - a := by linarith [ht.1]
      positivity
  have h0 : φ a = 0 := by simp [hφ]
  have h1 := hmono (Set.left_mem_Icc.2 hab) (Set.right_mem_Icc.2 hab) hab
  rw [h0] at h1
  simp only [hφ] at h1
  rcases eq_or_lt_of_le ha0 with h | h
  · subst h; simp at h1 ⊢; linarith
  · rcases eq_or_lt_of_le hab with h' | h'
    · subst h'; simp
    · rw [log_div h.ne' (by linarith), log_div (by linarith) (by linarith)]
      nlinarith

/-- Binary Pinsker for `0 < b < 1`, `0 ≤ a ≤ 1`. -/
lemma binary_pinsker {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b < 1) :
    2 * (a - b) ^ 2 ≤ a * log (a / b) + (1 - a) * log ((1 - a) / (1 - b)) := by
  rcases le_total a b with h | h
  · exact binary_pinsker_of_le ha0 h hb1
  · have := binary_pinsker_of_le (a := 1 - a) (b := 1 - b) (by linarith) (by linarith) (by linarith)
    have e : 1 - (1 - b) = b := by ring
    have e' : 1 - (1 - a) = a := by ring
    rw [e, e'] at this
    nlinarith [this]

/-- Jensen on a measurable set `A`: `ν(A) klFun (μ(A)/ν(A)) ≤ ∫_A klFun (dμ/dν) dν`. -/
lemma set_klFun_le {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (hint : Integrable (fun x => klFun (μ.rnDeriv ν x).toReal) ν) {A : Set α}
    (hA : MeasurableSet A) :
    ν.real A * klFun (μ.real A / ν.real A) ≤ ∫ x in A, klFun (μ.rnDeriv ν x).toReal ∂ν := by
  have hac : μ.restrict A ≪ ν.restrict A := hμν.restrict A
  have hrn : (μ.restrict A).rnDeriv (ν.restrict A) =ᵐ[ν.restrict A] μ.rnDeriv ν := by
    have h1 : μ.restrict A = (ν.restrict A).withDensity (μ.rnDeriv ν) := by
      rw [← restrict_withDensity hA, Measure.withDensity_rnDeriv_eq _ _ hμν]
    conv_lhs => rw [h1]
    exact Measure.rnDeriv_withDensity _ (Measure.measurable_rnDeriv _ _)
  have hint' : Integrable (fun x => klFun ((μ.restrict A).rnDeriv (ν.restrict A) x).toReal)
      (ν.restrict A) := by
    refine (hint.restrict (s := A)).congr ?_
    filter_upwards [hrn] with x hx using by rw [hx]
  have := mul_le_integral_rnDeriv_of_ac (μ := μ.restrict A) (ν := ν.restrict A)
    convexOn_klFun continuous_klFun.continuousWithinAt hint' hac
  simp only [Measure.real, Measure.restrict_apply_univ] at this
  refine this.trans (le_of_eq (integral_congr_ae ?_))
  filter_upwards [hrn] with x hx using by rw [hx]

/-- Pinsker (A.I6.8), for Mathlib's `tvDist` (`L¹` normalisation) and finite `klDiv`:
`tvDist μ ν ≤ √(2 · KL(μ ‖ ν))` for probability measures. -/
theorem tvDist_le_sqrt_klDiv {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : klDiv μ ν ≠ ⊤) :
    tvDist μ ν ≤ Real.sqrt (2 * (klDiv μ ν).toReal) := by
  obtain ⟨hμν, hint⟩ := klDiv_ne_top_iff.1 h
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have hsm := hs.measurableSet
  have hcm := hsm.compl
  have htv := hs.tvDist_eq
  have hint' : Integrable (fun x => klFun (μ.rnDeriv ν x).toReal) ν :=
    (integrable_klFun_rnDeriv_iff hμν).2 hint
  have hKL := toReal_klDiv_eq_integral_klFun hμν
  have hsplit : ∫ x, klFun (μ.rnDeriv ν x).toReal ∂ν =
      ∫ x in s, klFun (μ.rnDeriv ν x).toReal ∂ν
        + ∫ x in sᶜ, klFun (μ.rnDeriv ν x).toReal ∂ν :=
    (integral_add_compl₀ hsm.nullMeasurableSet hint').symm
  have h1 := set_klFun_le hμν hint' hcm
  have h2 := set_klFun_le hμν hint' hsm
  have ea : μ.real s = 1 - μ.real sᶜ := by rw [probReal_compl_eq_one_sub hsm]; ring
  have eb : ν.real s = 1 - ν.real sᶜ := by rw [probReal_compl_eq_one_sub hsm]; ring
  set a := μ.real sᶜ with ha
  set b := ν.real sᶜ with hb
  have htv' : tvDist μ ν = 2 * (a - b) := by rw [htv, ea, eb]; ring
  have hK : 0 ≤ (klDiv μ ν).toReal := ENNReal.toReal_nonneg
  by_cases hab : a = b
  · rw [htv', hab]; simp only [sub_self, mul_zero]; exact Real.sqrt_nonneg _
  have hb0 : 0 < b := by
    rcases (measureReal_nonneg (μ := ν) (s := sᶜ)).eq_or_lt with h0 | h0
    · exfalso; apply hab
      have h1 : ν sᶜ = 0 := by
        have := (measureReal_eq_zero_iff (μ := ν) (s := sᶜ)).1 h0.symm
        exact this
      have h2 : μ sᶜ = 0 := hμν h1
      have h3 : μ.real sᶜ = 0 := by simp [Measure.real, h2]
      rw [ha, h3, hb]; exact h0
    · exact h0
  have hb1 : b < 1 := by
    have hle : b ≤ 1 := by rw [hb]; exact measureReal_le_one
    rcases hle.lt_or_eq with h0 | h0
    · exact h0
    · exfalso; apply hab
      have h1 : ν s = 0 := by
        have : ν.real s = 0 := by rw [eb, h0]; ring
        exact (measureReal_eq_zero_iff).1 this
      have h2 : μ s = 0 := hμν h1
      have : μ.real s = 0 := by simp [Measure.real, h2]
      rw [ea] at this
      rw [h0]; linarith
  have ha0 : 0 ≤ a := measureReal_nonneg
  have ha1 : a ≤ 1 := measureReal_le_one
  have hbin := binary_pinsker ha0 ha1 hb0 hb1
  have hb' : 1 - b ≠ 0 := by linarith
  have e1 : ν.real sᶜ * klFun (μ.real sᶜ / ν.real sᶜ) = a * log (a / b) + b - a := by
    rw [← ha, ← hb, klFun_apply]; field_simp
  have e2 : ν.real s * klFun (μ.real s / ν.real s)
      = (1 - a) * log ((1 - a) / (1 - b)) + (1 - b) - (1 - a) := by
    rw [ea, eb, klFun_apply]; field_simp
  have hKge : a * log (a / b) + (1 - a) * log ((1 - a) / (1 - b)) ≤ (klDiv μ ν).toReal := by
    rw [hKL, hsplit]; linarith
  have hsq : tvDist μ ν ^ 2 ≤ 2 * (klDiv μ ν).toReal := by
    rw [htv']; nlinarith
  exact Real.le_sqrt_of_sq_le hsq

end CoulombCutoff
