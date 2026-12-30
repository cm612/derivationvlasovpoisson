module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # A finite-grid bound for the exceptional affinity event -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

theorem varSup_bad_grid {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (g : Finset ℝ)
    (A : ℝ → Ω → ℝ) (u b : ℝ) (hb : 0 ≤ b)
    (h : ∀ t ∈ g, (∫⁻ ω, ENNReal.ofReal (A t ω) ∂μ) ≤ ENNReal.ofReal b ∧ Measurable (A t)) :
    μ {ω | ∃ t ∈ g, Real.exp (-3*u) < A t ω} ≤
      ENNReal.ofReal ((g.card : ℝ)*Real.exp (3*u)*b) := by
  classical
  let r := Real.exp (-3*u)
  have hr : 0 < r := Real.exp_pos _
  let E (t : ℝ) : Set Ω := {ω | r < A t ω}
  have hE (t) (ht : t ∈ g) : μ (E t) ≤ ENNReal.ofReal (Real.exp (3*u)*b) := by
    obtain ⟨hmean, hm⟩ := h t ht
    have hsub : E t ⊆ {ω | ENNReal.ofReal r ≤ ENNReal.ofReal (A t ω)} :=
      fun _ hω => ENNReal.ofReal_le_ofReal (show r < A t _ from hω).le
    refine (measure_mono hsub).trans
      ((meas_ge_le_lintegral_div hm.ennreal_ofReal.aemeasurable
        (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top).trans ?_)
    calc
      _ ≤ ENNReal.ofReal b / ENNReal.ofReal r := by
        simp only [div_eq_mul_inv]
        exact mul_le_mul_left hmean _
      _ = ENNReal.ofReal (Real.exp (3*u)*b) := by
        rw [← ENNReal.ofReal_div_of_pos hr, div_eq_mul_inv]
        congr 1
        unfold r
        rw [show -3*u = -(3*u) by ring, Real.exp_neg, inv_inv, mul_comm]
  have hset : {ω | ∃ t ∈ g, Real.exp (-3*u) < A t ω} = ⋃ t ∈ g, E t := by
    ext ω
    simp [E, r]
  rw [hset]
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hE).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]

end RieszChaos.ProofsB
