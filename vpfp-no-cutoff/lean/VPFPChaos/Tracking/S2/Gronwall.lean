module

public import VPFPChaos.Tracking.S2.LocalFlow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Integral Grönwall inequality for S2

An elementary weighted-supremum proof of the integral Grönwall inequality for continuous
functions on an interval, avoiding differentiability of the unknown function.  This is used for
uniqueness and continuous dependence of the Carathéodory flow.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S2

open CoulombCutoff MeasureTheory Set Metric Filter Topology
open scoped NNReal ENNReal

/-- Integral of an exponential affine function (positive slope). -/
lemma trkS2_integral_exp_mul_sub {L a t : ℝ} (hL : 0 < L) (hat : a ≤ t) :
    ∫ r in a..t, Real.exp (L * (r - a)) = (Real.exp (L * (t - a)) - 1) / L := by
  have hderiv : ∀ x ∈ uIcc a t,
      HasDerivAt (fun x : ℝ => Real.exp (L * (x - a)) / L)
        (Real.exp (L * (x - a))) x := by
    intro x _
    have hlin : HasDerivAt (fun x : ℝ => L * (x - a)) L x := by
      have h := ((hasDerivAt_id x).sub_const a).const_mul L
      simpa using h
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (L * (x - a)))
        (Real.exp (L * (x - a)) * L) x := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_exp (L * (x - a))).comp x hlin
    have hdiv := hexp.div_const L
    convert hdiv using 1
    field_simp [hL.ne']
  have hint : IntervalIntegrable (fun r : ℝ => Real.exp (L * (r - a))) volume a t := by
    refine trkS2_intervalIntegrable_of_bound (a := a) (b := t) (C := Real.exp (L * (t - a)))
      hat (by fun_prop) ?_
    intro r hr
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    nlinarith [hr.1, hr.2, hL]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [sub_self, mul_zero, Real.exp_zero]
  ring

/-- Integral Grönwall inequality: if `u ≥ 0` is continuous on `[a,b]` and
`u t ≤ c + L ∫_a^t u`, then `u t ≤ c exp (L (t-a))`. -/
lemma trkS2_gronwall_integral {u : ℝ → ℝ} {a b c L : ℝ} (hab : a ≤ b)
    (hu_cont : ContinuousOn u (Icc a b)) (hu_nn : ∀ t ∈ Icc a b, 0 ≤ u t)
    (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hu : ∀ t ∈ Icc a b, u t ≤ c + L * ∫ r in a..t, u r) :
    ∀ t ∈ Icc a b, u t ≤ c * Real.exp (L * (t - a)) := by
  rcases eq_or_lt_of_le hL with rfl | hLpos
  · intro t ht
    simpa using (hu t ht).trans_eq (by simp)
  · set v : ℝ → ℝ := fun t => u t / Real.exp (L * (t - a)) with hv
    have hden : ContinuousOn (fun t : ℝ => Real.exp (L * (t - a))) (Icc a b) := by
      fun_prop
    have hv_cont : ContinuousOn v (Icc a b) :=
      hu_cont.div hden (fun t _ => (Real.exp_pos _).ne')
    obtain ⟨t₀, ht₀, hmax⟩ :=
      (isCompact_Icc).exists_isMaxOn (nonempty_Icc.2 hab) hv_cont
    have hvt0_nn : 0 ≤ v t₀ := by
      rw [hv]
      exact div_nonneg (hu_nn t₀ ht₀) (Real.exp_pos _).le
    have hExpI : IntervalIntegrable (fun r : ℝ => Real.exp (L * (r - a)))
        volume a t₀ := by
      refine trkS2_intervalIntegrable_of_bound (a := a) (b := t₀)
        (C := Real.exp (L * (t₀ - a))) ht₀.1 (by fun_prop) ?_
      intro r hr
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      nlinarith [hr.1, hr.2, hLpos]
    have hsub0 : uIcc a t₀ ⊆ Icc a b := by
      rw [uIcc_of_le ht₀.1]
      exact Icc_subset_Icc le_rfl ht₀.2
    have huI : IntervalIntegrable u volume a t₀ :=
      (hu_cont.mono hsub0).intervalIntegrable
    have hgI : IntervalIntegrable (fun r : ℝ => v t₀ * Real.exp (L * (r - a)))
        volume a t₀ := by simpa [mul_comm] using hExpI.mul_const (v t₀)
    have hmono : ∫ r in a..t₀, u r ≤
        ∫ r in a..t₀, v t₀ * Real.exp (L * (r - a)) := by
      refine intervalIntegral.integral_mono_on ht₀.1 huI hgI ?_
      intro r hr
      have hr' : r ∈ uIcc a t₀ := by simpa [uIcc_of_le ht₀.1] using hr
      have hvr : v r ≤ v t₀ := hmax (hsub0 hr')
      rw [hv] at hvr
      have hEpos : 0 < Real.exp (L * (r - a)) := Real.exp_pos _
      calc u r = (u r / Real.exp (L * (r - a))) * Real.exp (L * (r - a)) := by
            field_simp [hEpos.ne']
        _ ≤ v t₀ * Real.exp (L * (r - a)) :=
            mul_le_mul_of_nonneg_right hvr hEpos.le
    have hIntVal : ∫ r in a..t₀, v t₀ * Real.exp (L * (r - a)) =
        v t₀ * (Real.exp (L * (t₀ - a)) - 1) / L := by
      rw [intervalIntegral.integral_const_mul,
        trkS2_integral_exp_mul_sub hLpos ht₀.1]
      ring
    have hu_eq : u t₀ = v t₀ * Real.exp (L * (t₀ - a)) := by
      rw [hv]
      field_simp [(Real.exp_pos _).ne']
    have hkey : v t₀ * Real.exp (L * (t₀ - a)) ≤
        c + v t₀ * (Real.exp (L * (t₀ - a)) - 1) := by
      calc v t₀ * Real.exp (L * (t₀ - a)) = u t₀ := hu_eq.symm
        _ ≤ c + L * ∫ r in a..t₀, u r := hu t₀ ht₀
        _ ≤ c + L * (v t₀ * (Real.exp (L * (t₀ - a)) - 1) / L) := by
            simpa [add_comm] using add_le_add_left
              (mul_le_mul_of_nonneg_left (hmono.trans_eq hIntVal) hL) c
        _ = c + v t₀ * (Real.exp (L * (t₀ - a)) - 1) := by
            field_simp [hLpos.ne']
    have hv_le : v t₀ ≤ c := by
      linarith
    intro t ht
    have hvt : v t ≤ v t₀ := hmax ht
    calc u t = v t * Real.exp (L * (t - a)) := by
          rw [hv]
          field_simp [(Real.exp_pos _).ne']
      _ ≤ v t₀ * Real.exp (L * (t - a)) :=
          mul_le_mul_of_nonneg_right hvt (Real.exp_pos _).le
      _ ≤ c * Real.exp (L * (t - a)) :=
          mul_le_mul_of_nonneg_right hv_le (Real.exp_pos _).le

/-- Uniqueness/zero Grönwall consequence. -/
lemma trkS2_gronwall_zero {u : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b)
    (hu_cont : ContinuousOn u (Icc a b)) (hu_nn : ∀ t ∈ Icc a b, 0 ≤ u t)
    (hL : 0 ≤ L) (hu : ∀ t ∈ Icc a b, u t ≤ L * ∫ r in a..t, u r) :
    ∀ t ∈ Icc a b, u t = 0 := by
  have h := trkS2_gronwall_integral (u := u) (c := 0) hab hu_cont hu_nn le_rfl hL
    (fun t ht => by simpa using hu t ht)
  intro t ht
  have h0 := h t ht
  have hle : u t ≤ 0 := by simpa using h0
  exact le_antisymm hle (hu_nn t ht)

end VPFPChaos.Tracking.S2
