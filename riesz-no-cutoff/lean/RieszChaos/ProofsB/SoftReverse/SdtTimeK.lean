module

public import RieszChaos.ProofsB.SoftReverse.SdtRowA
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # One-dimensional kernel integrals `∫ (d+|u-v|)^{-α}` (prefix `sdt_`) -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
open RieszChaos

namespace RieszChaos.ProofsB

/-- Folding a kernel on `[0,1]` around a point `u ∈ [0,1]`: two half-integrals. -/
lemma sdt_kl_split (g : ℝ → ℝ) (hgc : ContinuousOn g (Set.Ici 0))
    (hg0 : ∀ w, 0 ≤ w → 0 ≤ g w) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∫ v in (0:ℝ)..1, g |u - v| ≤ 2 * ∫ w in (0:ℝ)..1, g w := by
  have hc : Continuous (fun v : ℝ => |u - v|) := by fun_prop
  have hcont : ∀ a b : ℝ, IntervalIntegrable (fun v => g |u - v|) volume a b := by
    intro a b
    apply ContinuousOn.intervalIntegrable
    exact ContinuousOn.comp hgc hc.continuousOn (fun v _ => abs_nonneg _)
  have hgI : IntervalIntegrable g volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    exact hgc.mono (by
      intro w hw
      rw [Set.uIcc_of_le zero_le_one] at hw
      exact hw.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont 0 u) (hcont u 1)]
  have h1 : ∫ v in (0:ℝ)..u, g |u - v| = ∫ w in (0:ℝ)..u, g w := by
    have e : ∫ v in (0:ℝ)..u, g |u - v| = ∫ v in (0:ℝ)..u, g (u - v) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le hu0] at hv
      simp only
      rw [abs_of_nonneg (by linarith [hv.2])]
    rw [e, intervalIntegral.integral_comp_sub_left (fun w => g w) u]
    simp
  have h2 : ∫ v in u..1, g |u - v| = ∫ w in (0:ℝ)..(1 - u), g w := by
    have e : ∫ v in u..1, g |u - v| = ∫ v in u..1, g (v - u) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le hu1] at hv
      simp only
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hv.1])]
    rw [e, intervalIntegral.integral_comp_sub_right (fun w => g w) u]
    simp
  rw [h1, h2]
  have hA : ∫ w in (0:ℝ)..u, g w ≤ ∫ w in (0:ℝ)..1, g w :=
    intervalIntegral.integral_mono_interval le_rfl hu0 hu1
      ((ae_restrict_mem measurableSet_Ioc).mono (fun w hw => hg0 w hw.1.le)) hgI
  have hB : ∫ w in (0:ℝ)..(1 - u), g w ≤ ∫ w in (0:ℝ)..1, g w :=
    intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      ((ae_restrict_mem measurableSet_Ioc).mono (fun w hw => hg0 w hw.1.le)) hgI
  linarith

/-- Continuity of `w ↦ (d+w)^{-α}` on `[0,∞)` for `d > 0`. -/
lemma sdt_cont_pow (d α : ℝ) (hd : 0 < d) :
    ContinuousOn (fun w : ℝ => (d + w) ^ (-α)) (Set.Ici 0) := by
  apply ContinuousOn.rpow_const (by fun_prop)
  intro x hx
  left
  have : (0:ℝ) ≤ x := hx
  exact (by linarith : (0:ℝ) < d + x).ne'

/-- The kernel `(d+|u-v|)^{-α}` integrated over `v ∈ [0,1]` for `u ∈ [0,1]`. -/
lemma sdt_kin (d α : ℝ) (hd : 0 < d) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∫ v in (0:ℝ)..1, (d + |u - v|) ^ (-α) ≤ 2 * ∫ w in (0:ℝ)..1, (d + w) ^ (-α) :=
  sdt_kl_split (fun w => (d + w) ^ (-α)) (sdt_cont_pow d α hd)
    (fun w hw => Real.rpow_nonneg (by linarith) _) hu0 hu1

/-- `∫_0^1 (d+w)^{-1} dw ≤ log 2 - log d`. -/
lemma sdt_kint_one {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    ∫ w in (0:ℝ)..1, (d + w) ^ (-(1:ℝ)) ≤ Real.log 2 - Real.log d := by
  have h : ∫ w in (0:ℝ)..1, (d + w) ^ (-(1:ℝ)) = Real.log (d + 1) - Real.log d := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun w => Real.log (d + w))]
    · simp
    · intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      have hpos : 0 < d + x := by linarith [hx.1]
      have h1 : HasDerivAt (fun w => d + w) 1 x := by
        simpa using (hasDerivAt_id x).const_add d
      have h2 := h1.log hpos.ne'
      convert h2 using 1
      simp [Real.rpow_neg_one, one_div]
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.rpow_const (by fun_prop)
      intro x hx
      left
      rw [Set.uIcc_of_le zero_le_one] at hx
      exact (by linarith [hx.1] : (0:ℝ) < d + x).ne'
  rw [h]
  have : Real.log (d + 1) ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
  linarith

/-- `∫_0^1 (d+w)^{-2} dw ≤ 1/d`. -/
lemma sdt_kint_two {d : ℝ} (hd : 0 < d) :
    ∫ w in (0:ℝ)..1, (d + w) ^ (-(2:ℝ)) ≤ 1 / d := by
  have h : ∫ w in (0:ℝ)..1, (d + w) ^ (-(2:ℝ)) =
      -((d + 1) ^ (-(1:ℝ))) - -((d + 0) ^ (-(1:ℝ))) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun w => -((d + w) ^ (-(1:ℝ))))]
    · intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      have hpos : 0 < d + x := by linarith [hx.1]
      have h1 : HasDerivAt (fun w => d + w) 1 x := by
        simpa using (hasDerivAt_id x).const_add d
      have h2 := ((h1.rpow_const (p := -(1:ℝ)) (Or.inl hpos.ne')).neg)
      convert h2 using 1
      norm_num
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.rpow_const (by fun_prop)
      intro x hx
      left
      rw [Set.uIcc_of_le zero_le_one] at hx
      exact (by linarith [hx.1] : (0:ℝ) < d + x).ne'
  rw [h]
  have hnn : 0 ≤ (d + 1) ^ (-(1:ℝ)) := Real.rpow_nonneg (by linarith) _
  simp only [add_zero, Real.rpow_neg_one] at *
  rw [one_div]
  linarith

/-- `∫_0^1 (d+w)^{-3/2} dw ≤ 2 d^{-1/2}`. -/
lemma sdt_kint_three {d : ℝ} (hd : 0 < d) :
    ∫ w in (0:ℝ)..1, (d + w) ^ (-(3/2:ℝ)) ≤ 2 * d ^ (-(1/2:ℝ)) := by
  have h : ∫ w in (0:ℝ)..1, (d + w) ^ (-(3/2:ℝ)) =
      -2 * (d + 1) ^ (-(1/2:ℝ)) - -2 * (d + 0) ^ (-(1/2:ℝ)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun w => -2 * (d + w) ^ (-(1/2:ℝ)))]
    · intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      have hpos : 0 < d + x := by linarith [hx.1]
      have h1 : HasDerivAt (fun w => d + w) 1 x := by
        simpa using (hasDerivAt_id x).const_add d
      have h2 := ((h1.rpow_const (p := -(1/2:ℝ)) (Or.inl hpos.ne')).const_mul (-2:ℝ))
      convert h2 using 1
      norm_num
      ring_nf
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.rpow_const (by fun_prop)
      intro x hx
      left
      rw [Set.uIcc_of_le zero_le_one] at hx
      exact (by linarith [hx.1] : (0:ℝ) < d + x).ne'
  rw [h]
  have hnn : 0 ≤ (d + 1) ^ (-(1/2:ℝ)) := Real.rpow_nonneg (by linarith) _
  simp only [add_zero]
  linarith

end RieszChaos.ProofsB
