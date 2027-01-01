module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Block H4: scalar comparison principle for the integrated `Y_k` inequality

The H4 comparison step is a scalar barrier argument: a nonnegative continuous function
`u` whose increments satisfy `u b - u a ≤ ∫_a^b g u` with `0 ≤ g ≤ c'` and a `C¹`
exponent `c` obeys `u b e^{-c b} ≤ u a e^{-c a}`.  This file proves that scalar step
without differentiability of `u` and without measurability assumptions beyond
continuity.  It is the analytic core of the descending comparison conjunct of H4; the
remaining obligations are (i) time continuity of the `Y_k` powers, (ii) the pointwise
coefficient inequality `q Y_k^{q-1} T_k ≤ (k l' + j') Y_k^q` on the descending region,
and (iii) the `k = 0` and initial-bound inputs.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4

open MeasureTheory Set
open scoped NNReal ENNReal

/-- **Scalar comparison principle.**  Let `u, g, c` be continuous on `[s, r]`, with
`u ≥ 0`, `g ≥ 0`, `0 ≤ g ≤ c'`, `c` differentiable with derivative `c'` on `[s, r]`,
and suppose `u b - u a ≤ ∫_a^b g u` for all `s ≤ a ≤ b ≤ r`.  Then
`u r * exp (-c r) ≤ u s * exp (-c s)`. -/
theorem trkH4_scalar_comparison
    {u c c' g : ℝ → ℝ} {s r : ℝ} (hsr : s ≤ r)
    (hu_cont : ContinuousOn u (Icc s r))
    (hc_cont : ContinuousOn c (Icc s r))
    (hc'_cont : ContinuousOn c' (Icc s r))
    (hg_cont : ContinuousOn g (Icc s r))
    (hu_nonneg : ∀ x ∈ Icc s r, 0 ≤ u x)
    (hg_nonneg : ∀ x ∈ Icc s r, 0 ≤ g x)
    (hc_deriv : ∀ x ∈ Icc s r, HasDerivAt c (c' x) x)
    (hg_le : ∀ x ∈ Icc s r, g x ≤ c' x)
    (hu_int : ∀ a b : ℝ, s ≤ a → a ≤ b → b ≤ r →
      u b - u a ≤ ∫ x in a..b, g x * u x) :
    u r * Real.exp (-c r) ≤ u s * Real.exp (-c s) := by
  classical
  let Z : ℝ → ℝ := fun x => u x * Real.exp (-c x)
  have hZ_cont : ContinuousOn Z (Icc s r) := by
    refine hu_cont.mul ?_
    refine Real.continuous_exp.comp_continuousOn ?_
    exact hc_cont.neg
  have hne : (Icc s r).Nonempty := ⟨s, left_mem_Icc.mpr hsr⟩
  obtain ⟨r0, hr0mem, hr0max⟩ := isCompact_Icc.exists_isMaxOn hne hZ_cont
  have hr0_bounds : s ≤ r0 ∧ r0 ≤ r := hr0mem
  have hZs_le : Z s ≤ Z r0 := hr0max (left_mem_Icc.mpr hsr)
  -- It suffices to rule out `Z s < Z r`; then `Z s < Z r0`.
  by_contra hnot
  have hnot' : Z s < Z r := not_le.mp hnot
  have hZr0_gt : Z s < Z r0 := lt_of_lt_of_le hnot' (hr0max (right_mem_Icc.mpr hsr))
  have hs0 : s ≤ r0 := hr0_bounds.1
  have hr0r : r0 ≤ r := hr0_bounds.2
  -- Basic nonnegativity and continuity on `[s, r0]`.
  have hsub : Icc s r0 ⊆ Icc s r := Icc_subset_Icc_right hr0r
  have hu_cont0 : ContinuousOn u (Icc s r0) := hu_cont.mono hsub
  have hc_cont0 : ContinuousOn c (Icc s r0) := hc_cont.mono hsub
  have hc'_cont0 : ContinuousOn c' (Icc s r0) := hc'_cont.mono hsub
  have hg_cont0 : ContinuousOn g (Icc s r0) := hg_cont.mono hsub
  have hu_nn0 : ∀ x ∈ Icc s r0, 0 ≤ u x := fun x hx => hu_nonneg x (hsub hx)
  have hg_nn0 : ∀ x ∈ Icc s r0, 0 ≤ g x := fun x hx => hg_nonneg x (hsub hx)
  have hZ_nn : ∀ x ∈ Icc s r0, 0 ≤ Z x := by
    intro x hx
    exact mul_nonneg (hu_nn0 x hx) (Real.exp_pos _).le
  -- `u x ≤ Z r0 * exp (c x)` on `[s, r0]`.
  have hu_le : ∀ x ∈ Icc s r0, u x ≤ Z r0 * Real.exp (c x) := by
    intro x hx
    have hmax : Z x ≤ Z r0 := hr0max (hsub hx)
    have hexp : Real.exp (c x) * Real.exp (-c x) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      simp
    calc u x = u x * (Real.exp (c x) * Real.exp (-c x)) := by rw [hexp, mul_one]
      _ = Z x * Real.exp (c x) := by unfold Z; ring
      _ ≤ Z r0 * Real.exp (c x) := mul_le_mul_of_nonneg_right hmax (Real.exp_pos _).le
  -- Pointwise domination of `g u` by `Z r0 * (c' * exp c)`.
  have hpt : ∀ x ∈ Icc s r0, g x * u x ≤ Z r0 * (c' x * Real.exp (c x)) := by
    intro x hx
    have hgx0 : 0 ≤ g x := hg_nn0 x hx
    have hZx0 : 0 ≤ Z r0 := hZ_nn r0 (right_mem_Icc.mpr hs0)
    have hux_le := hu_le x hx
    have hg_le_x : g x ≤ c' x := hg_le x (hsub hx)
    have hstep1 : g x * u x ≤ g x * (Z r0 * Real.exp (c x)) :=
      mul_le_mul_of_nonneg_left hux_le hgx0
    have hstep2 : g x * (Z r0 * Real.exp (c x)) ≤ c' x * (Z r0 * Real.exp (c x)) :=
      mul_le_mul_of_nonneg_right hg_le_x
        (mul_nonneg hZx0 (Real.exp_pos _).le)
    calc g x * u x ≤ g x * (Z r0 * Real.exp (c x)) := hstep1
      _ ≤ c' x * (Z r0 * Real.exp (c x)) := hstep2
      _ = Z r0 * (c' x * Real.exp (c x)) := by ring
  -- Continuity/integrability of both sides on `[s, r0]`.
  have hgu_cont0 : ContinuousOn (fun x => g x * u x) (Icc s r0) :=
    hg_cont0.mul hu_cont0
  have hF_cont0 : ContinuousOn (fun x : ℝ => Real.exp (c x)) (Icc s r0) :=
    Real.continuous_exp.comp_continuousOn hc_cont0
  have hR_cont0 : ContinuousOn (fun x : ℝ => Z r0 * (c' x * Real.exp (c x)))
      (Icc s r0) :=
    continuousOn_const.mul (hc'_cont0.mul hF_cont0)
  have hgu_int : IntervalIntegrable (fun x => g x * u x) volume s r0 :=
    hgu_cont0.intervalIntegrable_of_Icc hs0
  have hR_int : IntervalIntegrable (fun x : ℝ => Z r0 * (c' x * Real.exp (c x)))
      volume s r0 :=
    hR_cont0.intervalIntegrable_of_Icc hs0
  have hmono : (∫ x in s..r0, g x * u x) ≤
      ∫ x in s..r0, Z r0 * (c' x * Real.exp (c x)) :=
    intervalIntegral.integral_mono_on hs0 hgu_int hR_int hpt
  have hFTC : (∫ x in s..r0, c' x * Real.exp (c x)) =
      Real.exp (c r0) - Real.exp (c s) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => Real.exp (c x)) ?_ ?_
    · intro x hx
      have hxI : x ∈ Icc s r0 := by
        simpa [Set.uIcc_of_le hs0] using hx
      have hd := (hc_deriv x (hsub hxI)).exp
      simpa [mul_comm] using hd
    · exact (hc'_cont0.mul hF_cont0).intervalIntegrable_of_Icc hs0
  have hRint : (∫ x in s..r0, Z r0 * (c' x * Real.exp (c x))) =
      Z r0 * (Real.exp (c r0) - Real.exp (c s)) := by
    rw [intervalIntegral.integral_const_mul, hFTC]
  have hui := hu_int s r0 le_rfl hs0 hr0r
  have hchain : u r0 - u s ≤
      Z r0 * (Real.exp (c r0) - Real.exp (c s)) := by
    calc u r0 - u s ≤ ∫ x in s..r0, g x * u x := hui
      _ ≤ ∫ x in s..r0, Z r0 * (c' x * Real.exp (c x)) := hmono
      _ = Z r0 * (Real.exp (c r0) - Real.exp (c s)) := hRint
  have hcancel_r0 : Real.exp (-c r0) * Real.exp (c r0) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    simp
  have hcancel_s : Real.exp (-c s) * Real.exp (c s) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    simp
  have hu_r0 : u r0 = Z r0 * Real.exp (c r0) := by
    calc u r0 = u r0 * 1 := (mul_one _).symm
      _ = u r0 * (Real.exp (-c r0) * Real.exp (c r0)) := by rw [hcancel_r0]
      _ = (u r0 * Real.exp (-c r0)) * Real.exp (c r0) := by ring
      _ = Z r0 * Real.exp (c r0) := rfl
  have hu_s : u s = Z s * Real.exp (c s) := by
    calc u s = u s * 1 := (mul_one _).symm
      _ = u s * (Real.exp (-c s) * Real.exp (c s)) := by rw [hcancel_s]
      _ = (u s * Real.exp (-c s)) * Real.exp (c s) := by ring
      _ = Z s * Real.exp (c s) := rfl
  have hle_lin : Z r0 * Real.exp (c r0) - Z s * Real.exp (c s) ≤
      Z r0 * (Real.exp (c r0) - Real.exp (c s)) := by
    simpa [hu_r0, hu_s] using hchain
  have hle_exp : Z r0 * Real.exp (c s) ≤ Z s * Real.exp (c s) := by linarith
  have hle' : Z r0 ≤ Z s :=
    le_of_mul_le_mul_right hle_exp (Real.exp_pos (c s))
  linarith [hZr0_gt]

end VPFPChaos.Tracking.H4
