module

public import VPFPChaos.Tracking.Interface.F3
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Basic.ENNReal.BigOperators

/-!
# Block F3: iteration of the Volterra inequality

This file proves the abstract ENNReal Volterra iteration used for the `eq:stop`
estimate: if a nonnegative function `f` satisfies
`f(t) ≤ A + K ∫_0^t (t-s) f(s) ds` on an interval `[0,T]`, then
`f(t) ≤ A cosh(√K t)`.

The proof is by finite iteration of the nonnegative integral operator
`u ↦ ∫₀ᵗ (t-s) u(s) ds`, whose `n`-th iterate applied to `1` is
`t^{2n}/(2n)!`.  No measurability of `f` in time is required; only the
explicit polynomial terms occurring at each finite iteration are used in
additivity.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The convolution operator `u ↦ ∫₀ᵗ (t-s) u(s) ds` on `[0,∞]`, without imposing
measurability of `u`. -/
noncomputable def trkF3_op (u : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (t - s) * u s

/-- Elementary convolution integral: `∫₀ᵗ (t-s) s^m ds = t^{m+2}/((m+1)(m+2))`. -/
lemma trkF3_integral_mul_sub_pow (t : ℝ) (m : ℕ) :
    ∫ s in (0 : ℝ)..t, (t - s) * s ^ m = t ^ (m + 2) / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by
  let F : ℝ → ℝ := fun s =>
    t * s ^ (m + 1) / ((m + 1 : ℕ) : ℝ) - s ^ (m + 2) / ((m + 2 : ℕ) : ℝ)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt F (t * s ^ m - s ^ (m + 1)) s := by
    intro s _hs
    have h1 : HasDerivAt (fun x : ℝ => x ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * s ^ m) s := by
      simpa [Nat.cast_add, Nat.cast_one] using (hasDerivAt_pow (m + 1) s)
    have h2 : HasDerivAt (fun x : ℝ => x ^ (m + 2)) (((m + 2 : ℕ) : ℝ) * s ^ (m + 1)) s := by
      simpa [Nat.cast_add, Nat.cast_one] using (hasDerivAt_pow (m + 2) s)
    have hm1 : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hm2 : (((m + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hA := (h1.const_mul t).div_const (((m + 1 : ℕ) : ℝ))
    have hB := h2.div_const (((m + 2 : ℕ) : ℝ))
    have hsub := hA.sub hB
    convert hsub using 1
    field_simp [hm1, hm2]
  have hint : IntervalIntegrable (fun s : ℝ => t * s ^ m - s ^ (m + 1)) volume (0 : ℝ) t :=
    ((continuous_const.mul (continuous_id.pow m)).sub (continuous_id.pow (m + 1))).intervalIntegrable 0 t
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hF0 : F 0 = 0 := by
    dsimp [F]
    have hm1 : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hm2 : (((m + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
    simp [zero_pow (Nat.succ_ne_zero m), zero_pow (Nat.succ_ne_zero (m + 1))]
  have hFt : F t = t ^ (m + 2) / (((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) := by
    dsimp [F]
    have hm1 : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hm2 : (((m + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
    have hpowt : t * t ^ (m + 1) = t ^ (m + 2) := by
      rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]
      ring
    rw [hpowt]
    field_simp [hm1, hm2]
    push_cast
    ring
  have hcongr : (∫ s in (0 : ℝ)..t, (t - s) * s ^ m) =
      ∫ s in (0 : ℝ)..t, (t * s ^ m - s ^ (m + 1)) := by
    refine intervalIntegral.integral_congr fun s _hs => ?_
    ring
  rw [hcongr, hInt, hFt, hF0, sub_zero]

/-- Closed form of the `n`-th iterate of `trkF3_op` applied to `1`. -/
lemma trkF3_op_one_iterate (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (trkF3_op^[n] (fun _ : ℝ => (1 : ℝ≥0∞))) t =
      ENNReal.ofReal (t ^ (2 * n) / (Nat.factorial (2 * n) : ℝ) : ℝ) := by
  induction n generalizing t with
  | zero =>
      simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      change (∫⁻ s in Set.Ioc (0 : ℝ) t,
        ENNReal.ofReal (t - s) * (trkF3_op^[n] (fun _ : ℝ => (1 : ℝ≥0∞))) s) =
          ENNReal.ofReal (t ^ (2 * (n + 1)) /
            (Nat.factorial (2 * (n + 1)) : ℝ))
      have hcongr : (∫⁻ s in Set.Ioc (0 : ℝ) t,
          ENNReal.ofReal (t - s) * (trkF3_op^[n] (fun _ : ℝ => (1 : ℝ≥0∞))) s) =
          ∫⁻ s in Set.Ioc (0 : ℝ) t,
            ENNReal.ofReal ((t - s) * (s ^ (2 * n) / (Nat.factorial (2 * n) : ℝ))) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hs0 : 0 ≤ s := le_of_lt hs.1
        have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
        rw [ih hs0]
        rw [← ENNReal.ofReal_mul hts]
      rw [hcongr]
      let f : ℝ → ℝ := fun s => (t - s) * (s ^ (2 * n) / (Nat.factorial (2 * n) : ℝ))
      have hfcont : Continuous f := by
        dsimp [f]
        fun_prop
      have hf_int_Icc : IntegrableOn f (Set.Icc (0 : ℝ) t) volume := hfcont.integrableOn_Icc
      have hf_int : IntegrableOn f (Set.Ioc (0 : ℝ) t) volume :=
        hf_int_Icc.mono_set Ioc_subset_Icc_self
      have hf_nn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) t)] f := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        dsimp [f]
        exact mul_nonneg (sub_nonneg.mpr hs.2) (div_nonneg (pow_nonneg (le_of_lt hs.1) _) (by positivity))
      have hof := ofReal_integral_eq_lintegral_ofReal hf_int hf_nn
      rw [← hof]
      rw [show (∫ s in Set.Ioc (0 : ℝ) t, f s) = ∫ s in (0 : ℝ)..t, f s by
        rw [intervalIntegral.integral_of_le ht]]
      have hf_eq : f = fun s => (t - s) * s ^ (2 * n) * ((Nat.factorial (2 * n) : ℝ)⁻¹) := by
        funext s
        dsimp [f]
        rw [div_eq_mul_inv]
        ring
      rw [hf_eq, intervalIntegral.integral_mul_const]
      rw [trkF3_integral_mul_sub_pow]
      have hfacNat : Nat.factorial (2 * (n + 1)) =
          (2 * n + 2) * (2 * n + 1) * Nat.factorial (2 * n) := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ,
          show 2 * n + 1 = (2 * n) + 1 by omega, Nat.factorial_succ]
        ring
      have hfac : (Nat.factorial (2 * (n + 1)) : ℝ) =
          ((2 * n + 2 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) *
            (Nat.factorial (2 * n) : ℝ) := by
        exact_mod_cast hfacNat
      have hpow : (2 * n + 2) = 2 * (n + 1) := by omega
      rw [hpow, hfac]
      field_simp [show ((2 * n + 1 : ℕ) : ℝ) ≠ 0 by positivity,
        show ((2 * n + 2 : ℕ) : ℝ) ≠ 0 by positivity,
        show (Nat.factorial (2 * n) : ℝ) ≠ 0 by positivity]
      ring

end VPFPChaos.Tracking.F3
