module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

/-- Antiderivative of the error majorant `C (h^(1/12-1) + d (h^2)⁻¹)`. -/
lemma hsj_err_integral {C d s T : ℝ} (hC : 0 ≤ C) (hd : 0 < d) (hds : d ≤ s) (hsT : s ≤ T) :
    ∫ h in d..s, C * (h ^ ((1/12 : ℝ) - 1) + d * (h ^ 2)⁻¹)
      ≤ C * (12 * T ^ (1/12 : ℝ) + 1) := by
  have hderiv : ∀ x ∈ uIcc d s, HasDerivAt (fun h => C * (12 * h ^ (1/12 : ℝ) - d * h⁻¹))
      (C * (x ^ ((1/12 : ℝ) - 1) + d * (x ^ 2)⁻¹)) x := by
    intro x hx
    have hx0 : 0 < x := by
      rcases Set.mem_uIcc.mp hx with h | h
      · linarith [h.1]
      · linarith [h.1]
    have h1 : HasDerivAt (fun h : ℝ => h ^ (1/12 : ℝ)) ((1/12 : ℝ) * x ^ ((1/12 : ℝ) - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
    have h2 : HasDerivAt (fun h : ℝ => d * h⁻¹) (d * (-(x ^ 2)⁻¹)) x :=
      (hasDerivAt_inv hx0.ne').const_mul d
    have h3 := ((h1.const_mul 12).sub h2).const_mul C
    convert h3 using 1
    ring
  have hcont : ContinuousOn (fun h : ℝ => C * (h ^ ((1/12 : ℝ) - 1) + d * (h ^ 2)⁻¹)) (uIcc d s) := by
    intro x hx
    have hx0 : 0 < x := by
      rcases Set.mem_uIcc.mp hx with h | h
      · linarith [h.1]
      · linarith [h.1]
    apply ContinuousAt.continuousWithinAt
    have hxne : x ≠ 0 := hx0.ne'
    have hA : ContinuousAt (fun h : ℝ => h ^ ((1/12 : ℝ) - 1)) x :=
      Real.continuousAt_rpow_const x _ (Or.inl hxne)
    have hB : ContinuousAt (fun h : ℝ => d * (h ^ 2)⁻¹) x := by
      apply ContinuousAt.mul continuousAt_const
      exact ((continuous_pow 2).continuousAt).inv₀ (pow_ne_zero 2 hxne)
    exact (hA.add hB).const_mul C
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable)]
  have hsT' : s ^ (1/12 : ℝ) ≤ T ^ (1/12 : ℝ) :=
    Real.rpow_le_rpow (by linarith) hsT (by norm_num)
  have hd12 : 0 ≤ d ^ (1/12 : ℝ) := Real.rpow_nonneg hd.le _
  have hds' : 0 ≤ d * s⁻¹ := by
    have : 0 < s := lt_of_lt_of_le hd hds
    positivity
  have h1 : C * s ^ (1/12 : ℝ) ≤ C * T ^ (1/12 : ℝ) := mul_le_mul_of_nonneg_left hsT' hC
  have h2 : 0 ≤ C * (d * s⁻¹) := mul_nonneg hC hds'
  have h3 : 0 ≤ C * d ^ (1/12 : ℝ) := mul_nonneg hC hd12
  have h4 : d * d⁻¹ = 1 := mul_inv_cancel₀ hd.ne'
  rw [h4]
  nlinarith [h1, h2, h3]

lemma hsj_err_cont {C d : ℝ} (hd : 0 < d) :
    ContinuousOn (fun h : ℝ => C * (h ^ ((1/12 : ℝ) - 1) + d * (h ^ 2)⁻¹)) (Ioi 0) := by
  intro x hx
  have hxne : x ≠ 0 := (ne_of_gt (show (0:ℝ) < x from hx))
  apply ContinuousAt.continuousWithinAt
  have hA : ContinuousAt (fun h : ℝ => h ^ ((1/12 : ℝ) - 1)) x :=
    Real.continuousAt_rpow_const x _ (Or.inl hxne)
  have hB : ContinuousAt (fun h : ℝ => d * (h ^ 2)⁻¹) x := by
    apply ContinuousAt.mul continuousAt_const
    exact ((continuous_pow 2).continuousAt).inv₀ (pow_ne_zero 2 hxne)
  exact (hA.add hB).const_mul C

lemma hsj_J_bound {T C d : ℝ} {G : ℝ → ℝ → ℝ} {I : ℝ → ℝ}
    (hGc : Continuous (Function.uncurry G)) (hC : 0 ≤ C) (hd : 0 < d) (hT : 0 < T)
    (hGd : ∀ r ∈ Icc (0:ℝ) T, ∀ r' ∈ Icc (0:ℝ) T, |G r r'| ≤ C / d)
    (hGe : ∀ r h : ℝ, 0 ≤ r → 0 < h → r + h ≤ T →
      |h * G r (r + h) - 2 * Real.pi * I r| ≤ C * (h ^ (1/12 : ℝ) + d / h))
    {t r : ℝ} (hr0 : 0 ≤ r) (hrt : r ≤ t) (htT : t ≤ T) :
    |(∫ h in (0:ℝ)..(t - r), G r (r + h)) - 2 * Real.pi * I r * max (Real.log ((t - r) / d)) 0|
      ≤ C + C * (12 * T ^ (1/12 : ℝ) + 1) := by
  have hs0 : 0 ≤ t - r := by linarith
  have hgc : Continuous (fun h : ℝ => G r (r + h)) :=
    hGc.comp (continuous_const.prodMk (continuous_const.add continuous_id))
  have hrT : r ∈ Icc (0:ℝ) T := ⟨hr0, by linarith⟩
  have hGb : ∀ x ∈ Ioc (0:ℝ) (t - r), ‖G r (r + x)‖ ≤ C / d := by
    intro x hx
    rw [Real.norm_eq_abs]
    exact hGd r hrT (r + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hCC : 0 ≤ C * (12 * T ^ (1/12 : ℝ) + 1) := by
    have : 0 ≤ T ^ (1/12 : ℝ) := Real.rpow_nonneg hT.le _
    positivity
  rcases lt_or_ge (t - r) d with hsd | hds
  · -- the case s < d: the main term vanishes
    have hlog : max (Real.log ((t - r) / d)) 0 = 0 :=
      max_eq_right (Real.log_nonpos (div_nonneg hs0 hd.le) ((div_le_one hd).mpr hsd.le))
    rw [hlog, mul_zero, sub_zero]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := t - r) (C := C / d) (f := fun h => G r (r + h))
      (fun x hx => hGb x (by rwa [Set.uIoc_of_le hs0] at hx))
    rw [Real.norm_eq_abs] at hb
    have h2 : C / d * |t - r - 0| ≤ C := by
      rw [sub_zero, abs_of_nonneg hs0]
      have : C / d * (t - r) ≤ C / d * d :=
        mul_le_mul_of_nonneg_left hsd.le (div_nonneg hC hd.le)
      rw [div_mul_cancel₀ C hd.ne'] at this
      exact this
    linarith
  · -- the case d ≤ s
    have hspos : 0 < t - r := lt_of_lt_of_le hd hds
    have hlog : max (Real.log ((t - r) / d)) 0 = Real.log ((t - r) / d) :=
      max_eq_left (Real.log_nonneg ((one_le_div hd).mpr hds))
    rw [hlog]
    have hsplit : ∫ h in (0:ℝ)..(t - r), G r (r + h)
        = (∫ h in (0:ℝ)..d, G r (r + h)) + ∫ h in d..(t - r), G r (r + h) :=
      (intervalIntegral.integral_add_adjacent_intervals (hgc.intervalIntegrable _ _)
        (hgc.intervalIntegrable _ _)).symm
    -- the piece over (0, d)
    have hA : |∫ h in (0:ℝ)..d, G r (r + h)| ≤ C := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0:ℝ)) (b := d) (C := C / d) (f := fun h => G r (r + h))
        (fun x hx => hGb x ⟨(Set.uIoc_of_le hd.le ▸ hx).1,
          by have := (Set.uIoc_of_le hd.le ▸ hx).2; linarith⟩)
      rw [Real.norm_eq_abs] at hb
      have h2 : C / d * |d - 0| = C := by
        rw [sub_zero, abs_of_pos hd, div_mul_cancel₀ C hd.ne']
      linarith
    -- the piece over (d, t - r)
    have hcin : ContinuousOn (fun h : ℝ => h⁻¹) (uIcc d (t - r)) := by
      apply ContinuousOn.inv₀ continuousOn_id
      intro x hx
      have hx0 : 0 < x := by
        rcases Set.mem_uIcc.mp hx with h | h
        · linarith [h.1]
        · linarith [h.1]
      exact hx0.ne'
    have hinv : ∫ h in d..(t - r), 2 * Real.pi * I r * h⁻¹
        = 2 * Real.pi * I r * Real.log ((t - r) / d) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hd hspos]
    have hsplitE : ∫ h in d..(t - r), G r (r + h)
        = 2 * Real.pi * I r * Real.log ((t - r) / d)
          + ∫ h in d..(t - r), (G r (r + h) - 2 * Real.pi * I r * h⁻¹) := by
      have hc1 : IntervalIntegrable (fun h : ℝ => 2 * Real.pi * I r * h⁻¹) volume d (t - r) :=
        ContinuousOn.intervalIntegrable (continuousOn_const.mul hcin)
      have hc2 : IntervalIntegrable (fun h : ℝ => G r (r + h) - 2 * Real.pi * I r * h⁻¹) volume d (t - r) :=
        ContinuousOn.intervalIntegrable ((hgc.continuousOn).sub (continuousOn_const.mul hcin))
      rw [← hinv, ← intervalIntegral.integral_add hc1 hc2]
      congr 1
      funext h
      ring
    have hE : |∫ h in d..(t - r), (G r (r + h) - 2 * Real.pi * I r * h⁻¹)|
        ≤ C * (12 * T ^ (1/12 : ℝ) + 1) := by
      have hint : IntervalIntegrable (fun h : ℝ => C * (h ^ ((1/12 : ℝ) - 1) + d * (h ^ 2)⁻¹))
          volume d (t - r) := by
        apply ContinuousOn.intervalIntegrable
        apply (hsj_err_cont (C := C) hd).mono
        intro x hx
        show 0 < x
        rcases Set.mem_uIcc.mp hx with h | h <;> linarith [h.1, h.2]
      have hb := intervalIntegral.norm_integral_le_of_norm_le (f := fun h =>
          G r (r + h) - 2 * Real.pi * I r * h⁻¹)
          (g := fun h => C * (h ^ ((1/12 : ℝ) - 1) + d * (h ^ 2)⁻¹)) hds
          (Filter.Eventually.of_forall (fun x hx => ?_)) hint
      · rw [Real.norm_eq_abs] at hb
        exact hb.trans (hsj_err_integral hC hd hds (by linarith))
      · have hx0 : 0 < x := lt_of_lt_of_le hd hx.1.le
        have hgE := hGe r x hr0 hx0 (by linarith [hx.2])
        have key : G r (r + x) - 2 * Real.pi * I r * x⁻¹
            = (x * G r (r + x) - 2 * Real.pi * I r) / x := by
          field_simp
        have hid : C * (x ^ (1/12 : ℝ) + d / x) / x
            = C * (x ^ ((1/12 : ℝ) - 1) + d * (x ^ 2)⁻¹) := by
          rw [Real.rpow_sub_one hx0.ne']
          field_simp
        rw [Real.norm_eq_abs, key, abs_div, abs_of_pos hx0, ← hid]
        exact div_le_div_of_nonneg_right hgE hx0.le
    have hfin : (∫ h in (0:ℝ)..d, G r (r + h)) + (2 * Real.pi * I r * Real.log ((t - r) / d)
        + ∫ h in d..(t - r), (G r (r + h) - 2 * Real.pi * I r * h⁻¹))
        - 2 * Real.pi * I r * Real.log ((t - r) / d)
        = (∫ h in (0:ℝ)..d, G r (r + h)) + ∫ h in d..(t - r), (G r (r + h) - 2 * Real.pi * I r * h⁻¹) := by
      ring
    rw [hsplit, hsplitE, hfin]
    calc _ ≤ |∫ h in (0:ℝ)..d, G r (r + h)| + |∫ h in d..(t - r), (G r (r + h) - 2 * Real.pi * I r * h⁻¹)| :=
          abs_add_le _ _
      _ ≤ C + C * (12 * T ^ (1/12 : ℝ) + 1) := by linarith

end RieszChaos.ProofsB
