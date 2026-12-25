module

public import RepulsiveChaos.Infra.Profile
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The primitive `G(r) = ∫_0^r g` of a radial profile and the constant `c₀ = 1 + G(1)`

Derived definitions (not new contracts): in Part D, `G(r) = r^(2-σ)/(2-σ)` for `r ≤ 1` and `c₀ = 1 + 1/(2-σ)`;
in general `c₀ = ∫_0^∞ g` because `g = r^(-2)` on `[1,∞)`. -/

@[expose] public section
namespace RepulsiveChaos
open Set MeasureTheory

/-- `G(r) = ∫_0^r g`. -/
noncomputable def profPrim (g : ℝ → ℝ) (r : ℝ) : ℝ := ∫ x in (0 : ℝ)..r, g x

/-- `c₀ = 1 + ∫_0^1 g` (`= ∫_0^∞ g` when `g = r^(-2)` on `[1,∞)`). -/
noncomputable def profC0 (g : ℝ → ℝ) : ℝ := 1 + profPrim g 1

namespace IsRadialProfile
variable {σ Cg : ℝ} {g : ℝ → ℝ}

theorem le_pow (h : IsRadialProfile σ Cg g) (hC : 0 ≤ Cg) {r : ℝ} (hr : 0 < r) :
    g r ≤ Cg * r ^ (1 - σ) :=
  (h.le_env r hr).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC)

theorem integrableOn_Ioc (h : IsRadialProfile σ Cg g) (hC : 0 ≤ Cg) (hσ1 : σ < 1) {r : ℝ}
    (hr : 0 < r) : IntegrableOn g (Ioc 0 r) := by
  have hpow : IntegrableOn (fun x : ℝ => Cg * x ^ (1 - σ)) (Ioc 0 r) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r) (r := 1 - σ)
      (by linarith)).const_mul Cg
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).1 this
  refine Integrable.mono' hpow ?_ ?_
  · exact (h.cont.mono (fun x (hx : x ∈ Ioc (0 : ℝ) r) => hx.1)).aestronglyMeasurable measurableSet_Ioc
  · rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall (fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (h.pos x hx.1)]
    exact h.le_pow hC hx.1

theorem intervalIntegrable (h : IsRadialProfile σ Cg g) (hC : 0 ≤ Cg) (hσ1 : σ < 1) {r : ℝ}
    (hr : 0 < r) : IntervalIntegrable g volume 0 r :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).2 (h.integrableOn_Ioc hC hσ1 hr)

theorem hasDerivAt_prim (h : IsRadialProfile σ Cg g) (hC : 0 ≤ Cg) (hσ1 : σ < 1) {r : ℝ}
    (hr : 0 < r) : HasDerivAt (profPrim g) (g r) r := by
  unfold profPrim
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable hC hσ1 hr)
    ((h.cont.stronglyMeasurableAtFilter isOpen_Ioi) r hr)
    (h.cont.continuousAt (Ioi_mem_nhds hr))

theorem prim_nonneg (h : IsRadialProfile σ Cg g) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ profPrim g r := by
  unfold profPrim
  rw [intervalIntegral.integral_of_le hr]
  exact setIntegral_nonneg measurableSet_Ioc (fun x hx => (h.pos x hx.1).le)

theorem prim_mono (h : IsRadialProfile σ Cg g) (hC : 0 ≤ Cg) (hσ1 : σ < 1) {r s : ℝ} (hr : 0 ≤ r)
    (hrs : r ≤ s) : profPrim g r ≤ profPrim g s := by
  rcases eq_or_lt_of_le hr with h0 | h0
  · subst h0
    have : profPrim g 0 = 0 := by simp [profPrim]
    rw [this]; exact h.prim_nonneg (hr.trans hrs)
  have hs0 : 0 < s := lt_of_lt_of_le h0 hrs
  unfold profPrim
  rw [intervalIntegral.integral_of_le hr, intervalIntegral.integral_of_le (hr.trans hrs)]
  exact setIntegral_mono_set (h.integrableOn_Ioc hC hσ1 hs0)
    (ae_restrict_of_forall_mem measurableSet_Ioc (fun x hx => (h.pos x hx.1).le))
    (Filter.Eventually.of_forall (fun x hx => Ioc_subset_Ioc_right hrs hx))

/-- `G(r) ≤ Cg r^(2-σ)/(2-σ)` for `r ≥ 0`. -/
theorem prim_le (h : IsRadialProfile σ Cg g) (hC : 0 ≤ Cg) (hσ1 : σ < 1) {r : ℝ} (hr : 0 ≤ r) :
    profPrim g r ≤ Cg * (r ^ (2 - σ) / (2 - σ)) := by
  rcases eq_or_lt_of_le hr with h0 | h0
  · subst h0
    have h2 : (2 - σ) ≠ 0 := by intro e; linarith
    simp [profPrim, Real.zero_rpow h2]
  unfold profPrim
  rw [intervalIntegral.integral_of_le hr]
  have hpow : IntegrableOn (fun x : ℝ => Cg * x ^ (1 - σ)) (Ioc 0 r) := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := r) (r := 1 - σ)
      (by linarith)).const_mul Cg
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).1 this
  have h1 : ∫ x in Ioc 0 r, g x ≤ ∫ x in Ioc 0 r, Cg * x ^ (1 - σ) :=
    setIntegral_mono_on (h.integrableOn_Ioc hC hσ1 h0) hpow measurableSet_Ioc
      (fun x hx => h.le_pow hC hx.1)
  have h2 : ∫ x in Ioc 0 r, Cg * x ^ (1 - σ) = Cg * (r ^ (2 - σ) / (2 - σ)) := by
    rw [← intervalIntegral.integral_of_le hr, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith))]
    have h2 : (2 - σ) ≠ 0 := by intro e; linarith
    rw [show 1 - σ + 1 = 2 - σ by ring, Real.zero_rpow h2]
    ring
  linarith

end IsRadialProfile

end RepulsiveChaos
