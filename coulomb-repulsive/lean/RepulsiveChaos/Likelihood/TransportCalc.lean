module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # One-variable calculus for the primitive kernels (node A01 of `LIKELIHOOD.md`)

For a function `G` continuous on an open interval `Ioo a b`, the derivative at a point `t`
of the weighted average `u ↦ ∫_0^τ (1 - v/τ) G(u+v) dv` equals `-G t + τ⁻¹ ∫_0^τ G(t+v) dv`.
The proof writes the average through the interval primitives `H(x) = ∫_t^x G` and
`P(x) = ∫_t^x H`, and uses integration by parts. -/

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set Filter Topology
open scoped Interval

/-- An interval with endpoints in an open interval lies in it. -/
theorem tp_uIcc_subset_Ioo {l r x y : ℝ} (hx : x ∈ Ioo l r) (hy : y ∈ Ioo l r) :
    uIcc x y ⊆ Ioo l r := by
  intro z hz
  rw [Set.mem_uIcc] at hz
  rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact ⟨by linarith [hx.1, hx.2, hy.1, hy.2], by linarith [hx.1, hx.2, hy.1, hy.2]⟩

/-- The interval primitive `x ↦ ∫_t^x G`. -/
noncomputable def tpH (G : ℝ → ℝ) (t x : ℝ) : ℝ := ∫ v in t..x, G v

/-- The second interval primitive `x ↦ ∫_t^x H`. -/
noncomputable def tpP (G : ℝ → ℝ) (t x : ℝ) : ℝ := ∫ w in t..x, tpH G t w

theorem tp_H_hasDerivAt {a b : ℝ} {G : ℝ → ℝ} (hG : ContinuousOn G (Ioo a b)) {t : ℝ}
    (ht : t ∈ Ioo a b) {x : ℝ} (hx : x ∈ Ioo a b) : HasDerivAt (tpH G t) (G x) x := by
  have hint : IntervalIntegrable G volume t x :=
    (hG.mono (tp_uIcc_subset_Ioo ht hx)).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hG.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hG.continuousAt (isOpen_Ioo.mem_nhds hx))

theorem tp_P_hasDerivAt {a b : ℝ} {G : ℝ → ℝ} (hG : ContinuousOn G (Ioo a b)) {t : ℝ}
    (ht : t ∈ Ioo a b) {x : ℝ} (hx : x ∈ Ioo a b) : HasDerivAt (tpP G t) (tpH G t x) x := by
  have hHc : ContinuousOn (tpH G t) (Ioo a b) := fun y hy =>
    (tp_H_hasDerivAt hG ht hy).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (tpH G t) volume t x :=
    (hHc.mono (tp_uIcc_subset_Ioo ht hx)).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hHc.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hHc.continuousAt (isOpen_Ioo.mem_nhds hx))

/-- Integration by parts: the weighted integral equals the integral of the primitive `Ψ`. -/
theorem tp_ibp {a b : ℝ} {G : ℝ → ℝ} (hG : ContinuousOn G (Ioo a b)) {t τ u : ℝ} (hτ : 0 < τ)
    (ht : t ∈ Ioo a b) (hcov : Icc u (u + τ) ⊆ Ioo a b) :
    ∫ v in (0:ℝ)..τ, (τ - v) * G (u + v) = (tpP G t (u + τ) - tpP G t u) - τ * tpH G t u := by
  have hu : u ∈ Ioo a b := hcov ⟨le_rfl, by linarith⟩
  have huτ : u + τ ∈ Ioo a b := hcov ⟨by linarith, le_rfl⟩
  have hmem : ∀ x ∈ uIcc (0:ℝ) τ, u + x ∈ Ioo a b := by
    intro x hx
    rw [Set.uIcc_of_le hτ.le] at hx
    exact hcov ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hHc : ContinuousOn (tpH G t) (Ioo a b) := fun y hy =>
    (tp_H_hasDerivAt hG ht hy).continuousAt.continuousWithinAt
  have hΨ : ∀ x ∈ uIcc (0:ℝ) τ,
      HasDerivAt (fun v => tpH G t (u + v) - tpH G t u) (G (u + x)) x := by
    intro x hx
    have h := ((tp_H_hasDerivAt hG ht (hmem x hx)).comp x
      ((hasDerivAt_id' x).const_add u)).sub_const (tpH G t u)
    rw [mul_one] at h
    exact h
  have hU : ∀ x ∈ uIcc (0:ℝ) τ, HasDerivAt (fun v : ℝ => τ - v) (-1) x := fun x _ =>
    ((hasDerivAt_id' x).const_sub τ)
  have hGc : ContinuousOn (fun v => G (u + v)) (uIcc (0:ℝ) τ) :=
    ContinuousOn.comp (g := G) (f := fun v : ℝ => u + v) hG
      (Continuous.continuousOn (by fun_prop)) (fun v hv => hmem v hv)
  have hHcomp : ContinuousOn (fun v => tpH G t (u + v)) (uIcc (0:ℝ) τ) :=
    ContinuousOn.comp (g := tpH G t) (f := fun v : ℝ => u + v) hHc
      (Continuous.continuousOn (by fun_prop)) (fun v hv => hmem v hv)
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0:ℝ)) (b := τ)
    (u := fun v : ℝ => τ - v) (u' := fun _ => (-1:ℝ))
    (v := fun v => tpH G t (u + v) - tpH G t u) (v' := fun v => G (u + v))
    hU hΨ intervalIntegrable_const hGc.intervalIntegrable
  have hI1 : IntervalIntegrable (tpH G t) volume t (u + τ) :=
    (hHc.mono (tp_uIcc_subset_Ioo ht huτ)).intervalIntegrable
  have hI2 : IntervalIntegrable (tpH G t) volume t u :=
    (hHc.mono (tp_uIcc_subset_Ioo ht hu)).intervalIntegrable
  have hA : ∫ x in (0:ℝ)..τ, tpH G t (u + x) = tpP G t (u + τ) - tpP G t u := by
    rw [intervalIntegral.integral_comp_add_left (f := tpH G t) (d := u), add_zero]
    unfold tpP
    exact (intervalIntegral.integral_interval_sub_left hI1 hI2).symm
  have hPint : IntervalIntegrable (fun x => tpH G t (u + x)) volume 0 τ := hHcomp.intervalIntegrable
  have hsplit : ∫ x in (0:ℝ)..τ, (tpH G t (u + x) - tpH G t u) =
      (tpP G t (u + τ) - tpP G t u) - τ * tpH G t u := by
    rw [intervalIntegral.integral_sub hPint intervalIntegrable_const, hA]
    simp [intervalIntegral.integral_const]
  have hsimp := hIBP
  simp only [sub_self, add_zero, zero_mul, mul_zero, sub_zero, neg_one_mul,
    intervalIntegral.integral_neg, neg_neg, zero_sub] at hsimp
  linarith [hsplit, hsimp]

/-- The weighted average written through the interval primitives. -/
theorem tp_F_formula {a b : ℝ} {G : ℝ → ℝ} (hG : ContinuousOn G (Ioo a b)) {t τ u : ℝ}
    (hτ : 0 < τ) (ht : t ∈ Ioo a b) (hcov : Icc u (u + τ) ⊆ Ioo a b) :
    ∫ v in Icc (0:ℝ) τ, (1 - v / τ) * G (u + v) =
      τ⁻¹ * ((tpP G t (u + τ) - tpP G t u) - τ * tpH G t u) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ.le]
  have hfun : ∀ v : ℝ, (1 - v / τ) * G (u + v) = τ⁻¹ * ((τ - v) * G (u + v)) := by
    intro v
    have h1 : τ * τ⁻¹ = 1 := mul_inv_cancel₀ hτ.ne'
    linear_combination (-(G (u + v))) * h1
  simp_rw [hfun]
  rw [intervalIntegral.integral_const_mul, tp_ibp hG hτ ht hcov]

/-- The derivative at `t` of the weighted average of `G` along the window. -/
theorem tp_deriv_avg {a b : ℝ} {G : ℝ → ℝ} (hG : ContinuousOn G (Ioo a b)) {t τ : ℝ}
    (hτ : 0 < τ) (hta : a < t) (htτ : t + τ < b) :
    HasDerivAt (fun u => ∫ v in Icc (0:ℝ) τ, (1 - v / τ) * G (u + v))
      (-G t + τ⁻¹ * ∫ v in Icc (0:ℝ) τ, G (t + v)) t := by
  have ht : t ∈ Ioo a b := ⟨hta, by linarith⟩
  have hVnhds : Ioo a (b - τ) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨hta, by linarith⟩
  have hformula : (fun u => ∫ v in Icc (0:ℝ) τ, (1 - v / τ) * G (u + v)) =ᶠ[𝓝 t]
      (fun u => τ⁻¹ * ((tpP G t (u + τ) - tpP G t u) - τ * tpH G t u)) := by
    filter_upwards [hVnhds] with u hu
    have hu1 : a < u := hu.1
    have hu2 : u < b - τ := hu.2
    exact tp_F_formula hG hτ ht (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have htτ' : t + τ ∈ Ioo a b := ⟨by linarith, htτ⟩
  have hPu : HasDerivAt (fun u => tpP G t (u + τ)) (tpH G t (t + τ)) t := by
    have h := (tp_P_hasDerivAt hG ht htτ').comp t ((hasDerivAt_id' t).add_const τ)
    rw [mul_one] at h
    exact h
  have hPt : HasDerivAt (fun u => tpP G t u) (tpH G t t) t := tp_P_hasDerivAt hG ht ht
  have hHt : HasDerivAt (fun u => tpH G t u) (G t) t := tp_H_hasDerivAt hG ht ht
  have hfinal := ((hPu.sub hPt).sub (hHt.const_mul τ)).const_mul τ⁻¹
  have hderiv := hfinal.congr_of_eventuallyEq hformula
  have hcomp_zero : tpH G t t = 0 := by unfold tpH; simp
  have hRHS : ∫ v in Icc (0:ℝ) τ, G (t + v) = tpH G t (t + τ) := by
    unfold tpH
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ.le,
      intervalIntegral.integral_comp_add_left (f := G) (d := t), add_zero]
  have hτinv : τ⁻¹ * τ = 1 := inv_mul_cancel₀ hτ.ne'
  convert hderiv using 1
  rw [hRHS, hcomp_zero]
  linear_combination (G t) * hτinv

end RepulsiveChaos
