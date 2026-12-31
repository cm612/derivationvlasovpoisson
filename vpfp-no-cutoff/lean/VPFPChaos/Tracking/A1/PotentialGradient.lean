module

public import VPFPChaos.Tracking.A1.PotDeriv
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Block A1: Newton's identities for the mollified potential

For `g(x) = |x|⁻¹ - (|·|⁻¹ * φ_a * φ_a)(x)` and `A = K - K_a`:
`g ≥ 0` away from `0`, `A = -∇g`, and `|A(x)| ≤ |x|⁻² 1_{|x| ≤ a}`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A1

open CoulombCutoff MeasureTheory Set Real Filter
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- `φ_a * φ_a` is a radial probability density supported in the ball of radius `a`. -/
lemma trkA1_phi2_radialDensity {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    trkA1_RadialDensity (trkA1_phi2 φ a) a where
  nonneg_R := ha.le
  continuous := trkA1_phi2_continuous hφ ha
  nonneg := trkA1_phi2_nonneg hφ ha
  radial := trkA1_phi2_radial hφ ha
  support := fun _x hx => trkA1_phi2_support hφ ha hx
  mass := trkA1_phi2_integral hφ ha

/-- The radial representation `H(r) = r⁻¹ - 4π P(r)` of `g` on `x ≠ 0`. -/
noncomputable def trkA1_H (φ : Pos → ℝ) (a r : ℝ) : ℝ :=
  r⁻¹ - 4 * Real.pi * trkA1_potInt (trkA1_phi2 φ a) a r

/-- `g(x) = H(|x|)` for `x ≠ 0`. -/
lemma trkA1_g_eq_H {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {x : Pos} (hx : x ≠ 0) :
    trkA1_g φ a x = trkA1_H φ a ‖x‖ := by
  unfold trkA1_g trkA1_H trkA1_potInt
  rw [trkA1_potential_radial (trkA1_phi2_radialDensity hφ ha) hx]

/-- Newton's theorem: `g ≥ 0` away from `0`. -/
lemma trkA1_g_nonneg {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    ∀ x : Pos, x ≠ 0 → 0 ≤ trkA1_g φ a x := by
  intro x hx
  let ρ : Pos → ℝ := trkA1_phi2 φ a
  have hρ : trkA1_RadialDensity ρ a := trkA1_phi2_radialDensity hφ ha
  let r : ℝ := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hcont1 : Continuous fun s : ℝ => s ^ 2 * trkA1_prof ρ s / max r s := by
    have hnum : Continuous fun s : ℝ => s ^ 2 * trkA1_prof ρ s :=
      (continuous_pow 2).mul hρ.prof_continuous
    refine Continuous.div hnum (continuous_const.max continuous_id) ?_
    intro s
    exact ne_of_gt (lt_of_lt_of_le hr (le_max_left r s))
  have hcont2 : Continuous fun s : ℝ => r⁻¹ * (s ^ 2 * trkA1_prof ρ s) :=
    continuous_const.mul ((continuous_pow 2).mul hρ.prof_continuous)
  have hmono : (∫ s in (0 : ℝ)..a, s ^ 2 * trkA1_prof ρ s / max r s) ≤
      ∫ s in (0 : ℝ)..a, r⁻¹ * (s ^ 2 * trkA1_prof ρ s) := by
    refine intervalIntegral.integral_mono_on ha.le
      (hcont1.intervalIntegrable (μ := volume) 0 a)
      (hcont2.intervalIntegrable (μ := volume) 0 a) ?_
    intro s hs
    have hmaxge : r ≤ max r s := le_max_left r s
    have hmaxpos : 0 < max r s := lt_of_lt_of_le hr hmaxge
    have hnum : 0 ≤ s ^ 2 * trkA1_prof ρ s :=
      mul_nonneg (sq_nonneg s) (hρ.prof_nonneg s)
    have hinv : (max r s)⁻¹ ≤ r⁻¹ := inv_anti₀ hr hmaxge
    calc s ^ 2 * trkA1_prof ρ s / max r s
        = (s ^ 2 * trkA1_prof ρ s) * (max r s)⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ (s ^ 2 * trkA1_prof ρ s) * r⁻¹ :=
          mul_le_mul_of_nonneg_left hinv hnum
      _ = r⁻¹ * (s ^ 2 * trkA1_prof ρ s) := by ring
  have hmass := hρ.mass_eq_radial_interval
  rw [hρ.mass] at hmass
  have h4 : (4 * Real.pi) ≠ 0 := by positivity
  have hIntMass : (∫ s in (0 : ℝ)..a, s ^ 2 * trkA1_prof ρ s) = (4 * Real.pi)⁻¹ := by
    field_simp [h4] at hmass ⊢
    linarith
  have hP : trkA1_potInt ρ a r ≤ r⁻¹ * (4 * Real.pi)⁻¹ := by
    unfold trkA1_potInt
    calc (∫ s in (0 : ℝ)..a, s ^ 2 * trkA1_prof ρ s / max r s)
        ≤ ∫ s in (0 : ℝ)..a, r⁻¹ * (s ^ 2 * trkA1_prof ρ s) := hmono
      _ = r⁻¹ * ∫ s in (0 : ℝ)..a, s ^ 2 * trkA1_prof ρ s :=
          intervalIntegral.integral_const_mul r⁻¹ _
      _ = r⁻¹ * (4 * Real.pi)⁻¹ := by rw [hIntMass]
  have h4pi : 0 ≤ 4 * Real.pi := by positivity
  have hle : 4 * Real.pi * trkA1_potInt ρ a r ≤ r⁻¹ := by
    calc 4 * Real.pi * trkA1_potInt ρ a r
        ≤ 4 * Real.pi * (r⁻¹ * (4 * Real.pi)⁻¹) :=
          mul_le_mul_of_nonneg_left hP h4pi
      _ = r⁻¹ := by field_simp [h4, hr.ne']
  rw [trkA1_g_eq_H hφ ha hx]
  unfold trkA1_H
  dsimp only [r] at hle ⊢
  linarith

/-- Derivative of `H` at `r > 0`. -/
lemma trkA1_H_hasDerivAt {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun u : ℝ => trkA1_H φ a u)
      (-(1 - trkA1_theta (trkA1_phi2 φ a) r) / r ^ 2) r := by
  let ρ : Pos → ℝ := trkA1_phi2 φ a
  have hρ : trkA1_RadialDensity ρ a := trkA1_phi2_radialDensity hφ ha
  have hinv : HasDerivAt (fun u : ℝ => u⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr.ne'
  have hpot := trkA1_potInt_hasDerivAt hρ hr
  have hscaled := hpot.const_mul (-4 * Real.pi)
  have hsum := hinv.add hscaled
  change HasDerivAt (fun u : ℝ => u⁻¹ + (-4 * Real.pi) * trkA1_potInt ρ a u)
    ((-(r ^ 2)⁻¹) + (-4 * Real.pi) *
      (-((∫ s in (0 : ℝ)..r, s ^ 2 * trkA1_prof ρ s) / r ^ 2))) r at hsum
  have hfun : (fun u : ℝ => u⁻¹ + (-4 * Real.pi) * trkA1_potInt ρ a u) =
      fun u : ℝ => trkA1_H φ a u := by
    funext u
    unfold trkA1_H
    ring
  rw [hfun] at hsum
  convert hsum using 1
  unfold trkA1_theta
  field_simp [hr.ne']
  ring

/-- Derivative of the Euclidean norm at `x ≠ 0`. -/
lemma trkA1_hasFDerivAt_norm {x : Pos} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Pos => ‖y‖) (innerSL ℝ (‖x‖⁻¹ • x)) x := by
  have hsq : HasFDerivAt (fun y : Pos => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hpos : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_pos_iff.mpr hx).ne'
  have hsqrt := hsq.sqrt hpos
  have hfun : (fun y : Pos => Real.sqrt (‖y‖ ^ 2)) = fun y : Pos => ‖y‖ := by
    funext y
    rw [Real.sqrt_sq (norm_nonneg y)]
  rw [hfun] at hsqrt
  convert hsqrt using 1
  rw [Real.sqrt_sq (norm_nonneg x)]
  ext v
  simp [innerSL, inner_smul_left, smul_eq_mul]
  field_simp [norm_ne_zero_iff.mpr hx]

/-- Gradient of `g` at `x ≠ 0`, in terms of the derivative of `H`. -/
lemma trkA1_g_hasFDerivAt {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {x : Pos} (hx : x ≠ 0) :
    HasFDerivAt (trkA1_g φ a)
      ((-(1 - trkA1_theta (trkA1_phi2 φ a) ‖x‖) / ‖x‖ ^ 2) •
        innerSL ℝ (‖x‖⁻¹ • x)) x := by
  let r : ℝ := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hH := trkA1_H_hasDerivAt hφ ha hr
  have hnorm := trkA1_hasFDerivAt_norm hx
  have hcomp := hH.comp_hasFDerivAt x hnorm
  have hev : (fun y : Pos => trkA1_g φ a y) =ᶠ[nhds x]
      (trkA1_H φ a ∘ fun y : Pos => ‖y‖) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show x ∈ {y : Pos | 0 < ‖y‖} from norm_pos_iff.mpr hx)] with y hy
    exact trkA1_g_eq_H hφ ha (norm_pos_iff.mp hy)
  exact hcomp.congr_of_eventuallyEq hev

/-- `A = (1 - θ) • K` away from the origin. -/
lemma trkA1_A_eq_smul {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {x : Pos} (hx : x ≠ 0) :
    trkA1_A φ a x = (1 - trkA1_theta (trkA1_phi2 φ a) ‖x‖) • kC x := by
  have hρ := trkA1_phi2_radialDensity hφ ha
  unfold trkA1_A trkA1_Ka
  rw [trkA1_convK_radial_eq hρ hx]
  simpa only [one_smul] using
    (sub_smul (1 : ℝ) (trkA1_theta (trkA1_phi2 φ a) ‖x‖) (kC x)).symm

/-- **Second Newton identity**: `A = -∇g` away from `0`. -/
theorem trkA1_A_eq_neg_gradient {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    ∀ x : Pos, x ≠ 0 → trkA1_A φ a x = -gradient (trkA1_g φ a) x := by
  intro x hx
  let r : ℝ := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  let θ : ℝ := trkA1_theta (trkA1_phi2 φ a) r
  let H' : ℝ := -(1 - θ) / r ^ 2
  have hfd := trkA1_g_hasFDerivAt hφ ha hx
  have hgrad : gradient (trkA1_g φ a) x = H' • (r⁻¹ • x) := by
    refine ext_inner_right ℝ fun v => ?_
    rw [inner_gradient_left, hfd.fderiv]
    simp [innerSL, inner_smul_left, smul_eq_mul, H', r, θ, mul_assoc]
  rw [trkA1_A_eq_smul hφ ha hx]
  rw [hgrad]
  have hkc : kC x = (r ^ 2)⁻¹ • (r⁻¹ • x) := by
    unfold kC
    rw [smul_smul, show ‖x‖ = r from rfl]
    congr 1
    field_simp [hr.ne']
  rw [hkc, ← neg_smul]
  simp only [smul_smul]
  congr 1
  dsimp only [H', θ, r]
  field_simp [hr.ne']

/-- **Third Newton identity**: the pointwise bound on `A`. -/
theorem trkA1_A_norm_bound {φ : Pos → ℝ} (hφ : trkA1_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    ∀ x : Pos, ‖trkA1_A φ a x‖ ≤ if ‖x‖ ≤ a then (‖x‖ ^ 2)⁻¹ else 0 := by
  intro x
  by_cases h0 : x = 0
  · subst h0
    have hρ := trkA1_phi2_radialDensity hφ ha
    have hA0 : trkA1_A φ a 0 = 0 := by
      unfold trkA1_A trkA1_Ka
      rw [trkA1_convK_zero hρ.radial]
      simp [kC]
    rw [hA0]
    have hnorm0 : (0 : Pos) = 0 := rfl
    have hle : ‖(0 : Pos)‖ ≤ a := by simpa using ha.le
    rw [if_pos hle]
    simp
  · have hρ := trkA1_phi2_radialDensity hφ ha
    have hθ0 : 0 ≤ trkA1_theta (trkA1_phi2 φ a) ‖x‖ :=
      trkA1_theta_nonneg hρ (norm_nonneg x)
    have hθ1 : trkA1_theta (trkA1_phi2 φ a) ‖x‖ ≤ 1 :=
      trkA1_theta_le_one hρ (norm_nonneg x)
    have hA := trkA1_A_eq_smul hφ ha h0
    rw [hA]
    have hkcn : ‖kC x‖ = (‖x‖ ^ 2)⁻¹ := by
      unfold kC
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ (‖x‖ ^ 3)⁻¹)]
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr h0
      field_simp [hxpos.ne']
    rw [norm_smul, Real.norm_eq_abs, hkcn]
    have h1θ : |1 - trkA1_theta (trkA1_phi2 φ a) ‖x‖| = 1 - trkA1_theta (trkA1_phi2 φ a) ‖x‖ :=
      abs_of_nonneg (by linarith)
    rw [h1θ]
    by_cases hle : ‖x‖ ≤ a
    · rw [if_pos hle]
      exact mul_le_of_le_one_left (by positivity) (by linarith)
    · rw [if_neg hle]
      have hlt : a < ‖x‖ := lt_of_not_ge hle
      have hk := trkA1_convK_eq_kC_of_le hρ hlt.le
      have hA0 : trkA1_A φ a x = 0 := by
        unfold trkA1_A trkA1_Ka
        rw [hk, sub_self]
      rw [hA] at hA0
      have hkne : kC x ≠ 0 := by
        unfold kC
        intro hzero
        have hn : (‖x‖ ^ 3)⁻¹ ≠ 0 :=
          inv_ne_zero (pow_ne_zero 3 (norm_pos_iff.mpr h0).ne')
        rcases smul_eq_zero.mp hzero with hs | hx0
        · exact hn hs
        · exact h0 hx0
      have hcoef : 1 - trkA1_theta (trkA1_phi2 φ a) ‖x‖ = 0 :=
        (smul_eq_zero.mp hA0).resolve_right hkne
      rw [hcoef]
      simp

end VPFPChaos.Tracking.A1
