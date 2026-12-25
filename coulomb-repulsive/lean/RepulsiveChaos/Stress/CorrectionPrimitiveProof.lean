module
public import RepulsiveChaos.Stress.Setting
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Proof helpers for `correction_primitive_facts` (D5): the radial primitive of the correction.

`stressTheta r = smoothSwitch (2r-1)` is the Mathlib smooth transition `Real.smoothTransition (2r-1)`.
The primitive `ℓ (A θ(r) - r^{2-σ}/(2-σ))` on `r ≤ 1` and `ℓ/r` on `r > 1` (with `A = 1+1/(2-σ)`)
is `C¹` on `(0,∞)`: both pieces have value `ℓ` and derivative `-ℓ` at `r = 1`. -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology

theorem stressTheta_eq (r : ℝ) : stressTheta r = Real.smoothTransition (2 * r - 1) := by
  unfold stressTheta
  exact smoothSwitch_eq_smoothTransition _

theorem stressTheta_contDiff : ContDiff ℝ (⊤ : ℕ∞) stressTheta := by
  have h : stressTheta = fun r => Real.smoothTransition (2 * r - 1) := funext stressTheta_eq
  rw [h]
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

theorem stressTheta_one_of_one_le {r : ℝ} (h : 1 ≤ r) : stressTheta r = 1 := by
  rw [stressTheta_eq]
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem stressTheta_zero_of_le {r : ℝ} (h : r ≤ 1 / 2) : stressTheta r = 0 := by
  rw [stressTheta_eq]
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem stressTheta_nonneg (r : ℝ) : 0 ≤ stressTheta r := by
  rw [stressTheta_eq]
  exact Real.smoothTransition.nonneg _

theorem stressTheta_le_one (r : ℝ) : stressTheta r ≤ 1 := by
  rw [stressTheta_eq]
  exact Real.smoothTransition.le_one _

theorem deriv_stressTheta_of_one_lt {r : ℝ} (h : 1 < r) : deriv stressTheta r = 0 := by
  have hev : stressTheta =ᶠ[𝓝 r] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds h] with x hx
    exact stressTheta_one_of_one_le (le_of_lt hx)
  rw [hev.deriv_eq]
  simp

theorem deriv_stressTheta_one : deriv stressTheta 1 = 0 := by
  have hc : Continuous (deriv stressTheta) := stressTheta_contDiff.continuous_deriv (by simp)
  have h1 : Tendsto (deriv stressTheta) (𝓝[>] (1 : ℝ)) (𝓝 (deriv stressTheta 1)) :=
    (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (deriv stressTheta) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (deriv_stressTheta_of_one_lt hx).symm
  exact tendsto_nhds_unique h1 h2

theorem rpow_neg_two_eq {r : ℝ} (hr : 0 < r) : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_two]

theorem rpow_one_sub_sigma_mul {σ : ℝ} {r : ℝ} (hr : 0 < r) :
    r ^ (2 - σ) = r * r ^ (1 - σ) := by
  rw [show (2 : ℝ) - σ = (1 - σ) + 1 by ring, Real.rpow_add hr, Real.rpow_one]
  ring

/-- The primitive `ℓ (c₀ θ(r) - G(r))` on `r ≤ 1` and `ℓ/r` on `r > 1`, for any `g` with primitive `G`,
`g = r^(-2)` on `[1,∞)` and `c₀ = 1 + G(1)`. -/
theorem primG_hasDerivAt {g G : ℝ → ℝ} {c₀ ℓ : ℝ} (hG : ∀ r : ℝ, 0 < r → HasDerivAt G (g r) r)
    (hout : ∀ r : ℝ, 1 ≤ r → g r = r ^ (-2 : ℝ)) (hc₀ : c₀ = 1 + G 1) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r : ℝ => ℓ * (if r ≤ 1 then c₀ * stressTheta r - G r else r⁻¹))
      (ℓ * (c₀ * deriv stressTheta r - g r)) r := by
  have hθ : ∀ x : ℝ, HasDerivAt stressTheta (deriv stressTheta x) x := fun x =>
    ((stressTheta_contDiff.differentiable (by simp)) x).hasDerivAt
  have hL : ∀ x : ℝ, 0 < x → HasDerivAt (fun r : ℝ => ℓ * (c₀ * stressTheta r - G r))
      (ℓ * (c₀ * deriv stressTheta x - g x)) x := fun x hx =>
    (((hθ x).const_mul c₀).sub (hG x hx)).const_mul ℓ
  rcases lt_trichotomy r 1 with h | h | h
  · have hev : (fun r : ℝ => ℓ * (if r ≤ 1 then c₀ * stressTheta r - G r else r⁻¹))
        =ᶠ[𝓝 r] (fun r : ℝ => ℓ * (c₀ * stressTheta r - G r)) := by
      filter_upwards [Iio_mem_nhds h] with x hx
      rw [if_pos (le_of_lt hx)]
    exact (hL r hr).congr_of_eventuallyEq hev
  · subst h
    have hg1 : g 1 = 1 := by rw [hout 1 le_rfl, Real.one_rpow]
    have hd : ℓ * (c₀ * deriv stressTheta 1 - g 1) = -ℓ := by
      rw [deriv_stressTheta_one, hg1]; ring
    have hv : c₀ * stressTheta 1 - G 1 = 1 := by
      rw [stressTheta_one_of_one_le (le_refl (1 : ℝ)), hc₀]; ring
    have hL1 : HasDerivWithinAt (fun r : ℝ => ℓ * (c₀ * stressTheta r - G r))
        (-ℓ) (Iic 1) 1 := by
      rw [← hd]; exact (hL 1 one_pos).hasDerivWithinAt
    have hL1' : HasDerivWithinAt (fun r : ℝ => ℓ * (if r ≤ 1 then c₀ * stressTheta r - G r else r⁻¹))
        (-ℓ) (Iic 1) 1 := by
      refine hL1.congr (fun x hx => ?_) ?_
      · rw [if_pos (show x ≤ 1 from hx)]
      · rw [if_pos (le_refl (1 : ℝ))]
    have hR1 : HasDerivWithinAt (fun r : ℝ => ℓ * r⁻¹) (-ℓ) (Ici 1) 1 := by
      have h' := ((hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).const_mul ℓ).hasDerivWithinAt
        (s := Ici 1)
      convert h' using 1
      norm_num
    have hR1' : HasDerivWithinAt (fun r : ℝ => ℓ * (if r ≤ 1 then c₀ * stressTheta r - G r else r⁻¹))
        (-ℓ) (Ici 1) 1 := by
      refine hR1.congr (fun x hx => ?_) ?_
      · rcases eq_or_lt_of_le (show (1 : ℝ) ≤ x from hx) with hx1 | hx1
        · subst hx1
          rw [if_pos (le_refl (1 : ℝ)), hv, inv_one]
        · rw [if_neg (not_le.2 hx1)]
      · rw [if_pos (le_refl (1 : ℝ)), hv, inv_one]
    have hboth := hL1'.union hR1'
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hboth
    rw [← hd] at hboth
    exact hboth
  · have hR := (hasDerivAt_inv hr.ne').const_mul ℓ
    have hev : (fun r : ℝ => ℓ * (if r ≤ 1 then c₀ * stressTheta r - G r else r⁻¹))
        =ᶠ[𝓝 r] (fun r : ℝ => ℓ * r⁻¹) := by
      filter_upwards [Ioi_mem_nhds h] with x hx
      rw [if_neg (not_le.2 hx)]
    have hv : ℓ * (c₀ * deriv stressTheta r - g r) = ℓ * -(r ^ 2)⁻¹ := by
      rw [deriv_stressTheta_of_one_lt h, hout r h.le, rpow_neg_two_eq hr]; ring
    rw [hv]
    exact hR.congr_of_eventuallyEq hev

/-- Continuity of the derivative of the primitive on `(0,∞)`. -/
theorem primDeriv_continuousOn {g : ℝ → ℝ} {c₀ ℓ : ℝ} (hg : ContinuousOn g (Ioi 0)) :
    ContinuousOn (fun r : ℝ => ℓ * (c₀ * deriv stressTheta r - g r)) (Ioi 0) := by
  have hθ' : Continuous (deriv stressTheta) := stressTheta_contDiff.continuous_deriv (by simp)
  exact continuousOn_const.mul ((continuous_const.mul hθ').continuousOn.sub hg)

end RepulsiveChaos
