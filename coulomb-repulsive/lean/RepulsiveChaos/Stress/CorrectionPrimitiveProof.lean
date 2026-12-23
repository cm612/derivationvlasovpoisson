module
public import RepulsiveChaos.Stress.Setting
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Proof helpers for `correction_primitive_facts` (D5): the radial primitive of the correction.

`stressTheta r = smoothSwitch (2r-1)` is the Mathlib smooth transition `Real.smoothTransition (2r-1)`.
The primitive `ℓ (A θ(r) - r^{2-σ}/(2-σ))` on `r ≤ 1` and `ℓ/r` on `r > 1` (with `A = 1+1/(2-σ)`)
is `C¹` on `(0,∞)`: both pieces have value `ℓ` and derivative `-ℓ` at `r = 1`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology

/-- The project step function is Mathlib's smooth transition. -/
theorem smoothSwitch_eq_smoothTransition (r : ℝ) : smoothSwitch r = Real.smoothTransition r := by
  unfold smoothSwitch
  by_cases h0 : r ≤ 0
  · rw [if_pos h0, Real.smoothTransition.zero_of_nonpos h0]
  · rw [if_neg h0]
    by_cases h1 : 1 ≤ r
    · rw [if_pos h1, Real.smoothTransition.one_of_one_le h1]
    · rw [if_neg h1]
      have hr : 0 < r := lt_of_not_ge h0
      have h1r : 0 < 1 - r := by linarith [not_le.1 h1]
      unfold Real.smoothTransition expNegInvGlue
      rw [if_neg h0, if_neg (not_le.2 h1r)]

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

/-- Derivative of the piece `ℓ (A θ - r^{2-σ}/(2-σ))`. -/
theorem primL_hasDerivAt {σ : ℝ} (hσ1 : σ < 1) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r : ℝ => (1 + 1 / (2 - σ)) * stressTheta r - r ^ (2 - σ) / (2 - σ))
      ((1 + 1 / (2 - σ)) * deriv stressTheta r - r ^ (1 - σ)) r := by
  have hσ2 : (2 - σ) ≠ 0 := (by linarith : (0:ℝ) < 2 - σ).ne'
  have hθ : HasDerivAt stressTheta (deriv stressTheta r) r :=
    ((stressTheta_contDiff.differentiable (by simp)) r).hasDerivAt
  have h1 := hθ.const_mul (1 + 1 / (2 - σ))
  have hpow : HasDerivAt (fun r : ℝ => r ^ (2 - σ)) ((2 - σ) * r ^ ((2 - σ) - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hexp : (2 - σ) - 1 = 1 - σ := by ring
  rw [hexp] at hpow
  have h2 := (hpow.div_const (2 - σ))
  have h3 := h1.sub h2
  convert h3 using 1
  field_simp

/-- The primitive `ℓ (A θ - r^{2-σ}/(2-σ))` on `r ≤ 1` and `ℓ/r` on `r > 1`. -/
theorem primG_hasDerivAt {σ ℓ : ℝ} (hσ1 : σ < 1) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r : ℝ => ℓ * (if r ≤ 1 then (1 + 1 / (2 - σ)) * stressTheta r - r ^ (2 - σ) / (2 - σ)
        else r⁻¹))
      (ℓ * (if r ≤ 1 then (1 + 1 / (2 - σ)) * deriv stressTheta r - r ^ (1 - σ) else -(r ^ 2)⁻¹)) r := by
  rcases lt_trichotomy r 1 with h | h | h
  · have hL := (primL_hasDerivAt hσ1 hr).const_mul ℓ
    have hev : (fun r : ℝ => ℓ * (if r ≤ 1 then (1 + 1 / (2 - σ)) * stressTheta r - r ^ (2 - σ) / (2 - σ)
        else r⁻¹)) =ᶠ[𝓝 r] (fun r : ℝ => ℓ * ((1 + 1 / (2 - σ)) * stressTheta r - r ^ (2 - σ) / (2 - σ))) := by
      filter_upwards [Iio_mem_nhds h] with x hx
      rw [if_pos (le_of_lt hx)]
    rw [if_pos h.le]
    exact hL.congr_of_eventuallyEq hev
  · subst h
    have hσ2 : (2 - σ) ≠ 0 := (by linarith : (0:ℝ) < 2 - σ).ne'
    have hd : ℓ * ((1 + 1 / (2 - σ)) * deriv stressTheta 1 - (1:ℝ) ^ (1 - σ)) = -ℓ := by
      rw [deriv_stressTheta_one, Real.one_rpow]
      ring
    have hL1 : HasDerivWithinAt (fun r : ℝ => ℓ * ((1 + 1 / (2 - σ)) * stressTheta r - r ^ (2 - σ) / (2 - σ)))
        (ℓ * ((1 + 1 / (2 - σ)) * deriv stressTheta 1 - (1:ℝ) ^ (1 - σ))) (Iic 1) 1 :=
      ((primL_hasDerivAt hσ1 one_pos).const_mul ℓ).hasDerivWithinAt
    have hL1' : HasDerivWithinAt (fun r : ℝ => ℓ * (if r ≤ 1 then (1 + 1 / (2 - σ)) * stressTheta r - r ^ (2 - σ) / (2 - σ)
        else r⁻¹)) (-ℓ) (Iic 1) 1 := by
      rw [← hd]
      refine hL1.congr (fun x hx => ?_) ?_
      · rw [if_pos (show x ≤ 1 from hx)]
      · rw [if_pos (le_refl (1:ℝ))]
    have hR1 : HasDerivWithinAt (fun r : ℝ => ℓ * r⁻¹) (-ℓ) (Ici 1) 1 := by
      have h' := ((hasDerivAt_inv (one_ne_zero : (1:ℝ) ≠ 0)).const_mul ℓ).hasDerivWithinAt (s := Ici 1)
      convert h' using 1
      norm_num
    have hR1' : HasDerivWithinAt (fun r : ℝ => ℓ * (if r ≤ 1 then (1 + 1 / (2 - σ)) * stressTheta r - r ^ (2 - σ) / (2 - σ)
        else r⁻¹)) (-ℓ) (Ici 1) 1 := by
      refine hR1.congr (fun x hx => ?_) ?_
      · rcases eq_or_lt_of_le (show (1:ℝ) ≤ x from hx) with hx1 | hx1
        · subst hx1
          rw [if_pos (le_refl (1:ℝ))]
          have hLone : (1 + 1 / (2 - σ)) * stressTheta 1 - (1:ℝ) ^ (2 - σ) / (2 - σ) = 1 := by
            rw [stressTheta_one_of_one_le (le_refl (1:ℝ)), Real.one_rpow]
            ring
          rw [hLone, inv_one]
        · rw [if_neg (not_le.2 hx1)]
      · rw [if_pos (le_refl (1:ℝ))]
        have hLone : (1 + 1 / (2 - σ)) * stressTheta 1 - (1:ℝ) ^ (2 - σ) / (2 - σ) = 1 := by
          rw [stressTheta_one_of_one_le (le_refl (1:ℝ)), Real.one_rpow]
          ring
        rw [hLone, inv_one]
    have hboth := hL1'.union hR1'
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hboth
    rw [if_pos (le_refl (1:ℝ)), hd]
    exact hboth
  · have hR := (hasDerivAt_inv hr.ne').const_mul ℓ
    have hev : (fun r : ℝ => ℓ * (if r ≤ 1 then (1 + 1 / (2 - σ)) * stressTheta r - r ^ (2 - σ) / (2 - σ)
        else r⁻¹)) =ᶠ[𝓝 r] (fun r : ℝ => ℓ * r⁻¹) := by
      filter_upwards [Ioi_mem_nhds h] with x hx
      rw [if_neg (not_le.2 hx)]
    rw [if_neg (not_le.2 h)]
    exact hR.congr_of_eventuallyEq hev

theorem dimForce_eq_of_le {p : StressParams} (hσ1 : p.sigma < 1) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) :
    dimForce p r = p.lam * r ^ (1 - p.sigma) := by
  unfold dimForce
  rw [min_eq_left]
  exact Real.rpow_le_rpow_of_exponent_ge hr0 hr (by linarith)

theorem dimForce_eq_of_one_le {p : StressParams} (hσ1 : p.sigma < 1) {r : ℝ} (hr : 1 ≤ r) :
    dimForce p r = p.lam * r ^ (-2 : ℝ) := by
  unfold dimForce
  rw [min_eq_right]
  exact Real.rpow_le_rpow_of_exponent_le hr (by linarith)

theorem dimForce_continuousOn (p : StressParams) : ContinuousOn (dimForce p) (Ioi 0) := by
  unfold dimForce
  have h1 : ContinuousOn (fun r : ℝ => r ^ (1 - p.sigma)) (Ioi 0) :=
    continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt hx))
  have h2 : ContinuousOn (fun r : ℝ => r ^ (-2 : ℝ)) (Ioi 0) :=
    continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt hx))
  exact continuousOn_const.mul ((continuous_fst.min continuous_snd).comp_continuousOn (h1.prodMk h2))

/-- Pointwise bound of the primitive's piece `A θ - r^{2-σ}/(2-σ)` for `0 < r ≤ 1`. -/
theorem primX_bound {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) :
    |(1 + 1 / (2 - σ)) * stressTheta r - r ^ (2 - σ) / (2 - σ)| ≤ 12 * r ^ (2 - σ) := by
  have hq : 0 < r ^ (2 - σ) := Real.rpow_pos_of_pos hr0 _
  have h2σ : 1 ≤ 2 - σ := by linarith
  have hinv : 1 / (2 - σ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact h2σ
  have hdiv_nonneg : 0 ≤ r ^ (2 - σ) / (2 - σ) := div_nonneg hq.le (by linarith)
  have hdiv_le : r ^ (2 - σ) / (2 - σ) ≤ r ^ (2 - σ) := div_le_self hq.le h2σ
  rcases le_or_gt r (1 / 2) with hh | hh
  · rw [stressTheta_zero_of_le hh, mul_zero, zero_sub, abs_neg, abs_of_nonneg hdiv_nonneg]
    linarith
  · have hq14 : 1 / 4 ≤ r ^ (2 - σ) := by
      have hA : (1 / 2 : ℝ) ^ (2 - σ) ≤ r ^ (2 - σ) :=
        Real.rpow_le_rpow (by norm_num) hh.le (by linarith)
      have hB : (1 / 2 : ℝ) ^ (2:ℝ) ≤ (1 / 2 : ℝ) ^ (2 - σ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      have h14 : (1 / 2 : ℝ) ^ (2:ℝ) = 1 / 4 := by norm_num
      linarith
    have hθ0 := stressTheta_nonneg r
    have hθ1 := stressTheta_le_one r
    have hAθ : |(1 + 1 / (2 - σ)) * stressTheta r| ≤ 2 := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) hθ0)]
      nlinarith
    calc |(1 + 1 / (2 - σ)) * stressTheta r - r ^ (2 - σ) / (2 - σ)|
        ≤ |(1 + 1 / (2 - σ)) * stressTheta r| + |r ^ (2 - σ) / (2 - σ)| := abs_sub _ _
      _ ≤ 2 + r ^ (2 - σ) := by
          rw [abs_of_nonneg hdiv_nonneg]
          linarith
      _ ≤ 12 * r ^ (2 - σ) := by linarith

theorem rpow_neg_two_eq {r : ℝ} (hr : 0 < r) : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_two]

theorem rpow_one_sub_sigma_mul {σ : ℝ} {r : ℝ} (hr : 0 < r) :
    r ^ (2 - σ) = r * r ^ (1 - σ) := by
  rw [show (2 : ℝ) - σ = (1 - σ) + 1 by ring, Real.rpow_add hr, Real.rpow_one]
  ring

/-- Continuity of the derivative of the primitive on `(0,∞)`. -/
theorem primDeriv_continuousOn {σ ℓ : ℝ} (hσ1 : σ < 1) :
    ContinuousOn (fun r : ℝ => ℓ * (if r ≤ 1 then (1 + 1 / (2 - σ)) * deriv stressTheta r - r ^ (1 - σ)
        else -(r ^ 2)⁻¹)) (Ioi 0) := by
  have hθ' : Continuous (deriv stressTheta) := stressTheta_contDiff.continuous_deriv (by simp)
  have hf1 : ContinuousOn (fun r : ℝ => (1 + 1 / (2 - σ)) * deriv stressTheta r - r ^ (1 - σ)) (Ioi 0) :=
    (continuous_const.mul hθ').continuousOn.sub
      (continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt hx)))
  have hg1 : ContinuousOn (fun r : ℝ => -(r ^ 2)⁻¹) (Ioi 0) := by
    apply ContinuousOn.neg
    apply ContinuousOn.inv₀ (continuousOn_pow 2)
    intro x hx
    exact pow_ne_zero 2 (hx : (0 : ℝ) < x).ne'
  have hpt : ∀ a ∈ Ioi (0 : ℝ) ∩ frontier {r : ℝ | r ≤ 1},
      (fun r : ℝ => (1 + 1 / (2 - σ)) * deriv stressTheta r - r ^ (1 - σ)) a = (fun r : ℝ => -(r ^ 2)⁻¹) a := by
    intro a ha
    have ha1 : a = 1 :=
      (frontier_le_subset_eq (f := id) (g := fun _ : ℝ => (1 : ℝ)) continuous_id continuous_const) ha.2
    subst ha1
    show (1 + 1 / (2 - σ)) * deriv stressTheta 1 - (1 : ℝ) ^ (1 - σ) = -((1 : ℝ) ^ 2)⁻¹
    rw [deriv_stressTheta_one, Real.one_rpow]
    norm_num
  have hif := ContinuousOn.if (s := Ioi (0 : ℝ)) (p := fun r : ℝ => r ≤ 1)
    (f := fun r : ℝ => (1 + 1 / (2 - σ)) * deriv stressTheta r - r ^ (1 - σ))
    (g := fun r : ℝ => -(r ^ 2)⁻¹) hpt (hf1.mono inter_subset_left) (hg1.mono inter_subset_left)
  exact continuousOn_const.mul hif

end RepulsiveChaos
