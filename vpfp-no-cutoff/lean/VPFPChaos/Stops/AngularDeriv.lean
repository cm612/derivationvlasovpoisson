module

public import VPFPChaos.Stops.AngularProfile

/-!
# Derivative estimates for the incoming test function (`VPFP-rev1.tex` L627-690)

This file: the exact cancellation `eq:cancel` for the Gaussian factor `F = (d²/Θ) e^{-q/Θ}`
on the region `s > 2r^γ` (where `S = s`), via explicit one-variable derivatives.
-/

@[expose] public section

namespace VPFPChaos

open Real

section Cancel

variable {d σ : ℝ}

/-- The Gaussian factor as a function of `Θ` and `q`: `g(θ,q) = (d²/θ) e^{-q/θ}`. -/
lemma hasDerivAt_theta_gauss (d q : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    HasDerivAt (fun θ' : ℝ => d ^ 2 / θ' * Real.exp (-q / θ'))
      (d ^ 2 / θ * Real.exp (-q / θ) * (q / θ - 1) / θ) θ := by
  have h1 : HasDerivAt (fun θ' : ℝ => d ^ 2 / θ') (-(d ^ 2) / θ ^ 2) θ := by
    have := (hasDerivAt_const θ (d ^ 2)).div (hasDerivAt_id θ) hθ
    exact this.congr_deriv (by simp)
  have h2 : HasDerivAt (fun θ' : ℝ => -q / θ') (q / θ ^ 2) θ := by
    have := (hasDerivAt_const θ (-q)).div (hasDerivAt_id θ) hθ
    exact this.congr_deriv (by simp)
  have h3 : HasDerivAt (fun θ' : ℝ => Real.exp (-q / θ')) (Real.exp (-q / θ) * (q / θ ^ 2)) θ :=
    h2.exp
  have h4 := h1.mul h3
  convert h4 using 1
  field_simp
  ring

/-- The `r`-derivative of `F = (d²/Θ) e^{-q/Θ}` at fixed `s`, when `S = s` near `r`. -/
lemma hasDerivAt_angF_r {r s q : ℝ} (hσ : 0 < σ) (hd : d ≠ 0) (hr : 0 < r) (hs : 2 * r ^ angGamma < s) :
    HasDerivAt (fun x => angF d σ x s q)
      (angF d σ r s q * (q - angTheta d σ r s) / (angTheta d σ r s) ^ 2 * (8 * σ * r ^ 2 / s)) r := by
  have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hs
  have hpos : ∀ᶠ x in nhds r, 0 < x := Ioi_mem_nhds hr
  have hc : ContinuousAt (fun x : ℝ => 2 * x ^ angGamma) r :=
    continuousAt_const.mul (Real.continuousAt_rpow_const r angGamma (Or.inl hr.ne'))
  have hlt : ∀ᶠ x in nhds r, 2 * x ^ angGamma < s :=
    hc.eventually_lt continuousAt_const hs
  have hΘeq : (fun x => angTheta d σ x s) =ᶠ[nhds r] (fun x => d ^ 2 + 8 * σ * x ^ 3 / (3 * s)) := by
    filter_upwards [hpos, hlt] with x hx1 hx2
    unfold angTheta
    rw [angS_eq_self hx1 hx2.le]
  have hT : HasDerivAt (fun x : ℝ => d ^ 2 + 8 * σ * x ^ 3 / (3 * s)) (8 * σ * r ^ 2 / s) r := by
    have h := (((hasDerivAt_pow 3 r).const_mul (8 * σ)).div_const (3 * s)).const_add (d ^ 2)
    exact h.congr_deriv (by field_simp; ring)
  have hΘ : HasDerivAt (fun x => angTheta d σ x s) (8 * σ * r ^ 2 / s) r :=
    hT.congr_of_eventuallyEq hΘeq
  have hθne : angTheta d σ r s ≠ 0 := (angTheta_pos hr hσ.le hd (s := s)).ne'
  have hg := hasDerivAt_theta_gauss d q hθne
  have hcomp := HasDerivAt.comp r hg hΘ
  convert hcomp using 1
  · rfl
  · unfold angF
    generalize angTheta d σ r s = Θ at hθne ⊢
    field_simp

/-- The `q`-derivative `∂_q F = -F/Θ` of the Gaussian factor. -/
lemma hasDerivAt_angF_q (d σ r s q : ℝ) (hθ : angTheta d σ r s ≠ 0) :
    HasDerivAt (fun y => angF d σ r s y) (-(angF d σ r s q) / angTheta d σ r s) q := by
  have h1 : HasDerivAt (fun y : ℝ => -y / angTheta d σ r s) (-1 / angTheta d σ r s) q := by
    have := ((hasDerivAt_id q).neg).div_const (angTheta d σ r s)
    exact this.congr_deriv (by simp)
  have h2 := (h1.exp).const_mul (d ^ 2 / angTheta d σ r s)
  convert h2 using 1
  · rfl
  · unfold angF
    field_simp

/-- The second `q`-derivative `∂_qq F = F/Θ²`. -/
lemma hasDerivAt_angF_qq (d σ r s q : ℝ) (hθ : angTheta d σ r s ≠ 0) :
    HasDerivAt (fun y => -(angF d σ r s y) / angTheta d σ r s)
      (angF d σ r s q / (angTheta d σ r s) ^ 2) q := by
  have h := ((hasDerivAt_angF_q d σ r s q hθ).neg).div_const (angTheta d σ r s)
  exact h.congr_deriv (by field_simp)

/-- **Cancellation `eq:cancel`.** On `s > 2r^γ` (where `S = s`), the Gaussian factor satisfies
`-s ∂_r F + 8σ r² (∂_q F + q ∂_qq F) = 0`. -/
lemma cancel_angF (d σ r s q : ℝ) (hσ : 0 < σ) (hd : d ≠ 0) (hr : 0 < r)
    (hs : 2 * r ^ angGamma < s) :
    -s * (angF d σ r s q * (q - angTheta d σ r s) / (angTheta d σ r s) ^ 2 * (8 * σ * r ^ 2 / s))
      + 8 * σ * r ^ 2 * (-(angF d σ r s q) / angTheta d σ r s
          + q * (angF d σ r s q / (angTheta d σ r s) ^ 2)) = 0 := by
  have hs0 : s ≠ 0 := (lt_of_le_of_lt (by positivity) hs).ne'
  have hθne : angTheta d σ r s ≠ 0 := (angTheta_pos hr hσ.le hd (s := s)).ne'
  field_simp
  ring

end Cancel

end VPFPChaos
