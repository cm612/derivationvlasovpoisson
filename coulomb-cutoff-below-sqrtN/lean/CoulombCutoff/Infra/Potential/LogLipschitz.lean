module

public import CoulombCutoff.Infra.Potential.SupBound

/-!
# Log-Lipschitz modulus of `K ∗ ρ`

Infrastructure I3, node A.I3.3 (PLAN §3). Realises "the usual modulus `C r (1 + |log r|)` of the
field" (rev4 L279-295), `r = |x - y|`; serves the Osgood uniqueness A.I1.6 and the Hölder
continuity of the characteristics (A.I4.1, A.I4.5).
Lean form: one universal constant `C₁` (the constant is absolute: split the integral at `2r` and
at `2`, plus the sup bound for `r > 1`), valid for all `x, y`.

Proof: for `r ≤ 1` the integrand `ρ(z) (K(x - z) - K(y - z))` is bounded on `|x - z| < 2r` by
`|K(x - z)| + |K(y - z)|` (integral `≲ r`), and on `|x - z| ≥ 2r` by `8 |ω| r |x - z|⁻³`, whose
integral over the shell `2r ≤ |x - z| < 2` is `4π log(1/r)` and which is `≤ 8|ω| r` beyond; for
`r > 1` the sup bound A.I3.2 suffices. `C₁ = 40π`.

Main declarations: `kernelConv_logLipschitz`; auxiliary `norm_coulombKernel_sub_le`,
`integrable_shell`, `integral_shell`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Metric

/-- Kernel difference away from the singularity: if `2 ‖a - b‖ ≤ ‖a‖`, `a ≠ 0`, then
`‖K(a) - K(b)‖ ≤ 8 |ω| ‖a - b‖ / ‖a‖³`. -/
lemma norm_coulombKernel_sub_le (ω : ℝ) {a b : Pos} (ha : a ≠ 0) (hab : 2 * ‖a - b‖ ≤ ‖a‖) :
    ‖coulombKernel ω a - coulombKernel ω b‖ ≤ 8 * |ω| * ‖a - b‖ * (‖a‖ ^ 3)⁻¹ := by
  set α := ‖a‖ with hα
  set β := ‖b‖ with hβ
  set d := ‖a - b‖ with hd
  have hα0 : 0 < α := norm_pos_iff.mpr ha
  have hd0 : 0 ≤ d := norm_nonneg _
  have hab' : |α - β| ≤ d := abs_norm_sub_norm_le a b
  have hβ1 : α ≤ 2 * β := by linarith [(abs_le.mp hab').2]
  have hβ0 : 0 < β := by linarith
  set u := (α ^ 3)⁻¹ with hu
  set w := (β ^ 3)⁻¹ with hw
  have hu0 : 0 < u := by positivity
  have hw0 : 0 < w := by positivity
  have hwβ : w * β ^ 3 = 1 := inv_mul_cancel₀ (by positivity)
  have e : coulombKernel ω a - coulombKernel ω b = ω • (u • (a - b) + (u - w) • b) := by
    simp only [coulombKernel, ← hα, ← hβ, ← hu, ← hw]
    rw [smul_sub, sub_smul, smul_add, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
    abel
  have h1 : u - w = u * w * (β ^ 3 - α ^ 3) := by
    rw [hu, hw]; field_simp
  have h2 : |β ^ 3 - α ^ 3| ≤ 7 * d * β ^ 2 := by
    have : β ^ 3 - α ^ 3 = (β - α) * (β ^ 2 + α * β + α ^ 2) := by ring
    rw [this, abs_mul, abs_of_pos (by positivity : 0 < β ^ 2 + α * β + α ^ 2), abs_sub_comm]
    have h3 : β ^ 2 + α * β + α ^ 2 ≤ 7 * β ^ 2 := by nlinarith
    calc |α - β| * (β ^ 2 + α * β + α ^ 2) ≤ d * (7 * β ^ 2) :=
          mul_le_mul hab' h3 (by positivity) hd0
      _ = _ := by ring
  have h4 : |u - w| * β ≤ 7 * d * u := by
    rw [h1, abs_mul, abs_of_pos (by positivity : 0 < u * w)]
    calc u * w * |β ^ 3 - α ^ 3| * β ≤ u * w * (7 * d * β ^ 2) * β := by gcongr
      _ = 7 * d * u * (w * β ^ 3) := by ring
      _ = 7 * d * u := by rw [hwβ, mul_one]
  rw [e, norm_smul, Real.norm_eq_abs]
  have h5 : ‖u • (a - b) + (u - w) • b‖ ≤ u * d + |u - w| * β := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hu0]
  calc |ω| * ‖u • (a - b) + (u - w) • b‖ ≤ |ω| * (u * d + 7 * d * u) :=
        mul_le_mul_of_nonneg_left (h5.trans (by linarith)) (abs_nonneg _)
    _ = 8 * |ω| * d * u := by ring

/-- Radial profile of the shell weight: on `(0, ∞)`, `t² · 1_{[a,b)}(t) t⁻³ = 1_{[a,b)}(t) t⁻¹`. -/
lemma shell_radial_eq {a b t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    t ^ (Module.finrank ℝ Pos - 1) • (Set.Ico a b).indicator (fun s : ℝ => (s ^ 3)⁻¹) t =
      (Set.Ico a b).indicator (fun s : ℝ => s⁻¹) t := by
  have ht0 : (0 : ℝ) < t := ht
  rw [finrank_euclideanSpace_fin, smul_eq_mul]
  by_cases h : t ∈ Set.Ico a b
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    field_simp
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]

/-- The shell weight `u ↦ 1_{a ≤ |u| < b} |u|⁻³` is integrable on `ℝ³` (`0 < a`). -/
lemma integrable_shell {a b : ℝ} (ha : 0 < a) :
    Integrable (fun u : Pos => (Set.Ico a b).indicator (fun t : ℝ => (t ^ 3)⁻¹) ‖u‖) := by
  rw [integrable_fun_norm_addHaar (volume : Measure Pos)]
  have h1 : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Icc a b) :=
    (continuousOn_inv₀.mono fun t (ht : t ∈ Set.Icc a b) =>
      (ha.trans_le ht.1).ne').integrableOn_Icc
  have h2 : Integrable ((Set.Ico a b).indicator (fun t : ℝ => t⁻¹)) :=
    (integrable_indicator_iff measurableSet_Ico).mpr (h1.mono_set Set.Ico_subset_Icc_self)
  exact (h2.integrableOn).congr_fun (fun t ht => (shell_radial_eq ht).symm) measurableSet_Ioi

/-- `∫_{a ≤ |u| < b} |u|⁻³ du = 4π log(b/a)` on `ℝ³` (`0 < a ≤ b`). -/
lemma integral_shell {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u : Pos, (Set.Ico a b).indicator (fun t : ℝ => (t ^ 3)⁻¹) ‖u‖ =
      4 * Real.pi * Real.log (b / a) := by
  rw [integral_fun_norm_addHaar (volume : Measure Pos)]
  have h1 : ∫ t in Set.Ioi (0 : ℝ), t ^ (Module.finrank ℝ Pos - 1) •
      (Set.Ico a b).indicator (fun s : ℝ => (s ^ 3)⁻¹) t = Real.log (b / a) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => shell_radial_eq ht),
      integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
      Set.inter_eq_left.mpr (fun t (ht : t ∈ Set.Ico a b) => ha.trans_le ht.1),
      integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]
  have h4 : (volume : Measure Pos).real (ball 0 1) = 4 * Real.pi / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity)]
    ring
  rw [h1, h4, finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- Pointwise majorant for the log-Lipschitz estimate (`0 < r = ‖x - y‖`): near part
(`‖x - z‖ < 2r`), middle shell (`2r ≤ ‖x - z‖ < 2`) and far part (`‖x - z‖ ≥ 2`). -/
lemma norm_kernelConv_integrand_sub_le (ω : ℝ) {ρ : Pos → ℝ} {R : ℝ} (hR : ∀ x, |ρ x| ≤ R)
    {x y : Pos} (hr : 0 < ‖x - y‖) (z : Pos) :
    ‖ρ z • coulombKernel ω (x - z) - ρ z • coulombKernel ω (y - z)‖ ≤
      R * (‖coulombKernel ω (x - z)‖ * (ball x (2 * ‖x - y‖)).indicator 1 z) +
      R * (‖coulombKernel ω (y - z)‖ * (ball y (3 * ‖x - y‖)).indicator 1 z) +
      R * (8 * |ω| * ‖x - y‖) *
        (Set.Ico (2 * ‖x - y‖) 2).indicator (fun t : ℝ => (t ^ 3)⁻¹) ‖x - z‖ +
      8 * |ω| * ‖x - y‖ * |ρ z| := by
  set r := ‖x - y‖ with hr_def
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR z)
  have hρ := hR z
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  have i1 : 0 ≤ R * (‖coulombKernel ω (x - z)‖ * (ball x (2 * r)).indicator 1 z) :=
    mul_nonneg hR0 (mul_nonneg (norm_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
  have i2 : 0 ≤ R * (‖coulombKernel ω (y - z)‖ * (ball y (3 * r)).indicator 1 z) :=
    mul_nonneg hR0 (mul_nonneg (norm_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
  have i3 : 0 ≤ R * (8 * |ω| * r) *
      (Set.Ico (2 * r) 2).indicator (fun t : ℝ => (t ^ 3)⁻¹) ‖x - z‖ :=
    mul_nonneg (by positivity) (Set.indicator_nonneg (fun t ht => by
      have : 0 ≤ t := (by positivity : (0:ℝ) ≤ 2 * r).trans ht.1
      positivity) _)
  have i4 : 0 ≤ 8 * |ω| * r * |ρ z| := by positivity
  have hdiff : (x - z) - (y - z) = x - y := by abel
  by_cases h1 : ‖x - z‖ < 2 * r
  · have hx : z ∈ ball x (2 * r) := by simpa [dist_eq_norm, norm_sub_rev] using h1
    have hy : z ∈ ball y (3 * r) := by
      rw [mem_ball, dist_eq_norm]
      calc ‖z - y‖ ≤ ‖z - x‖ + ‖x - y‖ := norm_sub_le_norm_sub_add_norm_sub z x y
        _ < 2 * r + r := by rw [norm_sub_rev]; linarith
        _ = 3 * r := by ring
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
    simp only [Pi.one_apply, mul_one]
    have := norm_sub_le (coulombKernel ω (x - z)) (coulombKernel ω (y - z))
    nlinarith [abs_nonneg (ρ z), norm_nonneg (coulombKernel ω (x - z)),
      norm_nonneg (coulombKernel ω (y - z))]
  · push Not at h1
    have hne : x - z ≠ 0 := by
      intro h; rw [h, norm_zero] at h1; linarith
    have hK := norm_coulombKernel_sub_le ω hne (by rw [hdiff]; exact h1)
    rw [hdiff] at hK
    have hn0 : 0 < ‖x - z‖ := norm_pos_iff.mpr hne
    by_cases h2 : ‖x - z‖ < 2
    · have hm : ‖x - z‖ ∈ Set.Ico (2 * r) 2 := ⟨h1, h2⟩
      rw [Set.indicator_of_mem hm]
      have : |ρ z| * ‖coulombKernel ω (x - z) - coulombKernel ω (y - z)‖ ≤
          R * (8 * |ω| * r) * (‖x - z‖ ^ 3)⁻¹ := by
        calc _ ≤ R * (8 * |ω| * r * (‖x - z‖ ^ 3)⁻¹) :=
              mul_le_mul hρ hK (norm_nonneg _) hR0
          _ = _ := by ring
      linarith
    · push Not at h2
      have hinv : (‖x - z‖ ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
      have : |ρ z| * ‖coulombKernel ω (x - z) - coulombKernel ω (y - z)‖ ≤
          8 * |ω| * r * |ρ z| := by
        calc _ ≤ |ρ z| * (8 * |ω| * r * 1) :=
              mul_le_mul_of_nonneg_left (hK.trans (mul_le_mul_of_nonneg_left hinv
                (by positivity))) (abs_nonneg _)
          _ = _ := by ring
      linarith

/-- A.I3.3 (I3 log-Lipschitz): there is an absolute `C₁` with
`‖K∗ρ(x) - K∗ρ(y)‖ ≤ C₁ |ω| (‖ρ‖∞ + ‖ρ‖₁) r (1 + |log r|)`, `r = ‖x - y‖`. -/
theorem kernelConv_logLipschitz :
    ∃ C₁ : ℝ, ∀ (ω : ℝ) (ρ : Pos → ℝ) (R : ℝ), Integrable ρ → (∀ x, |ρ x| ≤ R) →
      ∀ x y : Pos, ‖kernelConv ω ρ x - kernelConv ω ρ y‖ ≤
        C₁ * |ω| * (R + ∫ z, |ρ z|) * ‖x - y‖ * (1 + |Real.log ‖x - y‖|) := by
  refine ⟨40 * Real.pi, fun ω ρ R hint hR x y => ?_⟩
  set I := ∫ z, |ρ z| with hI
  set r := ‖x - y‖ with hr_def
  set L := |Real.log r| with hL
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0)
  have hI0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  have hL0 : 0 ≤ L := abs_nonneg _
  have hω : 0 ≤ |ω| := abs_nonneg _
  have hpi := Real.pi_pos
  rcases (norm_nonneg (x - y)).eq_or_lt with h0 | hr0
  · have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp h0.symm)
    subst hxy
    rw [sub_self, norm_zero]
    have : 0 ≤ r := norm_nonneg _
    positivity
  by_cases hr1 : r ≤ 1
  · have hix := integrable_kernelConv_integrand ω hint hR x
    have hiy := integrable_kernelConv_integrand ω hint hR y
    have h2r : 0 < 2 * r := by positivity
    have h3r : 0 < 3 * r := by positivity
    have hg1 := (aux_near_int ω h2r x).const_mul R
    have hg2 := (aux_near_int ω h3r y).const_mul R
    have hg3 := ((integrable_shell (b := 2) h2r).comp_sub_left x).const_mul (R * (8 * |ω| * r))
    have hg4 := hint.abs.const_mul (8 * |ω| * r)
    have hsh : ∫ z, (Set.Ico (2 * r) 2).indicator (fun t : ℝ => (t ^ 3)⁻¹) ‖x - z‖ =
        4 * Real.pi * (-Real.log r) := by
      rw [integral_sub_left_eq_self (fun u => (Set.Ico (2 * r) 2).indicator
        (fun t : ℝ => (t ^ 3)⁻¹) ‖u‖) (volume : Measure Pos) x,
        integral_shell h2r (by linarith), show (2 : ℝ) / (2 * r) = r⁻¹ by field_simp,
        Real.log_inv]
    have hlogr : -Real.log r = L := by
      rw [hL, abs_of_nonpos (Real.log_nonpos hr0.le hr1)]
    calc ‖kernelConv ω ρ x - kernelConv ω ρ y‖
        = ‖∫ z, (ρ z • coulombKernel ω (x - z) - ρ z • coulombKernel ω (y - z))‖ := by
          rw [kernelConv, kernelConv, integral_sub hix hiy]
      _ ≤ ∫ z, ‖ρ z • coulombKernel ω (x - z) - ρ z • coulombKernel ω (y - z)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ z, (R * (‖coulombKernel ω (x - z)‖ * (ball x (2 * r)).indicator 1 z) +
          R * (‖coulombKernel ω (y - z)‖ * (ball y (3 * r)).indicator 1 z) +
          R * (8 * |ω| * r) *
            (Set.Ico (2 * r) 2).indicator (fun t : ℝ => (t ^ 3)⁻¹) ‖x - z‖ +
          8 * |ω| * r * |ρ z|) :=
          integral_mono (hix.sub hiy).norm (((hg1.fun_add hg2).fun_add hg3).fun_add hg4)
            (norm_kernelConv_integrand_sub_le ω hR hr0)
      _ = R * (4 * Real.pi * |ω| * (2 * r)) + R * (4 * Real.pi * |ω| * (3 * r)) +
          R * (8 * |ω| * r) * (4 * Real.pi * L) + 8 * |ω| * r * I := by
          rw [integral_add ((hg1.fun_add hg2).fun_add hg3) hg4, integral_add (hg1.fun_add hg2) hg3,
            integral_add hg1 hg2, integral_const_mul, integral_const_mul, integral_const_mul,
            integral_const_mul, aux_near_integral ω h2r x, aux_near_integral ω h3r y, hsh, hlogr]
      _ ≤ 40 * Real.pi * |ω| * (R + I) * r * (1 + L) := by
          have h8 : (8 : ℝ) ≤ 40 * Real.pi := by nlinarith [Real.two_le_pi]
          have hrω : 0 ≤ |ω| * r := by positivity
          have e1 : R * (4 * Real.pi * |ω| * (2 * r)) + R * (4 * Real.pi * |ω| * (3 * r)) +
              R * (8 * |ω| * r) * (4 * Real.pi * L) + 8 * |ω| * r * I =
              (|ω| * r) * (20 * Real.pi * R + 32 * Real.pi * R * L + 8 * I) := by ring
          have e2 : 40 * Real.pi * |ω| * (R + I) * r * (1 + L) =
              (|ω| * r) * (40 * Real.pi * R + 40 * Real.pi * R * L + 40 * Real.pi * I +
                40 * Real.pi * I * L) := by ring
          rw [e1, e2]
          refine mul_le_mul_of_nonneg_left ?_ hrω
          nlinarith [mul_nonneg hR0 hL0, mul_nonneg hI0 hL0, mul_nonneg hpi.le hR0,
            mul_nonneg (mul_nonneg hpi.le hR0) hL0, mul_nonneg (mul_nonneg hpi.le hI0) hL0]
  · push Not at hr1
    have h1 : 1 ≤ r * (1 + L) := by nlinarith
    calc ‖kernelConv ω ρ x - kernelConv ω ρ y‖
        ≤ ‖kernelConv ω ρ x‖ + ‖kernelConv ω ρ y‖ := norm_sub_le _ _
      _ ≤ |ω| * (4 * Real.pi * R + I) + |ω| * (4 * Real.pi * R + I) :=
          add_le_add (norm_kernelConv_le_one ω hint hR x) (norm_kernelConv_le_one ω hint hR y)
      _ ≤ 40 * Real.pi * |ω| * (R + I) * 1 := by
          have h8 : (2 : ℝ) ≤ 40 * Real.pi := by nlinarith [Real.two_le_pi]
          nlinarith [mul_nonneg hω hR0, mul_nonneg hω hI0,
            mul_nonneg (mul_nonneg hω hR0) hpi.le, mul_nonneg (mul_nonneg hω hI0) hpi.le]
      _ ≤ 40 * Real.pi * |ω| * (R + I) * (r * (1 + L)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 40 * Real.pi * |ω| * (R + I) * r * (1 + L) := by ring

end CoulombCutoff
