module

public import ChaosF.Setting.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-! Helpers for `shell_derivative_majorant` (Part F, Level 1, 1.9a). Frozen statement: `ChaosF/Level1/Shells.lean`. -/

open MeasureTheory Set Metric
open scoped ENNReal

namespace ChaosF.Proofs

/-- Scaled integral of a power of the norm over a ball in `Pos`:
`∫_{B_R} ‖x‖^{-α} ≤ c R^{3-α}` with `c` independent of `R`. -/
lemma ball_rpow_le {α : ℝ} (_h0 : 0 < α) (h3 : α < 3) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ R : ℝ, 0 < R →
      ∫⁻ x in ball (0 : Pos) R, ENNReal.ofReal (‖x‖ ^ (-α)) ≤ ENNReal.ofReal (c * R ^ (3 - α)) := by
  set f : Pos → ℝ := fun x => ‖x‖ ^ (-α) with hf
  have hfm : Measurable f := by
    rw [hf]; exact (measurable_norm).pow_const _
  have hint : ∀ R : ℝ, 0 < R → IntegrableOn f (ball (0 : Pos) R) := by
    intro R _
    refine integrableOn_ball_of_norm_le_rpow (by simp) (C := 1) (α := α) (by simpa using h3) ?_
      hfm.aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [hf, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hf0 : ∀ x : Pos, 0 ≤ f x := fun x => Real.rpow_nonneg (norm_nonneg _) _
  set φ : Pos → ℝ := (ball (0 : Pos) 1).indicator f with hφ
  refine ⟨∫ x, φ x, integral_nonneg fun x => indicator_nonneg (fun x _ => hf0 x) x, fun R hR => ?_⟩
  have hnn : 0 ≤ᵐ[volume.restrict (ball (0 : Pos) R)] f := ae_of_all _ fun x => hf0 x
  rw [← ofReal_integral_eq_lintegral_ofReal (hint R hR) hnn]
  apply ENNReal.ofReal_le_ofReal
  rw [← integral_indicator (measurableSet_ball (x := (0 : Pos)) (ε := R))]
  set ψ : Pos → ℝ := (ball (0 : Pos) R).indicator f with hψ
  -- scaling identity
  have key : ∀ u : Pos, ψ (R • u) = R ^ (-α) * φ u := by
    intro u
    by_cases hu : ‖u‖ < 1
    · have hRu : R • u ∈ ball (0 : Pos) R := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hR.le]
        nlinarith [norm_nonneg u]
      have hu1 : u ∈ ball (0 : Pos) 1 := by rwa [mem_ball_zero_iff]
      rw [hψ, hφ, indicator_of_mem hRu, indicator_of_mem hu1, hf]
      simp only
      rw [norm_smul, Real.norm_of_nonneg hR.le, Real.mul_rpow hR.le (norm_nonneg u)]
    · have hRu : R • u ∉ ball (0 : Pos) R := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hR.le]
        intro h
        exact hu (by nlinarith)
      have hu1 : u ∉ ball (0 : Pos) 1 := by rwa [mem_ball_zero_iff]
      rw [hψ, hφ, indicator_of_notMem hRu, indicator_of_notMem hu1, mul_zero]
  have hfin : Module.finrank ℝ Pos = 3 := finrank_euclideanSpace_fin
  have hscale := Measure.integral_comp_smul (μ := volume) ψ R
  simp only [key, integral_const_mul, smul_eq_mul] at hscale
  have hR3 : (0 : ℝ) < R ^ (Module.finrank ℝ Pos) := pow_pos hR _
  rw [abs_of_pos (inv_pos.2 hR3)] at hscale
  have hpow : R ^ (Module.finrank ℝ Pos) * R ^ (-α) = R ^ (3 - α) := by
    rw [hfin, ← Real.rpow_natCast, ← Real.rpow_add hR, sub_eq_add_neg]
    norm_num
  have h2 : ∫ x, ψ x = R ^ (Module.finrank ℝ Pos) * (R ^ (-α) * ∫ x, φ x) := by
    rw [hscale, ← mul_assoc, mul_inv_cancel₀ hR3.ne', one_mul]
  rw [h2, ← hpow]
  apply le_of_eq
  ring

/-- `t ^ σ ≤ 1 + t ^ (σ + 1)` for `t ≥ 0` and `σ ≥ 0`. -/
lemma rpow_le_one_add {t σ : ℝ} (ht : 0 ≤ t) (hσ : 0 ≤ σ) : t ^ σ ≤ 1 + t ^ (σ + 1) := by
  have h2 : 0 ≤ t ^ (σ + 1) := Real.rpow_nonneg ht _
  rcases le_total t 1 with h | h
  · have h1 : t ^ σ ≤ 1 := Real.rpow_le_one ht h hσ
    linarith
  · have h1 : t ^ σ ≤ t ^ (σ + 1) := Real.rpow_le_rpow_of_exponent_le h (by linarith)
    linarith

/-- A bound valid off a point extends to everywhere, for a continuous function. -/
lemma bound_everywhere {G : Type*} [NormedAddCommGroup G] {g : Pos → G} {M : ℝ}
    (hc : Continuous g) (h : ∀ x, x ≠ 0 → ‖g x‖ ≤ M) (x : Pos) : ‖g x‖ ≤ M := by
  have hcl : IsClosed {y : Pos | ‖g y‖ ≤ M} := isClosed_le hc.norm continuous_const
  have hd : Dense ({(0 : Pos)}ᶜ : Set Pos) := dense_compl_singleton 0
  have hsub : ({(0 : Pos)}ᶜ : Set Pos) ⊆ {y : Pos | ‖g y‖ ≤ M} := fun y hy => h y hy
  have hcs := hcl.closure_subset_iff.2 hsub
  rw [hd.closure_eq] at hcs
  exact hcs (mem_univ x)

/-- Mean value estimate for `fderiv D` on a closed ball avoiding `0`. -/
lemma lip_on_closedBall {D : Pos → Pos} (hD : ContDiffOn ℝ 2 D {x | x ≠ 0}) {x y : Pos}
    (hx : x ≠ 0) {M : ℝ}
    (hbd : ∀ ζ ∈ closedBall x (‖x‖ / 2), ‖fderiv ℝ (fderiv ℝ D) ζ‖ ≤ M)
    (hy : ‖y - x‖ ≤ ‖x‖ / 2) : ‖fderiv ℝ D y - fderiv ℝ D x‖ ≤ M * ‖y - x‖ := by
  have hopen : IsOpen {ζ : Pos | ζ ≠ 0} := isOpen_ne
  have hF : ContDiffOn ℝ 1 (fderiv ℝ D) {ζ : Pos | ζ ≠ 0} :=
    hD.fderiv_of_isOpen hopen (by norm_num)
  have hdiff : ∀ ζ ∈ closedBall x (‖x‖ / 2), DifferentiableAt ℝ (fderiv ℝ D) ζ := by
    intro ζ hζ
    have hζ0 : ζ ≠ 0 := by
      intro h
      rw [mem_closedBall, dist_eq_norm, h, zero_sub, norm_neg] at hζ
      have := norm_pos_iff.2 hx
      linarith
    exact (hF.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hζ0)
  have hymem : y ∈ closedBall x (‖x‖ / 2) := by
    rw [mem_closedBall, dist_eq_norm]; exact hy
  have hxmem : x ∈ closedBall x (‖x‖ / 2) := mem_closedBall_self (by positivity)
  exact Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbd (convex_closedBall _ _) hxmem hymem

/-- Global mean value estimate for `fderiv D` for a `C²` map. -/
lemma lip_global {D : Pos → Pos} (hD : ContDiff ℝ 2 D) {M : ℝ}
    (hbd : ∀ ζ, ‖fderiv ℝ (fderiv ℝ D) ζ‖ ≤ M) (x y : Pos) :
    ‖fderiv ℝ D y - fderiv ℝ D x‖ ≤ M * ‖y - x‖ := by
  have hF : ContDiff ℝ 1 (fderiv ℝ D) := hD.fderiv_right (by norm_num)
  have hdiff : ∀ ζ ∈ (univ : Set Pos), DifferentiableAt ℝ (fderiv ℝ D) ζ :=
    fun ζ _ => (hF.differentiable (by norm_num)) ζ
  exact Convex.norm_image_sub_le_of_norm_fderiv_le hdiff (fun ζ _ => hbd ζ) convex_univ
    (mem_univ x) (mem_univ y)

/-- Direct bound for a derivative value at a point with `‖w‖ < 2 l < 2 z`. -/
lemma small_point_bound {σ a z l r nF : ℝ} (hσ0 : 0 ≤ σ) (ha0 : 0 ≤ a) (hz : 0 < z)
    (hl : 0 < l) (hlz : l ≤ z) (hr : 0 < r) (hrl : r < 2 * l)
    (hnF : nF ≤ a * (1 + (z / r) ^ σ)) :
    nF ≤ l / z * (8 * a * (1 + (z / r) ^ (σ + 1))) := by
  have ht0 : 0 ≤ z / r := div_nonneg hz.le hr.le
  have hu0 : 0 ≤ (z / r) ^ (σ + 1) := Real.rpow_nonneg ht0 _
  have hp1 : (z / r) ^ σ ≤ 1 + (z / r) ^ (σ + 1) := rpow_le_one_add ht0 hσ0
  have hu : (z / r) ^ (σ + 1) = (z / r) ^ σ * (z / r) :=
    Real.rpow_add_one (div_pos hz hr).ne' σ
  have hpz : (z / r) ^ σ * z = (z / r) ^ (σ + 1) * r := by
    rw [hu]; field_simp
  rw [div_mul_eq_mul_div, le_div_iff₀ hz]
  set p := (z / r) ^ σ with hp
  set u := (z / r) ^ (σ + 1) with hu'
  rcases le_total (2 * l) z with h2l | h2l
  · have hr_le : r ≤ z := by linarith
    have hp_ge : 1 ≤ p := Real.one_le_rpow ((one_le_div hr).2 hr_le) hσ0
    have e1 : nF * z ≤ a * (1 + p) * z := mul_le_mul_of_nonneg_right hnF hz.le
    have e2 : a * (1 + p) * z ≤ 2 * a * (p * z) := by
      have h : a ≤ a * p := le_mul_of_one_le_right ha0 hp_ge
      calc a * (1 + p) * z = (a + a * p) * z := by ring
        _ ≤ (2 * a * p) * z := by apply mul_le_mul_of_nonneg_right _ hz.le; linarith
        _ = 2 * a * (p * z) := by ring
    have e3 : 2 * a * (p * z) = 2 * a * (u * r) := by rw [hpz]
    have e4 : 2 * a * (u * r) ≤ 2 * a * (u * (2 * l)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrl.le hu0) (by linarith)
    have e5 : 2 * a * (u * (2 * l)) ≤ l * (8 * a * (1 + u)) := by
      nlinarith [mul_nonneg (mul_nonneg ha0 hl.le) hu0, mul_nonneg ha0 hl.le]
    linarith
  · have e1 : nF * z ≤ a * (1 + p) * z := mul_le_mul_of_nonneg_right hnF hz.le
    have e2 : a * (1 + p) ≤ 2 * a * (1 + u) := by
      have h : a * (1 + p) ≤ a * (2 + u) := mul_le_mul_of_nonneg_left (by linarith) ha0
      nlinarith [mul_nonneg ha0 hu0]
    have e3 : a * (1 + p) * z ≤ 2 * a * (1 + u) * z := mul_le_mul_of_nonneg_right e2 hz.le
    have e4 : 2 * a * (1 + u) * z ≤ 2 * a * (1 + u) * (2 * l) :=
      mul_le_mul_of_nonneg_left (by linarith) (by nlinarith [mul_nonneg ha0 hu0])
    have e5 : 2 * a * (1 + u) * (2 * l) ≤ l * (8 * a * (1 + u)) := by
      nlinarith [mul_nonneg (mul_nonneg hl.le ha0) (by linarith : (0:ℝ) ≤ 1 + u)]
    linarith

/-- Comparison of the powers `(z/s)^(σ+1)` and `(z/r)^(σ+1)` when `s ≥ r/2`. -/
lemma rpow_far_bound {σ z r s : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hz : 0 ≤ z) (hr : 0 < r)
    (hs : r / 2 ≤ s) (hs0 : 0 < s) : (z / s) ^ (σ + 1) ≤ 4 * (z / r) ^ (σ + 1) := by
  have h1 : z / s ≤ 2 * (z / r) := by
    rw [div_le_iff₀ hs0]
    calc z = 2 * (z / r) * (r / 2) := by field_simp
      _ ≤ 2 * (z / r) * s := mul_le_mul_of_nonneg_left hs (by positivity)
  have h2 : (z / s) ^ (σ + 1) ≤ (2 * (z / r)) ^ (σ + 1) :=
    Real.rpow_le_rpow (div_nonneg hz hs0.le) h1 (by linarith)
  have h3 : (2 * (z / r)) ^ (σ + 1) = (2 : ℝ) ^ (σ + 1) * (z / r) ^ (σ + 1) :=
    Real.mul_rpow (by norm_num) (div_nonneg hz hr.le)
  have h4 : (2 : ℝ) ^ (σ + 1) ≤ 4 := by
    calc (2 : ℝ) ^ (σ + 1) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 := by norm_num
  have h5 : 0 ≤ (z / r) ^ (σ + 1) := Real.rpow_nonneg (div_nonneg hz hr.le) _
  calc (z / s) ^ (σ + 1) ≤ (2 * (z / r)) ^ (σ + 1) := h2
    _ = (2 : ℝ) ^ (σ + 1) * (z / r) ^ (σ + 1) := h3
    _ ≤ 4 * (z / r) ^ (σ + 1) := mul_le_mul_of_nonneg_right h4 h5


/-- Pointwise derivative bound in the form used below (`ξ ∈ [0,1]`). -/
lemma deriv_bound_u {σ a z ξ r F : ℝ} (hσ0 : 0 ≤ σ) (ha0 : 0 ≤ a) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hz : 0 ≤ z) (hr : 0 < r) (hF : F ≤ a * (1 + ξ * (z / r) ^ σ)) :
    F ≤ 2 * a * (1 + ξ * (z / r) ^ (σ + 1)) := by
  have ht0 : 0 ≤ z / r := div_nonneg hz hr.le
  have hu0 : 0 ≤ (z / r) ^ (σ + 1) := Real.rpow_nonneg ht0 _
  have hp : (z / r) ^ σ ≤ 1 + (z / r) ^ (σ + 1) := rpow_le_one_add ht0 hσ0
  have h1 : a * (1 + ξ * (z / r) ^ σ) ≤ a * (1 + ξ * (1 + (z / r) ^ (σ + 1))) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul_of_nonneg_left hp hξ0]) ha0
  have h2 : a * (1 + ξ * (1 + (z / r) ^ (σ + 1))) ≤ 2 * a * (1 + ξ * (z / r) ^ (σ + 1)) := by
    nlinarith [mul_nonneg ha0 (sub_nonneg.2 hξ1), mul_nonneg (mul_nonneg ha0 hξ0) hu0]
  linarith

/-- The majorant: a bump of height `8a(1+ξ(z/‖x‖)^(σ+1))` on `B(0,3z)`, plus a point mass at `0`
absorbing the value of the derivative at the origin. -/
noncomputable def shellG (σ a z l ξ F0 : ℝ) (x : Pos) : ℝ :=
  (ball (0 : Pos) (3 * z)).indicator (fun x => 8 * a * (1 + ξ * (z / ‖x‖) ^ (σ + 1))) x +
    ({(0 : Pos)} : Set Pos).indicator (fun _ => F0 / min 1 (l / z)) x

lemma shellG_nonneg {σ a z l ξ F0 : ℝ} (hσ0 : 0 ≤ σ) (ha0 : 0 ≤ a) (hξ0 : 0 ≤ ξ)
    (hF0 : 0 ≤ F0) (hz : 0 < z) (hl : 0 ≤ l) (x : Pos) : 0 ≤ shellG σ a z l ξ F0 x := by
  unfold shellG
  refine add_nonneg (indicator_nonneg (fun y _ => ?_) x) (indicator_nonneg (fun y _ => ?_) x)
  · exact mul_nonneg (mul_nonneg (by norm_num) ha0)
      (by linarith [mul_nonneg hξ0 (Real.rpow_nonneg (div_nonneg hz.le (norm_nonneg y)) (σ + 1))])
  · exact div_nonneg hF0 (le_min zero_le_one (div_nonneg hl hz.le))

lemma shellG_measurable {σ a z l ξ F0 : ℝ} : Measurable (shellG σ a z l ξ F0) := by
  unfold shellG
  have hf1 : Measurable (fun x : Pos => 8 * a * (1 + ξ * (z / ‖x‖) ^ (σ + 1))) :=
    (((((measurable_const.div measurable_norm).pow_const _).const_mul ξ).const_add 1).const_mul _)
  exact (hf1.indicator measurableSet_ball).add (measurable_const.indicator (measurableSet_singleton 0))

/-- Lipschitz bound at a point `x` far from the origin, with a constant depending on `‖x‖`. -/
lemma lip_far {σ z b : ℝ} {D : Pos → Pos} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hz : 0 < z) (hb0 : 0 ≤ b)
    (hD2 : ContDiffOn ℝ 2 D {x | x ≠ 0})
    (hF2 : ∀ x, x ≠ 0 → ‖fderiv ℝ (fderiv ℝ D) x‖ ≤ b * (1 + (z / ‖x‖) ^ (σ + 1)))
    {x y : Pos} (hx : x ≠ 0) (hy : ‖y - x‖ ≤ ‖x‖ / 2) :
    ‖fderiv ℝ D y - fderiv ℝ D x‖ ≤ b * (1 + 4 * (z / ‖x‖) ^ (σ + 1)) * ‖y - x‖ := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  apply lip_on_closedBall hD2 hx (M := b * (1 + 4 * (z / ‖x‖) ^ (σ + 1))) _ hy
  intro ζ hζ
  have hζn : ‖x‖ / 2 ≤ ‖ζ‖ := by
    have := norm_sub_norm_le x ζ
    rw [mem_closedBall, dist_eq_norm] at hζ
    have h2 : ‖x‖ - ‖ζ‖ ≤ ‖x - ζ‖ := by linarith [norm_sub_norm_le x ζ]
    rw [norm_sub_rev] at hζ
    linarith
  have hζ0 : ζ ≠ 0 := by
    intro h; rw [h, norm_zero] at hζn; linarith
  refine (hF2 ζ hζ0).trans ?_
  apply mul_le_mul_of_nonneg_left _ hb0
  have := rpow_far_bound hσ0 hσ1 hz.le hr hζn (lt_of_lt_of_le (by linarith) hζn)
  linarith

set_option maxHeartbeats 1000000 in
/-- Lipschitz estimate for the derivative, with the majorant `shellG`. -/
lemma shell_lip {σ a z l ξ b : ℝ} {D : Pos → Pos} (hσ : 0 < σ ∧ σ < 1) (hz : 0 < z) (hl : 0 ≤ l)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hab : b * z = a) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hξ01 : ξ = 0 ∨ ξ = 1) (hzD : ξ = 0 → ContDiff ℝ 2 D)
    (hsupp : ∀ x, 2 * z < ‖x‖ → D x = 0) (hD2 : ContDiffOn ℝ 2 D {x | x ≠ 0})
    (hF1 : ∀ x, x ≠ 0 → ‖fderiv ℝ D x‖ ≤ a * (1 + ξ * (z / ‖x‖) ^ σ))
    (hF2 : ∀ x, x ≠ 0 → ‖fderiv ℝ (fderiv ℝ D) x‖ ≤ b * (1 + ξ * (z / ‖x‖) ^ (σ + 1))) :
    ∀ x y, ‖x - y‖ ≤ l → ‖fderiv ℝ D x - fderiv ℝ D y‖ ≤
      min 1 (l / z) * (shellG σ a z l ξ ‖fderiv ℝ D 0‖ x + shellG σ a z l ξ ‖fderiv ℝ D 0‖ y) := by
  intro x y hxy
  have hσ0 : 0 ≤ σ := hσ.1.le
  have hF0 : 0 ≤ ‖fderiv ℝ D 0‖ := norm_nonneg _
  have hGnn : ∀ w, 0 ≤ shellG σ a z l ξ ‖fderiv ℝ D 0‖ w :=
    fun w => shellG_nonneg hσ0 ha0 hξ0 hF0 hz hl w
  have hG3 : ∀ w : Pos, ‖w‖ < 3 * z → 8 * a ≤ shellG σ a z l ξ ‖fderiv ℝ D 0‖ w := by
    intro w hw
    unfold shellG
    rw [indicator_of_mem (mem_ball_zero_iff.2 hw)]
    have h0 : 0 ≤ ({(0 : Pos)} : Set Pos).indicator
        (fun _ => ‖fderiv ℝ D 0‖ / min 1 (l / z)) w :=
      indicator_nonneg (fun _ _ => div_nonneg hF0 (le_min zero_le_one (div_nonneg hl hz.le))) w
    have h1 : 0 ≤ ξ * (z / ‖w‖) ^ (σ + 1) :=
      mul_nonneg hξ0 (Real.rpow_nonneg (div_nonneg hz.le (norm_nonneg _)) _)
    nlinarith [mul_nonneg ha0 h1]
  have hF3 : ∀ w : Pos, 2 * z < ‖w‖ → fderiv ℝ D w = 0 := by
    intro w hw
    have hev : D =ᶠ[nhds w] fun _ => (0 : Pos) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hw)
        (fun y hy => hsupp y hy)
    rw [hev.fderiv_eq]; simp
  rcases eq_or_lt_of_le hl with hl0 | hlpos
  · -- `l = 0`: then `x = y`
    have hxy0 : x = y := sub_eq_zero.1 (norm_le_zero_iff.1 (hxy.trans_eq hl0.symm))
    subst hxy0
    rw [sub_self, norm_zero]
    exact mul_nonneg (le_min zero_le_one (div_nonneg hl hz.le)) (add_nonneg (hGnn x) (hGnn x))
  have hl' : 0 ≤ l / z := div_nonneg hl hz.le
  rcases le_total z l with hzl | hlz
  · -- `z ≤ l`: the factor is `1`, and the derivative is dominated pointwise by `shellG`
    have hs1 : min 1 (l / z) = 1 := min_eq_left ((one_le_div hz).2 hzl)
    rw [hs1, one_mul]
    have hPG : ∀ w : Pos, ‖fderiv ℝ D w‖ ≤ shellG σ a z l ξ ‖fderiv ℝ D 0‖ w := by
      intro w
      by_cases hw0 : w = 0
      · subst hw0
        have hX : 0 ≤ (ball (0 : Pos) (3 * z)).indicator
            (fun x => 8 * a * (1 + ξ * (z / ‖x‖) ^ (σ + 1))) 0 :=
          indicator_nonneg (fun y _ => mul_nonneg (mul_nonneg (by norm_num) ha0)
            (by nlinarith [mul_nonneg hξ0 (Real.rpow_nonneg (div_nonneg hz.le (norm_nonneg y)) (σ + 1))]))
            0
        unfold shellG
        rw [indicator_of_mem (Set.mem_singleton (0 : Pos)), hs1, div_one]
        linarith
      · by_cases hw3 : ‖w‖ < 3 * z
        · have hG1w : shellG σ a z l ξ ‖fderiv ℝ D 0‖ w = 8 * a * (1 + ξ * (z / ‖w‖) ^ (σ + 1)) := by
            unfold shellG
            rw [indicator_of_mem (mem_ball_zero_iff.2 hw3), indicator_of_notMem (fun h => hw0 h),
              add_zero]
          rw [hG1w]
          have h := deriv_bound_u hσ0 ha0 hξ0 hξ1 hz.le (norm_pos_iff.2 hw0) (hF1 w hw0)
          have hpos : 0 ≤ a * (1 + ξ * (z / ‖w‖) ^ (σ + 1)) :=
            mul_nonneg ha0 (by nlinarith [mul_nonneg hξ0 (Real.rpow_nonneg
              (div_nonneg hz.le (norm_nonneg w)) (σ + 1))])
          linarith
        · rw [hF3 w (by linarith), norm_zero]
          exact hGnn w
    calc ‖fderiv ℝ D x - fderiv ℝ D y‖ ≤ ‖fderiv ℝ D x‖ + ‖fderiv ℝ D y‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (hPG x) (hPG y)
  · -- `l ≤ z`: the factor is `l / z`
    have hs : min 1 (l / z) = l / z := min_eq_right ((div_le_one hz).2 hlz)
    rw [hs]
    rcases hξ01 with hξ | hξ
    · -- `ξ = 0`: global Lipschitz bound for the second derivative
      subst hξ
      have hD := hzD rfl
      have hcont : Continuous (fderiv ℝ (fderiv ℝ D)) :=
        (hD.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
      have hbd : ∀ ζ, ‖fderiv ℝ (fderiv ℝ D) ζ‖ ≤ b := fun ζ =>
        bound_everywhere (G := Pos →L[ℝ] Pos →L[ℝ] Pos) (g := fderiv ℝ (fderiv ℝ D)) hcont
          (fun ζ' hζ' => by have h := hF2 ζ' hζ'; simp only [zero_mul, add_zero, mul_one] at h; exact h) ζ
      have hL : ‖fderiv ℝ D x - fderiv ℝ D y‖ ≤ b * l := by
        rw [norm_sub_rev]
        exact (lip_global hD hbd x y).trans
          (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hxy) hb0)
      have hbl : b * l = l / z * a := by rw [← hab]; field_simp
      by_cases hw : ‖x‖ < 3 * z ∨ ‖y‖ < 3 * z
      · have hG : 8 * a ≤ shellG σ a z l 0 ‖fderiv ℝ D 0‖ x + shellG σ a z l 0 ‖fderiv ℝ D 0‖ y := by
          rcases hw with h | h
          · linarith [hG3 x h, hGnn y]
          · linarith [hG3 y h, hGnn x]
        calc ‖fderiv ℝ D x - fderiv ℝ D y‖ ≤ b * l := hL
          _ = l / z * a := hbl
          _ ≤ l / z * (shellG σ a z l 0 ‖fderiv ℝ D 0‖ x + shellG σ a z l 0 ‖fderiv ℝ D 0‖ y) :=
            mul_le_mul_of_nonneg_left (by linarith) hl'
      · obtain ⟨h1, h2⟩ := not_or.1 hw
        rw [hF3 x (by linarith [not_lt.1 h1]), hF3 y (by linarith [not_lt.1 h2]), sub_zero, norm_zero]
        exact mul_nonneg hl' (add_nonneg (hGnn x) (hGnn y))
    · -- `ξ = 1`: the singular case
      subst hξ
      have hF1' : ∀ w : Pos, w ≠ 0 → ‖fderiv ℝ D w‖ ≤ a * (1 + (z / ‖w‖) ^ σ) :=
        fun w hw => by simpa using hF1 w hw
      have hF2' : ∀ w : Pos, w ≠ 0 → ‖fderiv ℝ (fderiv ℝ D) w‖ ≤ b * (1 + (z / ‖w‖) ^ (σ + 1)) :=
        fun w hw => by simpa using hF2 w hw
      -- small points, `‖w‖ < 2 l`
      have hsmall : ∀ w : Pos, ‖w‖ < 2 * l →
          ‖fderiv ℝ D w‖ ≤ l / z * shellG σ a z l 1 ‖fderiv ℝ D 0‖ w := by
        intro w hw
        by_cases hw0 : w = 0
        · subst hw0
          have hX : 0 ≤ (ball (0 : Pos) (3 * z)).indicator
              (fun x => 8 * a * (1 + 1 * (z / ‖x‖) ^ (σ + 1))) 0 :=
            indicator_nonneg (fun y _ => mul_nonneg (mul_nonneg (by norm_num) ha0)
              (by nlinarith [Real.rpow_nonneg (div_nonneg hz.le (norm_nonneg y)) (σ + 1)])) 0
          have hc : l / z * (‖fderiv ℝ D 0‖ / (l / z)) = ‖fderiv ℝ D 0‖ := by
            field_simp
          unfold shellG
          rw [indicator_of_mem (Set.mem_singleton (0 : Pos)), hs, mul_add, hc]
          linarith [mul_nonneg hl' hX]
        · have hw3 : ‖w‖ < 3 * z := by linarith
          have hG1w : shellG σ a z l 1 ‖fderiv ℝ D 0‖ w =
              8 * a * (1 + 1 * (z / ‖w‖) ^ (σ + 1)) := by
            unfold shellG
            rw [indicator_of_mem (mem_ball_zero_iff.2 hw3), indicator_of_notMem (fun h => hw0 h),
              add_zero]
          rw [hG1w, one_mul]
          exact small_point_bound hσ0 ha0 hz hlpos hlz (norm_pos_iff.2 hw0) hw (hF1' w hw0)
      -- far points, `2 l ≤ ‖x‖`
      have hfar : ∀ x y : Pos, 2 * l ≤ ‖x‖ → ‖x - y‖ ≤ l →
          ‖fderiv ℝ D x - fderiv ℝ D y‖ ≤ l / z * (shellG σ a z l 1 ‖fderiv ℝ D 0‖ x +
            shellG σ a z l 1 ‖fderiv ℝ D 0‖ y) := by
        intro x y hx hxy
        rw [norm_sub_rev (fderiv ℝ D x) (fderiv ℝ D y)]
        have hx0 : x ≠ 0 := by
          intro h; rw [h, norm_zero] at hx; linarith
        have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
        have hyx' : ‖y - x‖ = ‖x - y‖ := norm_sub_rev _ _
        have hyx : ‖y - x‖ ≤ ‖x‖ / 2 := by linarith
        have hLF := lip_far hσ0 hσ.2 hz hb0 hD2 hF2' hx0 hyx
        rw [hyx'] at hLF
        have hu0 : 0 ≤ (z / ‖x‖) ^ (σ + 1) := Real.rpow_nonneg (div_nonneg hz.le hxpos.le) _
        have e1 : b * (1 + 4 * (z / ‖x‖) ^ (σ + 1)) * ‖x - y‖ ≤
            b * (1 + 4 * (z / ‖x‖) ^ (σ + 1)) * l :=
          mul_le_mul_of_nonneg_left hxy (mul_nonneg hb0 (by linarith))
        have e2 : b * (1 + 4 * (z / ‖x‖) ^ (σ + 1)) * l =
            l / z * (a * (1 + 4 * (z / ‖x‖) ^ (σ + 1))) := by
          rw [← hab]; field_simp
        have hchain : ∀ S : ℝ, a * (1 + 4 * (z / ‖x‖) ^ (σ + 1)) ≤ S →
            ‖fderiv ℝ D y - fderiv ℝ D x‖ ≤ l / z * S := fun S hS => by
          have := mul_le_mul_of_nonneg_left hS hl'
          linarith
        by_cases hx3 : ‖x‖ < 3 * z
        · apply hchain
          have hG1x : shellG σ a z l 1 ‖fderiv ℝ D 0‖ x =
              8 * a * (1 + 1 * (z / ‖x‖) ^ (σ + 1)) := by
            unfold shellG
            rw [indicator_of_mem (mem_ball_zero_iff.2 hx3), indicator_of_notMem (fun h => hx0 h),
              add_zero]
          have hGy := hGnn y
          have hGx0 : 0 ≤ a * (1 + 1 * (z / ‖x‖) ^ (σ + 1)) := mul_nonneg ha0 (by linarith)
          rw [hG1x] at *
          nlinarith [hGy, hGx0, mul_nonneg ha0 hu0]
        · push_neg at hx3
          by_cases hy3 : ‖y‖ < 3 * z
          · apply hchain
            have hu1 : (z / ‖x‖) ^ (σ + 1) ≤ 1 :=
              Real.rpow_le_one (div_nonneg hz.le hxpos.le)
                ((div_le_one hxpos).2 (by linarith)) (by linarith)
            have hGy := hG3 y hy3
            have hGx := hGnn x
            nlinarith [mul_nonneg ha0 hu0]
          · push_neg at hy3
            rw [hF3 x (by linarith), hF3 y (by linarith), sub_zero, norm_zero]
            exact mul_nonneg hl' (add_nonneg (hGnn x) (hGnn y))
      rcases lt_or_ge ‖x‖ (2 * l) with hx2 | hx2
      · rcases lt_or_ge ‖y‖ (2 * l) with hy2 | hy2
        · calc ‖fderiv ℝ D x - fderiv ℝ D y‖ ≤ ‖fderiv ℝ D x‖ + ‖fderiv ℝ D y‖ := norm_sub_le _ _
            _ ≤ l / z * shellG σ a z l 1 ‖fderiv ℝ D 0‖ x + l / z * shellG σ a z l 1 ‖fderiv ℝ D 0‖ y :=
              add_le_add (hsmall x hx2) (hsmall y hy2)
            _ = _ := by ring
        · have h := hfar y x hy2 (by rw [norm_sub_rev]; exact hxy)
          rw [norm_sub_rev (fderiv ℝ D x) (fderiv ℝ D y)]
          exact h.trans (le_of_eq (by ring))
      · exact hfar x y hx2 hxy

/-- The integral of the majorant. -/
lemma shell_integral {σ a z l ξ F0 C₀ c K : ℝ} (hσ : 0 < σ ∧ σ < 1) (hz : 0 < z) (ha0 : 0 ≤ a)
    (hC₀ : 0 ≤ C₀) (hc0 : 0 ≤ c) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1) (ha3 : a * z ^ (3 : ℕ) = C₀)
    (hK : K = (volume (ball (0 : Pos) 1)).toReal)
    (hcint : ∀ R : ℝ, 0 < R →
      ∫⁻ x in ball (0 : Pos) R, ENNReal.ofReal (‖x‖ ^ (-(σ + 1))) ≤ ENNReal.ofReal (c * R ^ (3 - (σ + 1)))) :
    ∫⁻ x, ENNReal.ofReal (shellG σ a z l ξ F0 x) ≤ ENNReal.ofReal (216 * K * C₀ + 72 * c * C₀) := by
  obtain ⟨hσ0, hσ1⟩ := And.intro hσ.1.le hσ.2
  have hvol : ∀ r : ℝ, 0 ≤ r →
      volume (ball (0 : Pos) r) = ENNReal.ofReal (r ^ 3) * ENNReal.ofReal K := by
    intro r hr
    rw [Measure.addHaar_ball volume (0 : Pos) hr, hK, ENNReal.ofReal_toReal measure_ball_lt_top.ne,
      finrank_euclideanSpace_fin]
  have hae : ∀ᵐ x ∂(volume : Measure Pos), ENNReal.ofReal (shellG σ a z l ξ F0 x) ≤
      ENNReal.ofReal ((ball (0 : Pos) (3 * z)).indicator
        (fun x => 8 * a * (1 + ξ * (z / ‖x‖) ^ (σ + 1))) x) := by
    filter_upwards [(measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : Pos)))] with x hx
    have : shellG σ a z l ξ F0 x = (ball (0 : Pos) (3 * z)).indicator
        (fun x => 8 * a * (1 + ξ * (z / ‖x‖) ^ (σ + 1))) x := by
      unfold shellG
      rw [indicator_of_notMem hx, add_zero]
    rw [this]
  have hA : 0 ≤ 8 * a := by linarith
  have hK0 : 0 ≤ K := by rw [hK]; exact ENNReal.toReal_nonneg
  have hB : 0 ≤ 8 * a * ξ * z ^ (σ + 1) := by
    have := Real.rpow_nonneg hz.le (σ + 1)
    have : 0 ≤ 8 * a * ξ := mul_nonneg (mul_nonneg (by norm_num) ha0) hξ0
    positivity
  have hu_eq : ∀ x : Pos, (z / ‖x‖) ^ (σ + 1) = z ^ (σ + 1) * ‖x‖ ^ (-(σ + 1)) := by
    intro x
    rw [Real.div_rpow hz.le (norm_nonneg _), Real.rpow_neg (norm_nonneg _), div_eq_mul_inv]
  have hpt : ∀ x : Pos, ENNReal.ofReal ((ball (0 : Pos) (3 * z)).indicator
      (fun x => 8 * a * (1 + ξ * (z / ‖x‖) ^ (σ + 1))) x) ≤
      (ball (0 : Pos) (3 * z)).indicator
        (fun x => ENNReal.ofReal (8 * a) +
          ENNReal.ofReal (8 * a * ξ * z ^ (σ + 1)) * ENNReal.ofReal (‖x‖ ^ (-(σ + 1)))) x := by
    intro x
    by_cases hx : x ∈ ball (0 : Pos) (3 * z)
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      have e : 8 * a * (1 + ξ * (z / ‖x‖) ^ (σ + 1)) =
          8 * a + (8 * a * ξ * z ^ (σ + 1)) * ‖x‖ ^ (-(σ + 1)) := by
        rw [hu_eq]; ring
      rw [e, ENNReal.ofReal_add hA (mul_nonneg hB (Real.rpow_nonneg (norm_nonneg _) _)),
        ENNReal.ofReal_mul hB]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.ofReal_zero]
  have hsplit : ∫⁻ x, ENNReal.ofReal (shellG σ a z l ξ F0 x) ≤
      ∫⁻ x, (ball (0 : Pos) (3 * z)).indicator
        (fun x => ENNReal.ofReal (8 * a) +
          ENNReal.ofReal (8 * a * ξ * z ^ (σ + 1)) * ENNReal.ofReal (‖x‖ ^ (-(σ + 1)))) x :=
    (lintegral_mono_ae hae).trans (lintegral_mono hpt)
  have hint_ball : ∫⁻ x, (ball (0 : Pos) (3 * z)).indicator
        (fun x => ENNReal.ofReal (8 * a) +
          ENNReal.ofReal (8 * a * ξ * z ^ (σ + 1)) * ENNReal.ofReal (‖x‖ ^ (-(σ + 1)))) x =
      ENNReal.ofReal (8 * a) * volume (ball (0 : Pos) (3 * z)) +
        ENNReal.ofReal (8 * a * ξ * z ^ (σ + 1)) *
          ∫⁻ x in ball (0 : Pos) (3 * z), ENNReal.ofReal (‖x‖ ^ (-(σ + 1))) := by
    rw [lintegral_indicator measurableSet_ball, lintegral_add_left measurable_const,
      setLIntegral_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hcomp : ENNReal.ofReal (8 * a * ξ * z ^ (σ + 1)) *
      ∫⁻ x in ball (0 : Pos) (3 * z), ENNReal.ofReal (‖x‖ ^ (-(σ + 1))) ≤
      ENNReal.ofReal (72 * c * C₀) := by
    have hcz := hcint (3 * z) (by linarith)
    refine (by gcongr : ENNReal.ofReal (8 * a * ξ * z ^ (σ + 1)) *
      ∫⁻ x in ball (0 : Pos) (3 * z), ENNReal.ofReal (‖x‖ ^ (-(σ + 1))) ≤
      ENNReal.ofReal (8 * a * ξ * z ^ (σ + 1)) *
        ENNReal.ofReal (c * (3 * z) ^ (3 - (σ + 1)))).trans ?_
    rw [← ENNReal.ofReal_mul hB]
    apply ENNReal.ofReal_le_ofReal
    have hE : 3 - (σ + 1) ≤ 2 := by linarith
    have h3E : (3 : ℝ) ^ (3 - (σ + 1)) ≤ 9 := by
      calc (3 : ℝ) ^ (3 - (σ + 1)) ≤ (3 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hE
        _ = 9 := by norm_num [Real.rpow_two]
    have hzz : z ^ (σ + 1) * z ^ (3 - (σ + 1)) = z ^ (3 : ℕ) := by
      rw [← Real.rpow_add hz, show σ + 1 + (3 - (σ + 1)) = ((3 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    have hkey : 8 * a * ξ * z ^ (σ + 1) * (c * (3 * z) ^ (3 - (σ + 1))) =
        (8 * c * (3 : ℝ) ^ (3 - (σ + 1)) * ξ) * C₀ := by
      rw [Real.mul_rpow (by norm_num) hz.le, ← ha3, ← hzz]
      ring
    have hξ3 : (3 : ℝ) ^ (3 - (σ + 1)) * ξ ≤ 9 := by
      calc (3 : ℝ) ^ (3 - (σ + 1)) * ξ ≤ (3 : ℝ) ^ (3 - (σ + 1)) * 1 :=
            mul_le_mul_of_nonneg_left hξ1 (by positivity)
        _ ≤ 9 := by linarith
    rw [hkey]
    have h8 : 8 * c * (3 : ℝ) ^ (3 - (σ + 1)) * ξ * C₀ = 8 * c * C₀ * ((3 : ℝ) ^ (3 - (σ + 1)) * ξ) := by
      ring
    rw [h8]
    nlinarith [mul_nonneg hc0 hC₀]
  have hvb : volume (ball (0 : Pos) (3 * z)) = ENNReal.ofReal ((3 * z) ^ 3) * ENNReal.ofReal K :=
    hvol (3 * z) (by linarith)
  have hfirst : ENNReal.ofReal (8 * a) * volume (ball (0 : Pos) (3 * z)) =
      ENNReal.ofReal (216 * K * C₀) := by
    rw [hvb, ← mul_assoc, ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    linear_combination (216 * K) * ha3
  calc ∫⁻ x, ENNReal.ofReal (shellG σ a z l ξ F0 x)
      ≤ _ := hsplit
    _ = ENNReal.ofReal (8 * a) * volume (ball (0 : Pos) (3 * z)) +
        ENNReal.ofReal (8 * a * ξ * z ^ (σ + 1)) *
          ∫⁻ x in ball (0 : Pos) (3 * z), ENNReal.ofReal (‖x‖ ^ (-(σ + 1))) := hint_ball
    _ ≤ ENNReal.ofReal (216 * K * C₀) + ENNReal.ofReal (72 * c * C₀) :=
        add_le_add hfirst.le hcomp
    _ = ENNReal.ofReal (216 * K * C₀ + 72 * c * C₀) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm

theorem shell_derivative_majorant_proof (σ : ℝ) (hσ : 0 < σ ∧ σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (C₀ ε z l : ℝ), 0 ≤ C₀ → 0 < ε → ε ≤ z → 0 ≤ l → ∀ D : Pos → Pos,
      (∀ x, 2 * z < ‖x‖ → D x = 0) → ContDiffOn ℝ 2 D {x | x ≠ 0} → (z ≠ ε → ContDiff ℝ 2 D) →
      (∀ x, x ≠ 0 → ‖fderiv ℝ D x‖ ≤ C₀ * z ^ (-(3:ℝ)) * (1 + (if z = ε then (z / ‖x‖) ^ σ else 0))) →
      (∀ x, x ≠ 0 → ‖iteratedFDeriv ℝ 2 D x‖ ≤
        C₀ * z ^ (-(4:ℝ)) * (1 + (if z = ε then (z / ‖x‖) ^ (σ + 1) else 0))) →
      ∃ G : Pos → ℝ, Measurable G ∧ (∀ x, 0 ≤ G x) ∧
        (∀ x y, ‖x - y‖ ≤ l → ‖fderiv ℝ D x - fderiv ℝ D y‖ ≤ min 1 (l / z) * (G x + G y)) ∧
        ∫⁻ x, ENNReal.ofReal (G x) ≤ ENNReal.ofReal (C * C₀) := by
  obtain ⟨c, hc0, hcint⟩ := ball_rpow_le (α := σ + 1) (by linarith [hσ.1]) (by linarith [hσ.2])
  have hK0' : 0 ≤ (volume (ball (0 : Pos) 1)).toReal := ENNReal.toReal_nonneg
  refine ⟨216 * (volume (ball (0 : Pos) 1)).toReal + 72 * c + 1, by linarith, ?_⟩
  intro C₀ ε z l hC₀ hε hεz hl D hsupp hD2 hzD hF1 hF2
  have hz : 0 < z := lt_of_lt_of_le hε hεz
  have hσ0 : 0 ≤ σ := hσ.1.le
  set K : ℝ := (volume (ball (0 : Pos) 1)).toReal with hK
  set ξ : ℝ := if z = ε then 1 else 0 with hξdef
  have hξ0 : 0 ≤ ξ := by rw [hξdef]; split_ifs <;> norm_num
  have hξ1 : ξ ≤ 1 := by rw [hξdef]; split_ifs <;> norm_num
  have hξ01 : ξ = 0 ∨ ξ = 1 := by rw [hξdef]; split_ifs <;> simp
  have hite : ∀ A : ℝ, (if z = ε then A else 0) = ξ * A := by
    intro A; rw [hξdef]; split_ifs <;> simp
  set a : ℝ := C₀ * z ^ (-(3 : ℝ)) with ha
  set e4 : ℝ := z ^ (-(4 : ℝ)) with he4
  have ha0 : 0 ≤ a := mul_nonneg hC₀ (Real.rpow_nonneg hz.le _)
  have hb0 : 0 ≤ C₀ * e4 := mul_nonneg hC₀ (Real.rpow_nonneg hz.le _)
  have hae : C₀ * e4 * z = a := by
    rw [ha, he4, mul_assoc, ← Real.rpow_add_one hz.ne']; norm_num
  have hzpow : z ^ (-(3 : ℝ)) * z ^ (3 : ℕ) = 1 := by
    rw [Real.rpow_neg hz.le]; norm_num [hz.ne']
  have ha3 : a * z ^ (3 : ℕ) = C₀ := by
    rw [ha, mul_assoc, hzpow, mul_one]
  have hF1' : ∀ x, x ≠ 0 → ‖fderiv ℝ D x‖ ≤ a * (1 + ξ * (z / ‖x‖) ^ σ) := by
    intro x hx
    have h := hF1 x hx
    rwa [hite] at h
  have hn2 : ∀ x : Pos, ‖fderiv ℝ (fderiv ℝ D) x‖ = ‖iteratedFDeriv ℝ 2 D x‖ := fun x => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  have hF2' : ∀ x, x ≠ 0 → ‖fderiv ℝ (fderiv ℝ D) x‖ ≤
      C₀ * e4 * (1 + ξ * (z / ‖x‖) ^ (σ + 1)) := by
    intro x hx
    have h := hF2 x hx
    rw [hite] at h
    rw [hn2]
    exact h
  have hzD' : ξ = 0 → ContDiff ℝ 2 D := fun h =>
    hzD (fun hzε => by rw [hξdef, if_pos hzε] at h; norm_num at h)
  have hlip := shell_lip (σ := σ) (a := a) (b := C₀ * e4) (z := z) (l := l) (ξ := ξ) (D := D)
    hσ hz hl ha0 hb0 hae hξ0 hξ1 hξ01 hzD' hsupp hD2 hF1' hF2'
  have hint := shell_integral (σ := σ) (a := a) (z := z) (l := l) (ξ := ξ)
    (F0 := ‖fderiv ℝ D 0‖) (C₀ := C₀) (c := c) (K := K) hσ hz ha0 hC₀ hc0 hξ0 hξ1 ha3 hK hcint
  refine ⟨shellG σ a z l ξ ‖fderiv ℝ D 0‖, shellG_measurable, shellG_nonneg hσ0 ha0 hξ0
    (norm_nonneg _) hz hl, hlip, ?_⟩
  calc ∫⁻ x, ENNReal.ofReal (shellG σ a z l ξ ‖fderiv ℝ D 0‖ x)
      ≤ ENNReal.ofReal (216 * K * C₀ + 72 * c * C₀) := hint
    _ ≤ ENNReal.ofReal ((216 * K + 72 * c + 1) * C₀) :=
        ENNReal.ofReal_le_ofReal (by nlinarith [hC₀])

end ChaosF.Proofs
