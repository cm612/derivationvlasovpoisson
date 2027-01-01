module

public import VPFPChaos.Tracking.A1.FieldCoord

/-!
# Block A1: the radial averaged Coulomb field

For a radial probability density `ρ` supported in the ball of radius `R`, this file
proves that `K * ρ (x) = θ • K(x)` with
`θ = 4π ∫₀^{|x|} s² ρ(s) ds ∈ [0,1]`, and that the field equals the point force
outside the support ball.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A1

open CoulombCutoff MeasureTheory Set Real
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- Coordinate identity `y₀ = |y| (y₀ / |y|)`. -/
lemma trkA1_y0_eq_norm_mul (y : Pos) : y 0 = ‖y‖ * (y 0 / ‖y‖) := by
  by_cases h : ‖y‖ = 0
  · have hy : y = 0 := norm_eq_zero.mp h
    subst hy
    simp
  · field_simp [h]

/-- Coordinate identity `|y| (y₀ / |y|) = y₀`. -/
lemma trkA1_norm_mul_div (y : Pos) : ‖y‖ * (y 0 / ‖y‖) = y 0 := by
  rw [← trkA1_y0_eq_norm_mul y]

/-- Relating `F0` to the Euclidean norm. -/
lemma trkA1_F0_norm_eq (r : ℝ) (y : Pos) :
    trkA1_F0 r ‖y‖ (y 0 / ‖y‖) =
      (r - y 0) * ((‖r • trkA1_e1 - y‖) ^ 3)⁻¹ := by
  unfold trkA1_F0
  rw [trkA1_norm_sub_smul_e1 r y, trkA1_norm_mul_div y]

/-- Coordinate of `r e₁ - y`. -/
lemma trkA1_coord_sub_e1 (r : ℝ) (y : Pos) :
    (r • trkA1_e1 - y : Pos) 0 = r - y 0 := by
  simp [trkA1_e1]

/-- The first coordinate of `kC` applied to `r e₁ - y`. -/
lemma trkA1_kC_coord (r : ℝ) (y : Pos) :
    (kC (r • trkA1_e1 - y)) 0 =
      (r - y 0) * ((‖r • trkA1_e1 - y‖) ^ 3)⁻¹ := by
  unfold kC
  rw [PiLp.smul_apply, smul_eq_mul, trkA1_coord_sub_e1]
  ring

/-- The field `K * ρ` at `r e₁` has first coordinate the `F0` integral. -/
lemma trkA1_convK_coord0_eq {ρ : Pos → ℝ} {R : ℝ} (hρ : trkA1_RadialDensity ρ R)
    (r : ℝ) :
    (trkA1_convK ρ (r • trkA1_e1)) 0 =
      ∫ y : Pos, ρ y * trkA1_F0 r ‖y‖ (y 0 / ‖y‖) := by
  have hint := trkA1_integrable_convK hρ.continuous hρ.hasCompactSupport (r • trkA1_e1)
  have hcomp := (MeasureTheory.integrable_piLp_iff.mp hint) 0
  have hpoint : ∀ y : Pos, (ρ y • kC (r • trkA1_e1 - y)) 0 =
      ρ y * trkA1_F0 r ‖y‖ (y 0 / ‖y‖) := by
    intro y
    rw [PiLp.smul_apply, smul_eq_mul, trkA1_kC_coord, ← trkA1_F0_norm_eq r y]
  calc (trkA1_convK ρ (r • trkA1_e1)) 0
      = (∫ y : Pos, ρ y • kC (r • trkA1_e1 - y)) 0 := rfl
    _ = ∫ y : Pos, (ρ y • kC (r • trkA1_e1 - y)) 0 :=
        MeasureTheory.eval_integral_piLp (fun i => (MeasureTheory.integrable_piLp_iff.mp hint) i) 0
    _ = ∫ y : Pos, ρ y * trkA1_F0 r ‖y‖ (y 0 / ‖y‖) :=
        integral_congr_ae (Filter.Eventually.of_forall fun y => hpoint y)

/-- First-coordinate value at `r e₁`. -/
lemma trkA1_convK_coord0_radial {ρ : Pos → ℝ} {R : ℝ} (hρ : trkA1_RadialDensity ρ R)
    {r : ℝ} (hr : 0 < r) :
    (trkA1_convK ρ (r • trkA1_e1)) 0 =
      (4 * Real.pi / r ^ 2) * ∫ s in (0 : ℝ)..r, s ^ 2 * trkA1_prof ρ s := by
  have hint := trkA1_integrable_convK hρ.continuous hρ.hasCompactSupport (r • trkA1_e1)
  have hcomp := (MeasureTheory.integrable_piLp_iff.mp hint) 0
  have hpoint : ∀ y : Pos, (ρ y • kC (r • trkA1_e1 - y)) 0 =
      ρ y * trkA1_F0 r ‖y‖ (y 0 / ‖y‖) := by
    intro y
    rw [PiLp.smul_apply, smul_eq_mul, trkA1_kC_coord, ← trkA1_F0_norm_eq r y]
  have hfint : Integrable fun y : Pos => ρ y * trkA1_F0 r ‖y‖ (y 0 / ‖y‖) :=
    hcomp.congr (Filter.Eventually.of_forall fun y => hpoint y)
  rw [trkA1_convK_coord0_eq hρ r, trkA1_field0_integral hρ hr hfint]

/-- The perpendicular coordinates at `r e₁` vanish. -/
lemma trkA1_convK_coord_perp {ρ : Pos → ℝ} {R : ℝ} (hρ : trkA1_RadialDensity ρ R)
    {j : Fin 3} (hj : j ≠ 0) (r : ℝ) :
    (trkA1_convK ρ (r • trkA1_e1)) j = 0 := by
  have hfix : trkA1_flip j (r • trkA1_e1) = r • trkA1_e1 := by
    rw [map_smul, trkA1_flip_e1 hj]
  have heq := trkA1_convK_isometry hρ.radial (trkA1_flip j) (r • trkA1_e1)
  rw [hfix] at heq
  have hcoord := congrArg (fun v : Pos => v j) heq
  rw [trkA1_flip_apply_coord] at hcoord
  simp only [if_pos rfl] at hcoord
  have hplus : (trkA1_convK ρ (r • trkA1_e1)) j +
      (trkA1_convK ρ (r • trkA1_e1)) j = 0 :=
    (eq_neg_iff_add_eq_zero).mp hcoord
  have h2 : (2 : ℝ) • (trkA1_convK ρ (r • trkA1_e1)) j = 0 := by
    simpa [two_smul] using hplus
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- The radial mass enclosed in radius `r`. -/
noncomputable def trkA1_theta (ρ : Pos → ℝ) (r : ℝ) : ℝ :=
  4 * Real.pi * ∫ s in (0 : ℝ)..r, s ^ 2 * trkA1_prof ρ s

/-- `θ` is nonnegative for `r ≥ 0`. -/
lemma trkA1_theta_nonneg {ρ : Pos → ℝ} {R : ℝ} (hρ : trkA1_RadialDensity ρ R)
    {r : ℝ} (hr : 0 ≤ r) : 0 ≤ trkA1_theta ρ r := by
  unfold trkA1_theta
  refine mul_nonneg (by positivity) ?_
  exact intervalIntegral.integral_nonneg hr fun s _ =>
    mul_nonneg (sq_nonneg s) (hρ.prof_nonneg s)

/-- `θ` is at most `1`. -/
lemma trkA1_theta_le_one {ρ : Pos → ℝ} {R : ℝ} (hρ : trkA1_RadialDensity ρ R)
    {r : ℝ} (hr : 0 ≤ r) : trkA1_theta ρ r ≤ 1 := by
  unfold trkA1_theta
  have hint : IntegrableOn (fun s : ℝ => s ^ 2 * trkA1_prof ρ s) (Ioi (0 : ℝ)) := by
    have hcont : Continuous fun s : ℝ => s ^ 2 * trkA1_prof ρ s :=
      (continuous_pow 2).mul hρ.prof_continuous
    have hcs : HasCompactSupport fun s : ℝ => s ^ 2 * trkA1_prof ρ s := by
      have hprof_abs_zero : ∀ s : ℝ, R < |s| → trkA1_prof ρ s = 0 := by
        intro s hs
        have hprof : trkA1_prof ρ s = ρ (s • trkA1_e1) := rfl
        rw [hprof]
        by_contra hne
        have hle := hρ.support (s • trkA1_e1) hne
        rw [norm_smul, trkA1_e1_norm, mul_one, Real.norm_eq_abs] at hle
        linarith [hρ.nonneg_R]
      refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) ?_
      intro s hs
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
      have hR0 : 0 ≤ R := hρ.nonneg_R
      have habs : R < |s| := by
        rcases hs with h | h
        · rw [abs_of_neg (by linarith : s < 0)]; linarith
        · rw [abs_of_pos (by linarith : 0 < s)]; exact h
      simp [hprof_abs_zero s habs]
    exact (hcont.integrable_of_hasCompactSupport hcs).integrableOn
  have hle : (∫ s in (0 : ℝ)..r, s ^ 2 * trkA1_prof ρ s) ≤
      ∫ s in Ioi (0 : ℝ), s ^ 2 * trkA1_prof ρ s := by
    rw [intervalIntegral.integral_of_le hr]
    exact setIntegral_mono_set hint
      (Filter.Eventually.of_forall fun s =>
        mul_nonneg (sq_nonneg s) (hρ.prof_nonneg s))
      (Filter.Eventually.of_forall fun s hs => Set.mem_Ioi.mpr hs.1)
  have hmass := hρ.mass_eq_radial
  have hone : (∫ s in Ioi (0 : ℝ), s ^ 2 * trkA1_prof ρ s) =
      (4 * Real.pi)⁻¹ := by
    have h4 : (4 * Real.pi) ≠ 0 := by positivity
    rw [hρ.mass] at hmass
    field_simp [h4] at hmass ⊢
    linarith
  calc 4 * Real.pi * (∫ s in (0 : ℝ)..r, s ^ 2 * trkA1_prof ρ s)
      ≤ 4 * Real.pi * ∫ s in Ioi (0 : ℝ), s ^ 2 * trkA1_prof ρ s :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 4 * Real.pi * (4 * Real.pi)⁻¹ := by rw [hone]
    _ = 1 := by field_simp [Real.pi_ne_zero]

/-- `θ = 1` once `r` reaches the support radius. -/
lemma trkA1_theta_eq_one {ρ : Pos → ℝ} {R : ℝ} (hρ : trkA1_RadialDensity ρ R)
    {r : ℝ} (hr : R ≤ r) : trkA1_theta ρ r = 1 := by
  unfold trkA1_theta
  have hR0 : 0 ≤ R := hρ.nonneg_R
  have hsplit : (∫ s in (0 : ℝ)..r, s ^ 2 * trkA1_prof ρ s) =
      (∫ s in (0 : ℝ)..R, s ^ 2 * trkA1_prof ρ s) := by
    by_cases hEq : r = R
    · rw [hEq]
    · have hRr : R < r := lt_of_le_of_ne hr (Ne.symm hEq)
      have hint1 : IntervalIntegrable (fun s : ℝ => s ^ 2 * trkA1_prof ρ s) volume 0 R :=
        (((continuous_pow 2).mul hρ.prof_continuous).intervalIntegrable _ _)
      have hint2 : IntervalIntegrable (fun s : ℝ => s ^ 2 * trkA1_prof ρ s) volume R r :=
        (((continuous_pow 2).mul hρ.prof_continuous).intervalIntegrable _ _)
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      have hzero : (∫ s in R..r, s ^ 2 * trkA1_prof ρ s) = 0 := by
        rw [intervalIntegral.integral_of_le hRr.le, integral_Ioc_eq_integral_Ioo]
        exact setIntegral_eq_zero_of_forall_eq_zero fun s hs => by
          rw [hρ.prof_eq_zero hs.1, mul_zero]
      rw [hzero, add_zero]
  rw [hsplit]
  have hmass := hρ.mass_eq_radial_interval
  rw [hρ.mass] at hmass
  have h4 : (4 * Real.pi) ≠ 0 := by positivity
  field_simp [h4] at hmass ⊢
  linarith

/-- **Averaged Coulomb field.** For a radial probability density `ρ` and `x ≠ 0`,
`K * ρ (x) = θ • K(x)` with `θ = 4π ∫₀^{|x|} s² ρ(s) ds`. -/
theorem trkA1_convK_radial_eq {ρ : Pos → ℝ} {R : ℝ} (hρ : trkA1_RadialDensity ρ R)
    {x : Pos} (hx : x ≠ 0) :
    trkA1_convK ρ x = trkA1_theta ρ ‖x‖ • kC x := by
  let r : ℝ := ‖x‖
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hvec : trkA1_convK ρ (r • trkA1_e1) =
      (4 * Real.pi / r ^ 2 * (∫ s in (0 : ℝ)..r, s ^ 2 * trkA1_prof ρ s)) •
        trkA1_e1 := by
    refine PiLp.ext fun i => ?_
    fin_cases i
    · change (trkA1_convK ρ (r • trkA1_e1)) 0 =
        ((4 * Real.pi / r ^ 2 * (∫ s in (0 : ℝ)..r, s ^ 2 * trkA1_prof ρ s)) •
          trkA1_e1) 0
      rw [trkA1_convK_coord0_radial hρ hr, PiLp.smul_apply, smul_eq_mul]
      have he1 : (trkA1_e1 : Pos) 0 = 1 := by simp [trkA1_e1]
      rw [he1, mul_one]
    · change (trkA1_convK ρ (r • trkA1_e1)) 1 =
        ((4 * Real.pi / r ^ 2 * (∫ s in (0 : ℝ)..r, s ^ 2 * trkA1_prof ρ s)) •
          trkA1_e1) 1
      rw [trkA1_convK_coord_perp hρ (by decide : (1 : Fin 3) ≠ 0) r,
        PiLp.smul_apply, smul_eq_mul]
      have he1 : (trkA1_e1 : Pos) 1 = 0 := by simp [trkA1_e1]
      rw [he1, mul_zero]
    · change (trkA1_convK ρ (r • trkA1_e1)) 2 =
        ((4 * Real.pi / r ^ 2 * (∫ s in (0 : ℝ)..r, s ^ 2 * trkA1_prof ρ s)) •
          trkA1_e1) 2
      rw [trkA1_convK_coord_perp hρ (by decide : (2 : Fin 3) ≠ 0) r,
        PiLp.smul_apply, smul_eq_mul]
      have he1 : (trkA1_e1 : Pos) 2 = 0 := by simp [trkA1_e1]
      rw [he1, mul_zero]
  let u : Pos := r⁻¹ • x
  have hu : ‖u‖ = 1 := by
    rw [show ‖u‖ = ‖r⁻¹ • x‖ from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']
  obtain ⟨Q, hQ⟩ := trkA1_exists_isometry_map_unit trkA1_e1_norm hu
  have hQx : Q (r • trkA1_e1) = x := by
    calc Q (r • trkA1_e1) = r • Q trkA1_e1 := by rw [map_smul]
      _ = r • u := by rw [hQ]
      _ = r • (r⁻¹ • x) := rfl
      _ = x := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have heq := trkA1_convK_isometry hρ.radial Q (r • trkA1_e1)
  rw [hQx, hvec, map_smul, hQ] at heq
  rw [heq]
  dsimp only [u]
  unfold kC trkA1_theta
  change (4 * Real.pi / r ^ 2 * (∫ s in (0 : ℝ)..r, s ^ 2 * trkA1_prof ρ s)) •
      (r⁻¹ • x) =
    (4 * Real.pi * (∫ s in (0 : ℝ)..r, s ^ 2 * trkA1_prof ρ s)) •
      ((‖x‖ ^ 3)⁻¹ • x)
  rw [show ‖x‖ = r from rfl, smul_smul, smul_smul]
  congr 1
  field_simp [hr.ne']

/-- The averaged field equals the point force outside the support ball. -/
lemma trkA1_convK_eq_kC_of_le {ρ : Pos → ℝ} {R : ℝ} (hρ : trkA1_RadialDensity ρ R)
    {x : Pos} (hx : R ≤ ‖x‖) : trkA1_convK ρ x = kC x := by
  by_cases h0 : x = 0
  · subst h0
    rw [trkA1_convK_zero hρ.radial]
    simp [kC]
  · rw [trkA1_convK_radial_eq hρ h0, trkA1_theta_eq_one hρ hx, one_smul]

end VPFPChaos.Tracking.A1
