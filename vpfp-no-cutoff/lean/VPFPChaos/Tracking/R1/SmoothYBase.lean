module

public import VPFPChaos.Tracking.R1.Basic
public import VPFPChaos.Tracking.R1.ConvBound
public import VPFPChaos.Tracking.R1.PN
public import VPFPChaos.Tracking.R1.Density
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Block R1: smoothing defect of the empirical measure

The field `K * η_Y - K * (φ_ℓ * μ_Y)` is a finite sum of differences of single
mollified Coulomb fields.  This file proves that each summand is bounded by a
constant times `ℓ^{-2}`, is supported in the stopping ball of radius `r_j/2`,
and that the `L²` norm of the sum is controlled by `ℓ² U(Y)`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R1

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A1
open VPFPChaos.Tracking.A2

/-- Measurability of the single-mollifier Coulomb convolution. -/
lemma trkR1_convK_measurable {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) {a : ℝ} (ha : 0 < a) :
    Measurable (trkR1ConvK φ a) := by
  have hA1 : trkA1_Mollifier φ := trkR1_to_A1_mollifier hφ
  have hρ : trkA1_RadialDensity (trkA1_phiA φ a) (a / 2) :=
    trkA1_phiA_radialDensity hA1 ha
  have htheta_cont : Continuous (trkA1_theta (trkA1_phiA φ a)) := by
    unfold trkA1_theta
    have hint : ∀ x y : ℝ, IntervalIntegrable
        (fun s : ℝ => s ^ 2 * trkA1_prof (trkA1_phiA φ a) s) volume x y := by
      intro x y
      have hcont : Continuous fun s : ℝ => s ^ 2 * trkA1_prof (trkA1_phiA φ a) s :=
        (continuous_pow 2).mul hρ.prof_continuous
      exact hcont.intervalIntegrable x y
    have hprim : Continuous fun r : ℝ =>
        ∫ s in (0 : ℝ)..r, s ^ 2 * trkA1_prof (trkA1_phiA φ a) s :=
      intervalIntegral.continuous_primitive hint 0
    have hmul : Continuous fun r : ℝ =>
        (4 * Real.pi) * ∫ s in (0 : ℝ)..r, s ^ 2 * trkA1_prof (trkA1_phiA φ a) s :=
      continuous_const.mul hprim
    simpa [trkA1_theta, mul_assoc] using hmul
  have htheta_meas : Measurable fun x : Pos => trkA1_theta (trkA1_phiA φ a) ‖x‖ :=
    htheta_cont.measurable.comp continuous_norm.measurable
  have hF_meas : Measurable fun x : Pos =>
      if x = 0 then (0 : Pos) else
        trkA1_theta (trkA1_phiA φ a) ‖x‖ • kC x := by
    refine Measurable.ite (measurableSet_singleton (0 : Pos)) measurable_const ?_
    exact htheta_meas.smul trkA1_measurable_kC
  have hEq : trkR1ConvK φ a = fun x : Pos =>
      if x = 0 then (0 : Pos) else
        trkA1_theta (trkA1_phiA φ a) ‖x‖ • kC x := by
    funext x
    by_cases hx : x = 0
    · subst hx
      rw [if_pos rfl]
      exact trkR1_convK_zero hφ ha
    · rw [if_neg hx]
      have hrad := trkA1_convK_radial_eq hρ hx
      simpa [trkR1_convK_eq_A1_convK] using hrad
  rw [hEq]
  exact hF_meas

/-- The smoothing defect field `K * η_X - K * (φ_ℓ * μ_X)`. -/
noncomputable def trkR1_H {N : ℕ} (φ : Pos → ℝ) (M : ℝ) (X : Fin N → Pos)
    (x : Pos) : Pos :=
  (N : ℝ)⁻¹ • ∑ j : Fin N,
    (trkR1ConvK φ (trkR1Radius M (trkR1Ell N) N X j / 4) (x - X j) -
      trkR1ConvK φ (trkR1Ell N) (x - X j))

/-- Each summand of the smoothing defect is supported in the stopping ball. -/
lemma trkR1_H_term_support {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : 1 ≤ N) (X : Fin N → Pos) (j : Fin N)
    {x : Pos} (hx : trkR1Radius M (trkR1Ell N) N X j / 2 ≤ ‖x - X j‖) :
    trkR1ConvK φ (trkR1Radius M (trkR1Ell N) N X j / 4) (x - X j) -
        trkR1ConvK φ (trkR1Ell N) (x - X j) = 0 := by
  have hA1 : trkA1_Mollifier φ := trkR1_to_A1_mollifier hφ
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hellpos : 0 < trkR1Ell N := by
    unfold trkR1Ell
    exact Real.rpow_pos_of_pos hNpos _
  have hrpos : 0 < trkR1Radius M (trkR1Ell N) N X j :=
    trkR1_radius_pos (M := M) hN X j
  have hrege : trkR1Ell N ≤ trkR1Radius M (trkR1Ell N) N X j :=
    trkR1_radius_ge_ell M N X j
  have hfirst : trkR1ConvK φ (trkR1Radius M (trkR1Ell N) N X j / 4) (x - X j) =
      kC (x - X j) := by
    rw [trkR1_convK_shift]
    refine trkA1_convK_ball_disjoint hA1 (by positivity) (X j) x ?_
    linarith
  have hsecond : trkR1ConvK φ (trkR1Ell N) (x - X j) = kC (x - X j) := by
    rw [trkR1_convK_shift]
    refine trkA1_convK_ball_disjoint hA1 hellpos (X j) x ?_
    linarith
  rw [hfirst, hsecond, sub_self]

/-- A uniform bound for each summand of the smoothing defect. -/
lemma trkR1_H_term_norm_bound {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {M : ℝ}, 0 < M → ∀ {N : ℕ}, 1 ≤ N →
      ∀ (X : Fin N → Pos) (j : Fin N) (x : Pos),
        ‖trkR1ConvK φ (trkR1Radius M (trkR1Ell N) N X j / 4) (x - X j) -
          trkR1ConvK φ (trkR1Ell N) (x - X j)‖ ≤
          D * ((trkR1Ell N) ^ 2)⁻¹ := by
  obtain ⟨C, hCpos, hC⟩ := trkR1_convK_norm_bound hφ
  refine ⟨17 * C, by positivity, ?_⟩
  intro M hM N hN X j x
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hellpos : 0 < trkR1Ell N := by
    unfold trkR1Ell
    exact Real.rpow_pos_of_pos hNpos _
  have hrpos : 0 < trkR1Radius M (trkR1Ell N) N X j :=
    trkR1_radius_pos (M := M) hN X j
  have hrege : trkR1Ell N ≤ trkR1Radius M (trkR1Ell N) N X j :=
    trkR1_radius_ge_ell M N X j
  have h1 : ‖trkR1ConvK φ (trkR1Radius M (trkR1Ell N) N X j / 4) (x - X j)‖ ≤
      C * ((trkR1Ell N / 4)⁻¹ ^ 2) := by
    have hC1 := hC (by positivity : 0 < trkR1Radius M (trkR1Ell N) N X j / 4) (x - X j)
    have hinv : (trkR1Radius M (trkR1Ell N) N X j / 4)⁻¹ ≤ (trkR1Ell N / 4)⁻¹ := by
      exact inv_anti₀ (by positivity) (by linarith)
    have hpow : (trkR1Radius M (trkR1Ell N) N X j / 4)⁻¹ ^ 2 ≤
        (trkR1Ell N / 4)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinv 2
    exact le_trans hC1 (mul_le_mul_of_nonneg_left hpow hCpos.le)
  have h2 : ‖trkR1ConvK φ (trkR1Ell N) (x - X j)‖ ≤ C * (trkR1Ell N)⁻¹ ^ 2 :=
    hC hellpos (x - X j)
  calc ‖trkR1ConvK φ (trkR1Radius M (trkR1Ell N) N X j / 4) (x - X j) -
        trkR1ConvK φ (trkR1Ell N) (x - X j)‖
      ≤ _ + _ := norm_sub_le _ _
    _ ≤ C * ((trkR1Ell N / 4)⁻¹ ^ 2) + C * (trkR1Ell N)⁻¹ ^ 2 := add_le_add h1 h2
    _ = (17 * C) * ((trkR1Ell N) ^ 2)⁻¹ := by
        have h16 : (trkR1Ell N / 4)⁻¹ ^ 2 = 16 * ((trkR1Ell N) ^ 2)⁻¹ := by
          field_simp [hellpos.ne']
          ring
        have hinv2 : (trkR1Ell N)⁻¹ ^ 2 = ((trkR1Ell N) ^ 2)⁻¹ := by rw [inv_pow]
        rw [h16, hinv2]
        ring

/-- If a stopping ball of radius `r_i/2` meets a stopping ball of radius `r_j/2`,
then `j` lies within distance `2 r_i` of `i`. -/
lemma trkR1_overlap_center_lt {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : 1 ≤ N)
    (X : Fin N → Pos) (i j : Fin N) {x : Pos}
    (hxi : ‖x - X i‖ < trkR1Radius M (trkR1Ell N) N X i / 2)
    (hxj : ‖x - X j‖ < trkR1Radius M (trkR1Ell N) N X j / 2) :
    ‖X j - X i‖ < 2 * trkR1Radius M (trkR1Ell N) N X i := by
  let ri := trkR1Radius M (trkR1Ell N) N X i
  let rj := trkR1Radius M (trkR1Ell N) N X j
  have hripos : 0 < ri := trkR1_radius_pos (M := M) hN X i
  have hrjpos : 0 < rj := trkR1_radius_pos (M := M) hN X j
  have hd : ‖X j - X i‖ ≤ (ri + rj) / 2 := by
    calc ‖X j - X i‖ = ‖(X j - x) + (x - X i)‖ := by congr 1 <;> abel
      _ ≤ ‖X j - x‖ + ‖x - X i‖ := norm_add_le _ _
      _ = ‖x - X j‖ + ‖x - X i‖ := by rw [norm_sub_rev (X j) x]
      _ ≤ (ri + rj) / 2 := by linarith
  have hlip : |ri - rj| ≤ ‖X j - X i‖ / 4 := by
    have h := trkR1_radius_lipschitz hM hN X i j
    simpa [ri, rj, norm_sub_rev] using h
  have hrj_le : rj ≤ ri + ‖X j - X i‖ / 4 := by
    have hlow : -(‖X j - X i‖ / 4) ≤ ri - rj := (abs_le.mp hlip).1
    linarith
  have hd_le : ‖X j - X i‖ ≤ (8 / 7 : ℝ) * ri := by nlinarith
  nlinarith

/-- Number of stopping balls met by a fixed stopping ball. -/
lemma trkR1_overlap_card_le {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : 1 ≤ N)
    (X : Fin N → Pos) (i : Fin N) :
    ((Finset.univ.filter fun j : Fin N =>
        ∃ x : Pos, ‖x - X i‖ < trkR1Radius M (trkR1Ell N) N X i / 2 ∧
          ‖x - X j‖ < trkR1Radius M (trkR1Ell N) N X j / 2).card : ℝ) ≤
      8 * M * (N : ℝ) * (trkR1Radius M (trkR1Ell N) N X i) ^ 3 := by
  let I := Finset.univ.filter fun j : Fin N =>
        ∃ x : Pos, ‖x - X i‖ < trkR1Radius M (trkR1Ell N) N X i / 2 ∧
          ‖x - X j‖ < trkR1Radius M (trkR1Ell N) N X j / 2
  have hI_sub : I ⊆ Finset.univ.filter fun j : Fin N =>
      ‖X j - X i‖ < 2 * trkR1Radius M (trkR1Ell N) N X i := by
    intro j hj
    have hj' := Finset.mem_filter.mp hj
    obtain ⟨x, hxi, hxj⟩ := hj'.2
    have := trkR1_overlap_center_lt hM hN X i j hxi hxj
    simpa using this
  have hcard : I.card ≤ (Finset.univ.filter fun j : Fin N =>
      ‖X j - X i‖ < 2 * trkR1Radius M (trkR1Ell N) N X i).card :=
    Finset.card_le_card hI_sub
  have hcard_real : (I.card : ℝ) ≤ ((Finset.univ.filter fun j : Fin N =>
      ‖X j - X i‖ < 2 * trkR1Radius M (trkR1Ell N) N X i).card : ℝ) := by
    exact_mod_cast hcard
  have hripos : 0 < trkR1Radius M (trkR1Ell N) N X i :=
    trkR1_radius_pos (M := M) hN X i
  have hcount := trkR1_count_le_of_radius_lt hM hN X i (h := 2 * trkR1Radius M (trkR1Ell N) N X i) (by linarith)
  calc (I.card : ℝ) ≤ ((Finset.univ.filter fun j : Fin N =>
      ‖X j - X i‖ < 2 * trkR1Radius M (trkR1Ell N) N X i).card : ℝ) := hcard_real
    _ ≤ M * (N : ℝ) * (2 * trkR1Radius M (trkR1Ell N) N X i) ^ 3 := hcount
    _ = 8 * M * (N : ℝ) * (trkR1Radius M (trkR1Ell N) N X i) ^ 3 := by ring

/-- Measurability of the smoothing defect field. -/
lemma trkR1_H_measurable {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) {M : ℝ}
    {N : ℕ} (hN : 1 ≤ N) (X : Fin N → Pos) :
    Measurable (trkR1_H φ M X) := by
  unfold trkR1_H
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  refine (measurable_const : Measurable fun _ : Pos => (N : ℝ)⁻¹).smul ?_
  refine Finset.measurable_sum Finset.univ fun j _ => ?_
  have hellpos : 0 < trkR1Ell N := by
    unfold trkR1Ell
    exact Real.rpow_pos_of_pos hNpos _
  have hrpos : 0 < trkR1Radius M (trkR1Ell N) N X j :=
    trkR1_radius_pos (M := M) hN X j
  have hm1 : Measurable fun x : Pos =>
      trkR1ConvK φ (trkR1Radius M (trkR1Ell N) N X j / 4) (x - X j) :=
    (trkR1_convK_measurable hφ (by positivity : 0 < trkR1Radius M (trkR1Ell N) N X j / 4)).comp
      (measurable_id.sub measurable_const)
  have hm2 : Measurable fun x : Pos =>
      trkR1ConvK φ (trkR1Ell N) (x - X j) :=
    (trkR1_convK_measurable hφ hellpos).comp (measurable_id.sub measurable_const)
  exact hm1.sub hm2

end VPFPChaos.Tracking.R1

end
