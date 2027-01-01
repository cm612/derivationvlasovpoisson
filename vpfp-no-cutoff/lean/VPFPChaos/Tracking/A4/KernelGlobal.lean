module

public import VPFPChaos.Tracking.A4.KernelBounds
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls


/-!
# A4 support: radial integral and global derivative bound for `K ∘ φ_a`

Elementary radial integration for the cubic kernel `(a + |z|)^{-3}` on the unit ball
(using `integral_fun_norm_addHaar` and `EuclideanSpace.volume_ball_fin_three`), the
translation invariance of the ball integral, and the uniform global estimate
`‖D(K * φ_a)(x)‖ ≤ C (a + |x|)^{-3}` obtained from the `a`-uniform and decay bounds.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- The real Lebesgue measure of the unit ball in `Pos ≅ ℝ³` is `4π/3`. -/
lemma trkA4_volume_real_ball : volume.real (ball (0 : Pos) 1) = Real.pi * 4 / 3 := by
  rw [Measure.real]
  change (volume (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)).toReal = _
  rw [EuclideanSpace.volume_ball_fin_three]
  have hnn : 0 ≤ Real.pi * 4 / 3 := by positivity
  simp [hnn]

/-- Rewrite the radial integral over `Ioi 0` as an integral over `Ioo 0 1`. -/
lemma trkA4_radial_rewrite (a : ℝ) (_ha : 0 < a) :
    (∫ y in Set.Ioi (0 : ℝ), y ^ (Module.finrank ℝ Pos - 1) •
        (if y < 1 then (a + y) ^ (-(3 : ℝ)) else (0 : ℝ))) =
      ∫ y in Set.Ioo (0 : ℝ) 1, y ^ (2 : ℕ) * (a + y) ^ (-(3 : ℝ)) := by
  have hdim : Module.finrank ℝ Pos - 1 = 2 := by
    rw [finrank_euclideanSpace_fin]
  rw [hdim]
  let F : ℝ → ℝ := fun y => y ^ (2 : ℕ) * (a + y) ^ (-(3 : ℝ))
  have h1 : ∀ y ∈ Set.Ioi (0 : ℝ),
      y ^ (2 : ℕ) • (if y < 1 then (a + y) ^ (-(3 : ℝ)) else (0 : ℝ)) =
      (Set.Ioo (0 : ℝ) 1).indicator F y := by
    intro y hy
    have hy0 : 0 < y := hy
    by_cases h : y < 1
    · have hyI : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy0, h⟩
      rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), Set.indicator_of_mem hyI, smul_eq_mul]
    · have hyI : y ∉ Set.Ioo (0 : ℝ) 1 := fun hh => h hh.2
      rw [ite_eq_right_iff.mpr (fun hh => absurd hh h), Set.indicator_of_notMem hyI, smul_zero]
  rw [show (∫ y in Set.Ioi (0 : ℝ), y ^ (2 : ℕ) •
        (if y < 1 then (a + y) ^ (-(3 : ℝ)) else (0 : ℝ))) =
      ∫ y in Set.Ioi (0 : ℝ), (Set.Ioo (0 : ℝ) 1).indicator F y from
    setIntegral_congr_fun measurableSet_Ioi h1]
  have hind : Set.indicator (Set.Ioi (0 : ℝ)) ((Set.Ioo (0 : ℝ) 1).indicator F) =
      (Set.Ioo (0 : ℝ) 1).indicator F := by
    funext y
    by_cases hy : y ∈ Set.Ioo (0 : ℝ) 1
    · have hy' : y ∈ Set.Ioi (0 : ℝ) := hy.1
      simp [Set.indicator, hy, hy']
    · simp [Set.indicator, hy]
  rw [← integral_indicator measurableSet_Ioi]
  rw [hind, integral_indicator measurableSet_Ioo]

/-- `∫_{|z|≤1} (a+|z|)^{-3} dz ≤ 4π log(e + a⁻¹)`. -/
lemma trkA4_radial_ball_bound (a : ℝ) (ha : 0 < a) :
    ∫ z in ball (0 : Pos) 1, (a + ‖z‖) ^ (-(3 : ℝ)) ≤
      4 * Real.pi * Real.log (Real.exp 1 + a⁻¹) := by
  -- write the ball integral as a full-space integral of a radial function
  let F : ℝ → ℝ := fun y => if y < 1 then (a + y) ^ (-(3 : ℝ)) else 0
  have hrad : ∀ z : Pos, F ‖z‖ = (ball (0 : Pos) 1).indicator
      (fun z : Pos => (a + ‖z‖) ^ (-(3 : ℝ))) z := by
    intro z
    by_cases hz : z ∈ ball (0 : Pos) 1
    · have hzn : ‖z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hz
      rw [Set.indicator_of_mem hz]
      simp [F, hzn]
    · have hzn : ¬ ‖z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hz
      rw [Set.indicator_of_notMem hz]
      simp [F, hzn]
  have hball_eq : (∫ z in ball (0 : Pos) 1, (a + ‖z‖) ^ (-(3 : ℝ))) =
      ∫ z : Pos, F ‖z‖ := by
    rw [← integral_indicator measurableSet_ball]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => (hrad z).symm)
  rw [hball_eq]
  rw [integral_fun_norm_addHaar (μ := (volume : Measure Pos)) F]
  have hdim : Module.finrank ℝ Pos = 3 := finrank_euclideanSpace_fin
  rw [hdim]
  have hvol : volume.real (ball (0 : Pos) 1) = Real.pi * 4 / 3 := trkA4_volume_real_ball
  rw [hvol]
  -- rewrite the radial integral over Ioi 0
  have hinner_eq : (∫ y in Set.Ioi (0 : ℝ), y ^ (3 - 1) • F y) =
      ∫ y in Set.Ioo (0 : ℝ) 1, y ^ (2 : ℕ) * (a + y) ^ (-(3 : ℝ)) := by
    have h3 : (3 - 1 : ℕ) = 2 := by norm_num
    simpa [F, h3] using trkA4_radial_rewrite a ha
  rw [hinner_eq]
  -- scalar simplification: 3 * (4π/3) = 4π
  set I : ℝ := ∫ y in Set.Ioo (0 : ℝ) 1, y ^ (2 : ℕ) * (a + y) ^ (-(3 : ℝ))
  rw [nsmul_eq_mul, smul_eq_mul]
  have h3cast : (↑(3 : ℕ) : ℝ) = 3 := by norm_num
  rw [h3cast]
  have hscalar : (3 : ℝ) * (Real.pi * 4 / 3 * I) = 4 * Real.pi * I := by ring
  rw [hscalar]
  have hpi4 : 0 ≤ 4 * Real.pi := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hpi4
  -- bound the Ioo integral by the interval integral of 1/(a+y)
  have hI_eq_int : I = ∫ y in (0 : ℝ)..1, y ^ (2 : ℕ) * (a + y) ^ (-(3 : ℝ)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hcont_left : ContinuousOn (fun y : ℝ => y ^ (2 : ℕ) * (a + y) ^ (-(3 : ℝ)))
      (Icc (0 : ℝ) 1) := by
    have hden : ∀ y ∈ Icc (0 : ℝ) 1, a + y ≠ 0 := by
      intro y hy
      exact ne_of_gt (by linarith [ha, hy.1])
    have hpos : ContinuousOn (fun y : ℝ => a + y) (Icc (0 : ℝ) 1) := by fun_prop
    have hpow : ContinuousOn (fun y : ℝ => (a + y) ^ (-(3 : ℝ))) (Icc (0 : ℝ) 1) :=
      hpos.rpow_const (fun y hy => Or.inl (hden y hy))
    exact (continuousOn_id.pow 2).mul hpow
  have hcont_right : ContinuousOn (fun y : ℝ => (a + y)⁻¹) (Icc (0 : ℝ) 1) := by
    have hpos : ContinuousOn (fun y : ℝ => a + y) (Icc (0 : ℝ) 1) := by fun_prop
    exact hpos.inv₀ (fun y hy => ne_of_gt (by linarith [ha, hy.1]))
  have hint_left : IntervalIntegrable (fun y : ℝ => y ^ (2 : ℕ) * (a + y) ^ (-(3 : ℝ)))
      volume 0 1 := hcont_left.intervalIntegrable_of_Icc zero_le_one
  have hint_right : IntervalIntegrable (fun y : ℝ => (a + y)⁻¹) volume 0 1 :=
    hcont_right.intervalIntegrable_of_Icc zero_le_one
  have hpoint_le : ∀ y ∈ Icc (0 : ℝ) 1,
      y ^ (2 : ℕ) * (a + y) ^ (-(3 : ℝ)) ≤ (a + y)⁻¹ := by
    intro y hy
    have hpos : 0 < a + y := by linarith [ha, hy.1]
    have hsq : y ^ 2 ≤ (a + y) ^ 2 := by nlinarith [ha, hy.1, sq_nonneg (a + y - y)]
    have hcube : 0 < (a + y) ^ 3 := by positivity
    calc y ^ (2 : ℕ) * (a + y) ^ (-(3 : ℝ))
        = y ^ 2 * ((a + y) ^ 3)⁻¹ := by
          simp [Real.rpow_neg hpos.le]
      _ ≤ (a + y) ^ 2 * ((a + y) ^ 3)⁻¹ :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = (a + y)⁻¹ := by
          field_simp [hpos.ne']
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint_left hint_right hpoint_le
  -- compute the integral of the reciprocal
  have hrecip : ∫ y in (0 : ℝ)..1, (a + y)⁻¹ = Real.log (a + 1) - Real.log a := by
    have hderiv : ∀ y ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ => Real.log (a + y)) (a + y)⁻¹ y := by
      intro y hy
      have hpos : 0 < a + y := by
        have hy0 : 0 ≤ y := by
          rw [uIcc_of_le zero_le_one] at hy
          linarith [hy.1]
        linarith [ha]
      have hlin : HasDerivAt (fun y : ℝ => a + y) 1 y := by
        simpa using (hasDerivAt_id y).const_add a
      have hlog := (Real.hasDerivAt_log hpos.ne').comp y hlin
      simpa [Function.comp_def, one_div] using hlog
    have hcont : ContinuousOn (fun y : ℝ => (a + y)⁻¹) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact hcont_right
    have hint : IntervalIntegrable (fun y : ℝ => (a + y)⁻¹) volume 0 1 :=
      hcont.intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp
  calc I = ∫ y in (0 : ℝ)..1, y ^ (2 : ℕ) * (a + y) ^ (-(3 : ℝ)) := hI_eq_int
    _ ≤ ∫ y in (0 : ℝ)..1, (a + y)⁻¹ := hmono
    _ = Real.log (a + 1) - Real.log a := hrecip
    _ = Real.log ((a + 1) / a) := by
        rw [Real.log_div (by linarith [ha]) ha.ne']
    _ = Real.log (1 + a⁻¹) := by
        congr 1
        field_simp [ha.ne']
    _ ≤ Real.log (Real.exp 1 + a⁻¹) := by
        apply Real.log_le_log
        · have : 0 < a⁻¹ := inv_pos.mpr ha
          linarith [Real.exp_pos 1]
        · have hexp1 : (1 : ℝ) ≤ Real.exp 1 := by
            simp
          linarith

/-- Translation invariance of the unit-ball integral of `(a+|y-x|)^{-3}`. -/
lemma trkA4_ball_shift (a : ℝ) (y : Pos) :
    ∫ x in ball y 1, (a + ‖y - x‖) ^ (-(3 : ℝ)) =
      ∫ z in ball (0 : Pos) 1, (a + ‖z‖) ^ (-(3 : ℝ)) := by
  let G : Pos → ℝ := fun z => (ball (0 : Pos) 1).indicator
    (fun z : Pos => (a + ‖z‖) ^ (-(3 : ℝ))) z
  have hind : (fun x : Pos => (ball y 1).indicator (fun x : Pos => (a + ‖y - x‖) ^ (-(3 : ℝ))) x) =
      fun x : Pos => G (y - x) := by
    funext x
    by_cases hx : x ∈ ball y 1
    · have hzx : y - x ∈ ball (0 : Pos) 1 := by
        rw [mem_ball, dist_zero_right]
        have hx' : ‖x - y‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hx
        simpa [norm_sub_rev] using hx'
      rw [Set.indicator_of_mem hx]
      change (a + ‖y - x‖) ^ (-(3 : ℝ)) = G (y - x)
      rw [show G (y - x) = (a + ‖y - x‖) ^ (-(3 : ℝ)) by
        simp only [G, Set.indicator_of_mem hzx]]
    · have hzx : y - x ∉ ball (0 : Pos) 1 := by
        intro h
        apply hx
        rw [mem_ball, dist_eq_norm] at h ⊢
        simpa [norm_sub_rev] using h
      rw [Set.indicator_of_notMem hx]
      change (0 : ℝ) = G (y - x)
      rw [show G (y - x) = 0 by simp only [G, Set.indicator_of_notMem hzx]]
  rw [← integral_indicator measurableSet_ball]
  change ∫ x : Pos, (ball y 1).indicator
    (fun x : Pos => (a + ‖y - x‖) ^ (-(3 : ℝ))) x = _
  rw [hind]
  rw [integral_sub_left_eq_self (μ := (volume : Measure Pos)) G y]
  rw [integral_indicator measurableSet_ball]


/-- Elementary scaling for the cubic rpow: if `0 ≤ r ≤ a` and `a > 0`, then
`a⁻³ ≤ 8 (a + r)⁻³`. -/
lemma trkA4_rpow_neg_three_le_add (a r : ℝ) (ha : 0 < a) (hr : 0 ≤ r) (h : r ≤ a) :
    a ^ (-(3 : ℝ)) ≤ 8 * (a + r) ^ (-(3 : ℝ)) := by
  have hpos : 0 < a + r := by linarith
  have hle : a + r ≤ 2 * a := by linarith
  have hpow := Real.rpow_le_rpow_of_nonpos hpos hle (by norm_num : (-(3 : ℝ)) ≤ 0)
  have h2 : (2 * a) ^ (-(3 : ℝ)) = (1 / 8) * a ^ (-(3 : ℝ)) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ha.le]
    have h8 : (2 : ℝ) ^ (-(3 : ℝ)) = (1 / 8 : ℝ) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h8, one_div, inv_eq_one_div, div_eq_mul_inv]
  rw [h2] at hpow
  linarith

/-- Elementary scaling for the cubic rpow: if `a ≤ r` and `a > 0`, then
`r⁻³ ≤ 8 (a + r)⁻³`. -/
lemma trkA4_rpow_neg_three_le_add_of_le (a r : ℝ) (ha : 0 < a) (hr : a ≤ r) :
    r ^ (-(3 : ℝ)) ≤ 8 * (a + r) ^ (-(3 : ℝ)) := by
  have hrpos : 0 < r := lt_of_lt_of_le ha hr
  have hpos : 0 < a + r := by linarith
  have hle : a + r ≤ 2 * r := by linarith
  have hpow := Real.rpow_le_rpow_of_nonpos hpos hle (by norm_num : (-(3 : ℝ)) ≤ 0)
  have h2 : (2 * r) ^ (-(3 : ℝ)) = (1 / 8) * r ^ (-(3 : ℝ)) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hrpos.le]
    have h8 : (2 : ℝ) ^ (-(3 : ℝ)) = (1 / 8 : ℝ) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h8, one_div, inv_eq_one_div, div_eq_mul_inv]
  rw [h2] at hpow
  linarith

/-- Elementary scaling on the middle annulus: if `0 < a` and `a ≤ r < 2a`, then
`a⁻³ ≤ 8 r⁻³`. -/
lemma trkA4_rpow_neg_three_le_of_lt_two (a r : ℝ) (ha : 0 < a) (hr : a ≤ r) (h2 : r < 2 * a) :
    a ^ (-(3 : ℝ)) ≤ 8 * r ^ (-(3 : ℝ)) := by
  have hrpos : 0 < r := lt_of_lt_of_le ha hr
  have hhalf : r / 2 < a := by linarith
  have hpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < r / 2) hhalf.le
    (by norm_num : (-(3 : ℝ)) ≤ 0)
  have h2eq : (r / 2) ^ (-(3 : ℝ)) = 8 * r ^ (-(3 : ℝ)) := by
    have hdiv : r / 2 = (1 / 2) * r := by ring
    rw [hdiv, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hrpos.le]
    have hhalf8 : (1 / 2 : ℝ) ^ (-(3 : ℝ)) = 8 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    rw [hhalf8, mul_comm]
  rw [h2eq] at hpow
  exact hpow

/-- Global `(a+|x|)⁻³` bound for the derivative of the A4 mollified field, uniformly
in `a`: `‖D(K*φ_a)(x)‖ ≤ C (a+|x|)⁻³`. -/
lemma trkA4_convK_fderiv_global_bound {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ x : Pos,
      ‖fderiv ℝ (trkA4_convK φ a) x‖ ≤ C * (a + ‖x‖) ^ (-(3 : ℝ)) := by
  obtain ⟨C1, hC10, hC1⟩ := trkA4_convK_fderiv_bound_a hφ
  obtain ⟨C2, hC20, hC2⟩ := trkA4_convK_fderiv_decay hφ
  set C : ℝ := max (64 * C1) (8 * C2) with hCdef
  have hC0 : 0 ≤ C := by
    rw [hCdef]
    exact le_trans (by positivity : 0 ≤ 64 * C1) (le_max_left _ _)
  refine ⟨C, hC0, fun a ha x => ?_⟩
  have h64 : 64 * C1 ≤ C := le_max_left _ _
  have h8 : 8 * C2 ≤ C := le_max_right _ _
  by_cases hxa : ‖x‖ < a
  · have h1 := hC1 a ha x
    have h2 := trkA4_rpow_neg_three_le_add a ‖x‖ ha (norm_nonneg x) hxa.le
    have hC1nn : 0 ≤ C1 := hC10
    have hcoef : C1 * a ^ (-(3 : ℝ)) ≤ C1 * (8 * (a + ‖x‖) ^ (-(3 : ℝ))) :=
      mul_le_mul_of_nonneg_left h2 hC1nn
    have hfinal : C1 * (8 * (a + ‖x‖) ^ (-(3 : ℝ))) ≤
        C * (a + ‖x‖) ^ (-(3 : ℝ)) := by
      have hpow : 0 ≤ (a + ‖x‖) ^ (-(3 : ℝ)) := Real.rpow_nonneg (by positivity) _
      have : 8 * C1 ≤ C := by linarith
      nlinarith
    exact h1.trans (hcoef.trans hfinal)
  · have hxa' : a ≤ ‖x‖ := le_of_not_gt hxa
    by_cases h2a : 2 * a ≤ ‖x‖
    · have h1 := hC2 a ha x h2a
      have h2 := trkA4_rpow_neg_three_le_add_of_le a ‖x‖ ha hxa'
      have hcoef : C2 * ‖x‖ ^ (-(3 : ℝ)) ≤ C2 * (8 * (a + ‖x‖) ^ (-(3 : ℝ))) :=
        mul_le_mul_of_nonneg_left h2 hC20
      have hfinal : C2 * (8 * (a + ‖x‖) ^ (-(3 : ℝ))) ≤
          C * (a + ‖x‖) ^ (-(3 : ℝ)) := by
        have hpow : 0 ≤ (a + ‖x‖) ^ (-(3 : ℝ)) := Real.rpow_nonneg (by positivity) _
        have : 8 * C2 ≤ C := h8
        nlinarith
      exact h1.trans (hcoef.trans hfinal)
    · have hxa2 : ‖x‖ < 2 * a := lt_of_not_ge h2a
      have h1 := hC1 a ha x
      have hmid := trkA4_rpow_neg_three_le_of_lt_two a ‖x‖ ha hxa' hxa2
      have h2 := trkA4_rpow_neg_three_le_add_of_le a ‖x‖ ha hxa'
      have hstep : a ^ (-(3 : ℝ)) ≤ 64 * (a + ‖x‖) ^ (-(3 : ℝ)) := by
        have h2' := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 8)
        linarith
      have hpow : 0 ≤ (a + ‖x‖) ^ (-(3 : ℝ)) := Real.rpow_nonneg (by positivity) _
      have hcoef : C1 * a ^ (-(3 : ℝ)) ≤ C * (a + ‖x‖) ^ (-(3 : ℝ)) := by
        calc C1 * a ^ (-(3 : ℝ))
            ≤ C1 * (64 * (a + ‖x‖) ^ (-(3 : ℝ))) :=
              mul_le_mul_of_nonneg_left hstep hC10
          _ = (64 * C1) * (a + ‖x‖) ^ (-(3 : ℝ)) := by ring
          _ ≤ C * (a + ‖x‖) ^ (-(3 : ℝ)) :=
              mul_le_mul_of_nonneg_right h64 hpow
      exact h1.trans hcoef

end VPFPChaos.Tracking.A4
