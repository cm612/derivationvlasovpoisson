module

public import ChaosF.Setting.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Group.Integral

/-! # Part F, F7 (kernel part): splitting bound for the uncut Coulomb kernel `K = coulombKernel 1` on `Pos = ℝ³`.

For `0 ≤ w ≤ M`, `w` integrable, and `r > 0`:
`∫ |K(x - y)| w(y) dy ≤ M · (3 vol(B_1) r) + r^(-2) ∫ w`
(the ball of radius `r` around `x` against `M`, the complement against `r^(-2)`). The choice of `r` that gives
`||K * w||_∞ ≤ C ||w||_1^(1/3) ||w||_∞^(2/3)` is the last step of F7 and is not written here. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Metric

/-- `z ↦ |z|^(-2)` on the open ball of radius `r` around `0`, `0` outside. -/
noncomputable def flx_G (r : ℝ) (z : Pos) : ℝ :=
  if ‖z‖ < r then (‖z‖ ^ 2)⁻¹ else 0

lemma flx_kernel_norm (z : Pos) :
    ‖CoulombCutoff.coulombKernel 1 z‖ = (‖z‖ ^ 2)⁻¹ := by
  unfold CoulombCutoff.coulombKernel
  rw [one_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases hz : z = 0
  · simp [hz]
  · have : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    field_simp

lemma flx_G_integrable (r : ℝ) : Integrable (flx_G r) := by
  have hdim : Module.finrank ℝ Pos = 3 := finrank_euclideanSpace_fin
  have hloc : IntegrableOn (fun z : Pos => (‖z‖ ^ 2)⁻¹) (ball (0 : Pos) r) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := 2) ?_ ?_ ?_ ?_
    · rw [hdim]; norm_num
    · rw [hdim]; norm_num
    · refine ae_of_all _ (fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul, Real.rpow_neg (norm_nonneg _),
        Real.rpow_two]
    · exact ((measurable_norm.pow_const 2).inv).aestronglyMeasurable
  have hind : flx_G r = (ball (0 : Pos) r).indicator (fun z => (‖z‖ ^ 2)⁻¹) := by
    funext z
    by_cases h : ‖z‖ < r <;> simp [flx_G, h]
  rw [hind]
  exact hloc.integrable_indicator measurableSet_ball

lemma flx_radial (r : ℝ) (hr : 0 < r) :
    ∫ y in Ioi (0 : ℝ), y ^ 2 * (if y < r then (y ^ 2)⁻¹ else 0) = r := by
  have h1 : ∫ y in Ioi (0 : ℝ), y ^ 2 * (if y < r then (y ^ 2)⁻¹ else 0) =
      ∫ y in Ioo (0 : ℝ) r, y ^ 2 * (if y < r then (y ^ 2)⁻¹ else 0) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self
    intro y hy
    have hy1 : 0 < y := hy.1
    have hnot : ¬ y < r := fun h => hy.2 ⟨hy1, h⟩
    simp [hnot]
  have h2 : ∫ y in Ioo (0 : ℝ) r, y ^ 2 * (if y < r then (y ^ 2)⁻¹ else 0) =
      ∫ _ in Ioo (0 : ℝ) r, (1 : ℝ) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro y hy
    have hy0 : y ≠ 0 := hy.1.ne'
    simp [hy.2, hy0]
  rw [h1, h2, setIntegral_const]
  simp [hr.le]

lemma flx_G_integral (r : ℝ) (hr : 0 < r) :
    ∫ z : Pos, flx_G r z = 3 * volume.real (ball (0 : Pos) 1) * r := by
  have hdim : Module.finrank ℝ Pos = 3 := finrank_euclideanSpace_fin
  have hfun : ∀ z : Pos, flx_G r z = (fun s : ℝ => if s < r then (s ^ 2)⁻¹ else 0) ‖z‖ := by
    intro z
    by_cases h : ‖z‖ < r
    · simp [flx_G, h]
    · simp [flx_G, h]
  have hrad : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ Pos - 1) •
      (fun s : ℝ => if s < r then (s ^ 2)⁻¹ else 0) y = r := by
    rw [hdim]
    simp only [smul_eq_mul]
    exact flx_radial r hr
  calc ∫ z : Pos, flx_G r z
      = ∫ z : Pos, (fun s : ℝ => if s < r then (s ^ 2)⁻¹ else 0) ‖z‖ := by
        congr 1
    _ = (Module.finrank ℝ Pos) • volume.real (ball (0 : Pos) 1) •
          ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ Pos - 1) •
            (fun s : ℝ => if s < r then (s ^ 2)⁻¹ else 0) y :=
        integral_fun_norm_addHaar (μ := volume) (f := fun s : ℝ => if s < r then (s ^ 2)⁻¹ else 0)
    _ = 3 * volume.real (ball (0 : Pos) 1) * r := by
        rw [hrad, hdim]
        simp only [nsmul_eq_mul, smul_eq_mul]
        push_cast
        ring

lemma flx_pointwise (r M s : ℝ) (hr : 0 < r) (z : Pos) (hs0 : 0 ≤ s) (hsM : s ≤ M) :
    ‖CoulombCutoff.coulombKernel 1 z‖ * s ≤ M * flx_G r z + r⁻¹ ^ 2 * s := by
  rw [flx_kernel_norm]
  have hpos : (0 : ℝ) ≤ (‖z‖ ^ 2)⁻¹ := by positivity
  have h2 : 0 ≤ r⁻¹ ^ 2 * s := mul_nonneg (sq_nonneg _) hs0
  by_cases h : ‖z‖ < r
  · have hG : flx_G r z = (‖z‖ ^ 2)⁻¹ := by simp [flx_G, h]
    rw [hG]
    nlinarith [mul_le_mul_of_nonneg_left hsM hpos]
  · have hG : flx_G r z = 0 := by simp [flx_G, h]
    have h1 : r ≤ ‖z‖ := not_lt.1 h
    have h3 : r ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hle : (‖z‖ ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ := inv_anti₀ (by positivity) h3
    rw [hG, mul_zero, zero_add, inv_pow]
    exact mul_le_mul_of_nonneg_right hle hs0

/-- Splitting bound: `∫ |K(x-y)| w(y) dy ≤ M · 3 vol(B_1) r + r^(-2) ∫ w` for `0 ≤ w ≤ M` integrable and `r > 0`. -/
theorem flx_kernel_split (r M : ℝ) (hr : 0 < r) (w : Pos → ℝ) (hw0 : ∀ y, 0 ≤ w y) (hwM : ∀ y, w y ≤ M)
    (hwi : Integrable w) (x : Pos) :
    ∫ y, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * w y ≤
      M * (3 * volume.real (ball (0 : Pos) 1) * r) + r⁻¹ ^ 2 * ∫ y, w y := by
  have hK : Measurable (fun y : Pos => ‖CoulombCutoff.coulombKernel 1 (x - y)‖) := by
    simp_rw [flx_kernel_norm]
    exact ((measurable_const.sub measurable_id).norm.pow_const 2).inv
  have hsym : (fun y => flx_G r (x - y)) = fun y => flx_G r (y - x) :=
    funext fun y => by unfold flx_G; rw [norm_sub_rev x y]
  have hint_i : Integrable (fun y => flx_G r (x - y)) := by
    rw [hsym]; exact Integrable.comp_sub_right (flx_G_integrable r) x
  have hint_eq : ∫ y, flx_G r (x - y) = ∫ y, flx_G r y := by
    rw [hsym]; exact integral_sub_right_eq_self (flx_G r) x
  have hsum : Integrable (fun y => M * flx_G r (x - y) + r⁻¹ ^ 2 * w y) :=
    (hint_i.const_mul M).add (hwi.const_mul _)
  have hg : Integrable (fun y => ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * w y) := by
    refine Integrable.mono' hsum (hK.aestronglyMeasurable.mul hwi.aestronglyMeasurable) ?_
    refine ae_of_all _ (fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hw0 y))]
    exact flx_pointwise r M (w y) hr (x - y) (hw0 y) (hwM y)
  calc ∫ y, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * w y
      ≤ ∫ y, (M * flx_G r (x - y) + r⁻¹ ^ 2 * w y) :=
        integral_mono hg hsum (fun y => flx_pointwise r M (w y) hr (x - y) (hw0 y) (hwM y))
    _ = M * (∫ y, flx_G r (x - y)) + r⁻¹ ^ 2 * (∫ y, w y) := by
        rw [integral_add (hint_i.const_mul M) (hwi.const_mul _),
          integral_const_mul, integral_const_mul]
    _ = M * (3 * volume.real (ball (0 : Pos) 1) * r) + r⁻¹ ^ 2 * ∫ y, w y := by
        rw [hint_eq, flx_G_integral r hr]

/-- Optimal radius `r = (∫w / M)^(1/3)`: `||K * w||_∞ ≤ C ||w||_1^(1/3) ||w||_∞^(2/3)` for `0 ≤ w ≤ M`, `∫ w > 0`, `M > 0`. -/
theorem flx_kernel_bound (w : Pos → ℝ) (hw0 : ∀ y, 0 ≤ w y) (hwi : Integrable w) (M : ℝ) (hM : 0 < M)
    (hwM : ∀ y, w y ≤ M) (hW : 0 < ∫ y, w y) (x : Pos) :
    ∫ y, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * w y ≤
      (3 * volume.real (ball (0 : Pos) 1) + 1) * (∫ y, w y) ^ (1 / 3 : ℝ) * M ^ (2 / 3 : ℝ) := by
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = (∫ y, w y) ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : ℝ, b = M ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha_def]; exact Real.rpow_pos_of_pos hW _
  have hb0 : 0 < b := by rw [hb_def]; exact Real.rpow_pos_of_pos hM _
  have ha3 : a ^ 3 = ∫ y, w y := by
    rw [ha_def, ← Real.rpow_natCast, ← Real.rpow_mul hW.le]; norm_num
  have hb3 : b ^ 3 = M := by
    rw [hb_def, ← Real.rpow_natCast, ← Real.rpow_mul hM.le]; norm_num
  have hM23 : M ^ (2 / 3 : ℝ) = b ^ 2 := by
    rw [hb_def, ← Real.rpow_natCast, ← Real.rpow_mul hM.le]; norm_num
  have ha' : a ≠ 0 := ha0.ne'
  have hb' : b ≠ 0 := hb0.ne'
  refine (flx_kernel_split (a / b) M (div_pos ha0 hb0) w hw0 hwM hwi x).trans (le_of_eq ?_)
  rw [← ha_def, hM23, ← hb3, ← ha3]
  field_simp

end ChaosF
