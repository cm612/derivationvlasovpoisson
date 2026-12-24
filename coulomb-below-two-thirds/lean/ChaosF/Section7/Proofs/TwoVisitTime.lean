module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ChaosF.S7

open MeasureTheory Set
open scoped ENNReal

/-- A visit of duration scale `d` leaves at least that much time in the
enlarged time window, even if the visit occurs at an endpoint. -/
theorem visit_window_volume (a b t d : ℝ) (ht : t ∈ Icc a b) (hd : 0 ≤ d)
    (h : d ≤ b-a) :
    ENNReal.ofReal d ≤ volume (Icc a b ∩ Icc (t-d) (t+d)) := by
  rw [Icc_inter_Icc, Real.volume_Icc]
  apply ENNReal.ofReal_le_ofReal
  rcases le_total a (t-d) with hl | hl <;> rcases le_total b (t+d) with hr | hr <;>
    simp only [max_eq_left hl, max_eq_right hl, min_eq_left hr, min_eq_right hr] <;>
    linarith [ht.1, ht.2]

/-- Shift the one-dimensional tail integral to a positive lower cutoff. -/
theorem visit_integral_add_rpow (L a : ℝ) (hL : 0 < L) (ha : a < -1) :
    (∫ x in Ioi (0 : ℝ), (L+x)^a) = -(L^(a+1))/(a+1) := by
  let f : ℝ → ℝ := fun x => L + x
  have hpres : MeasurePreserving f volume volume := measurePreserving_add_left volume L
  have hemb : MeasurableEmbedding f := (Homeomorph.addLeft L).measurableEmbedding
  have hpre : f ⁻¹' Ioi L = Ioi 0 := by ext x; simp [f]
  rw [← hpre]
  calc
    _ = ∫ x in Ioi L, x^a :=
      hpres.setIntegral_preimage_emb hemb (fun x : ℝ => x^a) (Ioi L)
    _ = _ := integral_Ioi_rpow_of_lt ha hL

/-- Integral of the shifted inverse cube on the positive quadrant. -/
theorem visit_inverse_cube_quadrant (L : ℝ) (hL : 0 < L) :
    (∫ s in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), (L+s+t)^(-3:ℝ)) = 1/(2*L) := by
  have hh :
      (∫ s in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), (L+s+t)^(-3:ℝ)) =
        ∫ s in Ioi (0 : ℝ), (1/2:ℝ) * (L+s)^(-2:ℝ) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    change (∫ t in Ioi (0:ℝ), (L+s+t)^(-3:ℝ)) = _
    rw [visit_integral_add_rpow (L+s) (-3) (by linarith [mem_Ioi.mp hs]) (by norm_num)]
    norm_num
    ring
  rw [hh, integral_const_mul, visit_integral_add_rpow L (-2) hL (by norm_num)]
  norm_num [Real.rpow_neg_one]
  field_simp

/-- The time kernel from the joint two-time density bound is dominated by
a shifted inverse cube. This avoids splitting the two-dimensional integral
along the transition line. -/
theorem visit_clipped_kernel (r w s t : ℝ) (hr : 0 < r) (hw : 0 < w) (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hst : 0 < s+t) :
    min (w^3) ((r/(s+t))^3) ≤ 8*r^3*(r/w+s+t)^(-3:ℝ) := by
  have hL : 0 < r/w := by positivity
  have hsum : 0 < r/w+s+t := by positivity
  rw [show (r/w+s+t)^(-3:ℝ) = ((r/w+s+t)^3)⁻¹ by
    rw [Real.rpow_neg hsum.le (3:ℝ)]; norm_num]
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  rcases le_total (s+t) (r/w) with h | h
  · calc
      _ ≤ w^3 * ((2*(r/w))^3) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity) |>.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum.le (by linarith) _) (by positivity))
      _ = _ := by field_simp; ring
  · calc
      _ ≤ (r/(s+t))^3 * (2*(s+t))^3 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity) |>.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum.le (by linarith) _) (by positivity))
      _ = _ := by field_simp; ring

/-- The shifted tail identity in nonnegative-integral form, ready for Tonelli. -/
theorem visit_lintegral_add_rpow (L a : ℝ) (hL : 0 < L) (ha : a < -1) :
    (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((L+x)^a)) = ENNReal.ofReal (-(L^(a+1))/(a+1)) := by
  have hint : IntegrableOn (fun x : ℝ => (L+x)^a) (Ioi 0) := by
    have h := integrableOn_add_rpow_Ioi_of_lt (a := a) (m := L) (c := 0) ha (by linarith)
    simpa [add_comm] using h
  rw [← ofReal_integral_eq_lintegral_ofReal hint, visit_integral_add_rpow L a hL ha]
  filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with x hx
  exact Real.rpow_nonneg (by linarith [mem_Ioi.mp hx]) _

theorem visit_lintegral_inverse_cube_halfline (L : ℝ) (hL : 0 < L) :
    (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((L+x)^(-3:ℝ))) = ENNReal.ofReal (1/(2*L^2)) := by
  rw [visit_lintegral_add_rpow L (-3) hL (by norm_num)]
  congr 1
  norm_num [Real.rpow_neg hL.le]
  field_simp

theorem visit_lintegral_inverse_cube_quadrant (L : ℝ) (hL : 0 < L) :
    (∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((L+s+t)^(-3:ℝ))) =
      ENNReal.ofReal (1/(2*L)) := by
  have hh :
      (∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((L+s+t)^(-3:ℝ))) =
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((1/2:ℝ) * (L+s)^(-2:ℝ)) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with s hs
    have hLs : 0 < L+s := by linarith [mem_Ioi.mp hs]
    rw [visit_lintegral_add_rpow (L+s) (-3) hLs (by norm_num)]
    congr 1
    norm_num
    ring
  rw [hh]
  simp_rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    visit_lintegral_add_rpow L (-2) hL (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
  congr 1
  norm_num [Real.rpow_neg_one]
  field_simp

end ChaosF.S7
