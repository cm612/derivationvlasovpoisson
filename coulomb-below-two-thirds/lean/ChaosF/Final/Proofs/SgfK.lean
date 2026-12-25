module

public import ChaosF.Final.Proofs.SgfA

/-! # Part B (sgf), lemma (6), kernel part: for `a, b >= 0` integrable and bounded on `Pos = R^3`,
`int w (K * w) <= C (int a)^(4/3) M_a^(2/3) + C int a (M_b + int b) + C int b^2 + (int b)^2`, `w = a + b`,
with `K * w (x) = int |K(x-y)| w(y) dy` (`|K(z)| = |z|^(-2)`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Metric
open scoped ENNReal

lemma sgf_kmeas : Measurable (fun p : Pos × Pos => ‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖) := by
  have : (fun p : Pos × Pos => ‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖) =
      fun p : Pos × Pos => (‖p.1 - p.2‖ ^ 2)⁻¹ := funext fun p => flx_kernel_norm _
  rw [this]
  exact ((measurable_fst.sub measurable_snd).norm.pow_const 2).inv

lemma sgf_kint (x : Pos) (w : Pos → ℝ) (hw0 : ∀ y, 0 ≤ w y) (hwi : Integrable w) (M : ℝ)
    (hwM : ∀ y, w y ≤ M) : Integrable (fun y => ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * w y) := by
  have hK : Measurable (fun y : Pos => ‖CoulombCutoff.coulombKernel 1 (x - y)‖) := by
    simp_rw [flx_kernel_norm]
    exact ((measurable_const.sub measurable_id).norm.pow_const 2).inv
  have hsym : (fun y => flx_G 1 (x - y)) = fun y => flx_G 1 (y - x) :=
    funext fun y => by unfold flx_G; rw [norm_sub_rev x y]
  have hint_i : Integrable (fun y => flx_G 1 (x - y)) := by
    rw [hsym]; exact Integrable.comp_sub_right (flx_G_integrable 1) x
  have hsum : Integrable (fun y => M * flx_G 1 (x - y) + (1 : ℝ)⁻¹ ^ 2 * w y) :=
    (hint_i.const_mul M).add (hwi.const_mul _)
  refine Integrable.mono' hsum (hK.aestronglyMeasurable.mul hwi.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hw0 y))]
  exact flx_pointwise 1 M (w y) one_pos (x - y) (hw0 y) (hwM y)

lemma sgf_kconv_meas (w : Pos → ℝ) (hwm : Measurable w) :
    Measurable (fun x : Pos => ∫ y, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * w y) := by
  have hF : Measurable (fun p : Pos × Pos => ‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * w p.2) :=
    sgf_kmeas.mul (hwm.comp measurable_snd)
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Pos))).measurable

/-- Kernel bound with the `Lebesgue` constant `3 vol(B_1) + 1` for the integral of `w` bounded by `M`. -/
lemma sgf_kern_one {M : ℝ} (w : Pos → ℝ) (hw0 : ∀ y, 0 ≤ w y) (hwM : ∀ y, w y ≤ M) (hwi : Integrable w)
    (x : Pos) :
    ∫ y, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * w y ≤ M * (3 * volume.real (Metric.ball (0 : Pos) 1) * 1) +
      (1 : ℝ)⁻¹ ^ 2 * ∫ y, w y :=
  flx_kernel_split 1 M one_pos w hw0 hwM hwi x

lemma sgf_knorm_eq (z : Pos) : ‖CoulombCutoff.coulombKernel 1 z‖ = flx_G 1 z + (if 1 ≤ ‖z‖ then (‖z‖ ^ 2)⁻¹ else 0) := by
  rw [flx_kernel_norm]
  by_cases h : ‖z‖ < 1
  · have h' : ¬ 1 ≤ ‖z‖ := not_le.2 h
    simp [flx_G, h, h']
  · have h' : 1 ≤ ‖z‖ := not_lt.1 h
    simp [flx_G, h, h']


/-- The double integral `int int b(x) |K(x-y)| a(y)` is integrable (for `a` bounded integrable, `b` integrable). -/
lemma sgf_prod_int {Ma Sa : ℝ} (a b : Pos → ℝ) (ha0 : ∀ y, 0 ≤ a y) (hb0 : ∀ y, 0 ≤ b y)
    (ham : Measurable a) (hbm : Measurable b) (haM : ∀ y, a y ≤ Ma) (hai : Integrable a) (hbi : Integrable b)
    (hMa : 0 < Ma) (hSa : 0 < Sa) (hS : ∫ y, a y ≤ Sa) :
    Integrable (fun p : Pos × Pos => b p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * a p.2))
      (volume.prod volume) := by
  have hmeas : Measurable (fun p : Pos × Pos => b p.1 * (‖CoulombCutoff.coulombKernel 1 (p.1 - p.2)‖ * a p.2)) :=
    (hbm.comp measurable_fst).mul (sgf_kmeas.mul (ham.comp measurable_snd))
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun x => ?_, ?_⟩
  · exact (sgf_kint x a ha0 hai Ma haM).const_mul (b x)
  · have hnorm : (fun x : Pos => ∫ y, ‖b x * (‖CoulombCutoff.coulombKernel 1 (x - y)‖ * a y)‖) =
        fun x => b x * ∫ y, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * a y := by
      funext x
      rw [← integral_const_mul]
      congr 1; funext y
      rw [Real.norm_of_nonneg (mul_nonneg (hb0 x) (mul_nonneg (norm_nonneg _) (ha0 y)))]
    rw [hnorm]
    have hc := sgf_kern_real hMa hSa a ha0 haM hai hS
    refine Integrable.mono' (hbi.const_mul ((3 * volume.real (Metric.ball (0 : Pos) 1) + 1) *
      Sa ^ (1 / 3 : ℝ) * Ma ^ (2 / 3 : ℝ))) (hbm.mul (sgf_kconv_meas a ham)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hb0 x) (integral_nonneg fun y => mul_nonneg (norm_nonneg _) (ha0 y)))]
    have h3 := mul_le_mul_of_nonneg_right (hc x) (hb0 x)
    linarith [h3, mul_comm (b x) (∫ y, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * a y)]


/-- Symmetry of the double integral `int int b(x) |K(x-y)| a(y)`. -/
lemma sgf_sym {Ma Sa : ℝ} (a b : Pos → ℝ) (ha0 : ∀ y, 0 ≤ a y) (hb0 : ∀ y, 0 ≤ b y)
    (ham : Measurable a) (hbm : Measurable b) (haM : ∀ y, a y ≤ Ma) (hai : Integrable a) (hbi : Integrable b)
    (hMa : 0 < Ma) (hSa : 0 < Sa) (hS : ∫ y, a y ≤ Sa) :
    ∫ x, b x * ∫ y, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * a y =
      ∫ y, a y * ∫ x, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * b x := by
  have hint := sgf_prod_int a b ha0 hb0 ham hbm haM hai hbi hMa hSa hS
  calc ∫ x, b x * ∫ y, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * a y
      = ∫ x, ∫ y, b x * (‖CoulombCutoff.coulombKernel 1 (x - y)‖ * a y) := by
        congr 1; funext x; rw [integral_const_mul]
    _ = ∫ y, ∫ x, b x * (‖CoulombCutoff.coulombKernel 1 (x - y)‖ * a y) := integral_integral_swap hint
    _ = ∫ y, a y * ∫ x, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * b x := by
        congr 1; funext y; rw [← integral_const_mul]; congr 1; funext x; ring

/-- The `aa` term: `int a (K * a) <= c_a int a`, `c_a = (3 vol(B_1)+1) Sa^(1/3) Ma^(2/3)`. -/
lemma sgf_aa {Ma Sa : ℝ} (a : Pos → ℝ) (ha0 : ∀ y, 0 ≤ a y) (_ham : Measurable a) (haM : ∀ y, a y ≤ Ma)
    (hai : Integrable a) (hMa : 0 < Ma) (hSa : 0 < Sa) (hS : ∫ y, a y ≤ Sa) :
    ∫ x, a x * ∫ y, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * a y ≤
      ((3 * volume.real (Metric.ball (0 : Pos) 1) + 1) * Sa ^ (1 / 3 : ℝ) * Ma ^ (2 / 3 : ℝ)) * Sa := by
  have hc := sgf_kern_real hMa hSa a ha0 haM hai hS
  set c := (3 * volume.real (Metric.ball (0 : Pos) 1) + 1) * Sa ^ (1 / 3 : ℝ) * Ma ^ (2 / 3 : ℝ) with hcdef
  have hc0 : 0 ≤ c := by
    rw [hcdef]; have := ENNReal.toReal_nonneg (a := volume (Metric.ball (0 : Pos) 1)); positivity
  calc ∫ x, a x * ∫ y, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * a y ≤ ∫ x, c * a x := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (ha0 x)
          (integral_nonneg fun y => mul_nonneg (norm_nonneg _) (ha0 y))) (hai.const_mul c)
          (ae_of_all _ fun x => ?_)
        have h3 := mul_le_mul_of_nonneg_left (hc x) (ha0 x)
        linarith [h3, mul_comm (a x) c]
    _ = c * ∫ y, a y := integral_const_mul _ _
    _ ≤ c * Sa := mul_le_mul_of_nonneg_left hS hc0

/-- The `ab` term: `int a (K * b) <= (Mb 3 vol(B_1) + int b) Sa`. -/
lemma sgf_ab {Mb Sa : ℝ} (a b : Pos → ℝ) (ha0 : ∀ y, 0 ≤ a y) (hb0 : ∀ y, 0 ≤ b y) (hbM : ∀ y, b y ≤ Mb)
    (hMb : 0 ≤ Mb) (hai : Integrable a) (hbi : Integrable b) (hS : ∫ y, a y ≤ Sa) :
    ∫ x, a x * ∫ y, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * b y ≤
      (Mb * (3 * volume.real (Metric.ball (0 : Pos) 1) * 1) + (1 : ℝ)⁻¹ ^ 2 * ∫ y, b y) * Sa := by
  set B := Mb * (3 * volume.real (Metric.ball (0 : Pos) 1) * 1) + (1 : ℝ)⁻¹ ^ 2 * ∫ y, b y with hB
  have hB0 : 0 ≤ B := by
    have := integral_nonneg (μ := (volume : Measure Pos)) (f := b) hb0
    have hV : 0 ≤ volume.real (Metric.ball (0 : Pos) 1) := measureReal_nonneg
    rw [hB]; positivity
  calc ∫ x, a x * ∫ y, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * b y ≤ ∫ x, B * a x := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (ha0 x)
          (integral_nonneg fun y => mul_nonneg (norm_nonneg _) (hb0 y))) (hai.const_mul B)
          (ae_of_all _ fun x => ?_)
        have h3 := mul_le_mul_of_nonneg_left (sgf_kern_one b hb0 hbM hbi x) (ha0 x)
        have h4 : (∫ y, ‖CoulombCutoff.coulombKernel 1 (x - y)‖ * b y) ≤ B :=
          sgf_kern_one b hb0 hbM hbi x
        linarith [h3, mul_comm (a x) B, mul_le_mul_of_nonneg_left h4 (ha0 x)]
    _ = B * ∫ y, a y := integral_const_mul _ _
    _ ≤ B * Sa := mul_le_mul_of_nonneg_left hS hB0

end ChaosF.Proofs
