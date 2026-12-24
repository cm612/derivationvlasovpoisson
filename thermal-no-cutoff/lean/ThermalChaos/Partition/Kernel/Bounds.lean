module
public import ThermalChaos.Partition.Kernel.Potential
public import ThermalChaos.Infra.Green

/-! Gate E2b, block P, SK1-SK3 (split kernel on the trap).  Bounds on the mollified Coulomb potential
`Φ_a = smoothGreen (.trap 1) a = |·|⁻¹ * ν_a`: `0 ≤ Φ_a ≤ C/a` and `Φ_a` is `C/a²`-Lipschitz.
No differentiation: pointwise `|1/a - 1/b| ≤ |a-b| (1/a² + 1/b²)` plus lintegral bounds on balls. -/

@[expose] public section
namespace ThermalChaos.PartitionProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal
set_option linter.style.haveILetI false

theorem bump_nonneg (x : Pos) : 0 ≤ bump x := by
  unfold bump; split_ifs <;> positivity

theorem bump_le_one (x : Pos) : bump x ≤ 1 := by
  unfold bump
  split_ifs with h
  · apply Real.exp_le_one_iff.2
    have : 0 ≤ (1 - ‖x‖ ^ 2)⁻¹ := inv_nonneg.2 (by nlinarith [norm_nonneg x])
    linarith
  · norm_num

theorem bump_integral_pos : 0 < ∫ y, bump y := by
  have hI0 : 0 ≤ ∫ y, bump y := integral_nonneg bump_nonneg
  rcases hI0.lt_or_eq with h | h
  · exact h
  · exfalso
    obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := mollifier_facts 1 one_pos
    have h0 : ∀ x, eta 1 x = 0 := fun x => by
      unfold eta; rw [← h]; simp
    simp [h0] at h9

theorem eta_le (a : ℝ) (ha : 0 < a) (x : Pos) : eta a x ≤ 1 / (a ^ 3 * ∫ y, bump y) := by
  have hI := bump_integral_pos
  unfold eta
  gcongr
  exact bump_le_one _

theorem nu_le (a : ℝ) (ha : 0 < a) (x : Pos) : nu a x ≤ 1 / (a ^ 3 * ∫ y, bump y) := by
  obtain ⟨-, -, hnn, -, -, -, hint, -, h9, -⟩ := mollifier_facts a ha
  have hI := bump_integral_pos
  unfold nu
  calc ∫ y, eta a (x - y) * eta a y
      ≤ ∫ y, (1 / (a ^ 3 * ∫ z, bump z)) * eta a y :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => mul_nonneg (hnn _).1 (hnn _).1)
          (hint.const_mul _)
          (Filter.Eventually.of_forall fun y =>
            mul_le_mul_of_nonneg_right (eta_le a ha _) (hnn _).1)
    _ = 1 / (a ^ 3 * ∫ z, bump z) := by rw [integral_const_mul, h9, mul_one]

/-- Lebesgue integral of `‖u‖^(-s)` on a ball (Part A formula). -/
theorem ball_rpow_lintegral {s R : ℝ} (hs : s < 3) (hR : 0 < R) :
    ∫⁻ u in Metric.ball (0 : Pos) R, ENNReal.ofReal (‖u‖ ^ (-s)) =
      ENNReal.ofReal (4 * Real.pi * R ^ (3 - s) / (3 - s)) := by
  have hI : IntegrableOn (fun u : Pos => ‖u‖ ^ (-s)) (Metric.ball 0 R) :=
    CoulombCutoff.integrableOn_rpow_norm_ball hs hR
  rw [← ofReal_integral_eq_lintegral_ofReal hI
    (Filter.Eventually.of_forall fun u => Real.rpow_nonneg (norm_nonneg u) _),
    CoulombCutoff.integral_rpow_norm_ball hs hR]

theorem rpow_neg_two (a : ℝ) (ha : 0 ≤ a) : a ^ (-(2:ℝ)) = (a⁻¹) ^ 2 := by
  rw [Real.rpow_neg ha, Real.rpow_two, inv_pow]

/-- Near case of the convolution bound, `‖x‖ < 4a`. -/
theorem conv_near (a : ℝ) (ha : 0 < a) (x : Pos) (hx : ‖x‖ < 4 * a) {s : ℝ} (hs : s < 3) :
    ∫⁻ z, ENNReal.ofReal (‖x - z‖ ^ (-s)) * ENNReal.ofReal (nu a z) ≤
      ENNReal.ofReal (1 / (a ^ 3 * ∫ y, bump y)) *
        ENNReal.ofReal (4 * Real.pi * (6 * a) ^ (3 - s) / (3 - s)) := by
  obtain ⟨-, -, -, -, -, hsupp, -, -, -, -⟩ := mollifier_facts a ha
  have step1 : ∀ z : Pos, ENNReal.ofReal (‖x - z‖ ^ (-s)) * ENNReal.ofReal (nu a z) ≤
      ENNReal.ofReal (1 / (a ^ 3 * ∫ y, bump y)) * ENNReal.ofReal (‖x - z‖ ^ (-s)) *
        (if ‖z‖ < 2 * a then 1 else 0) := by
    intro z
    by_cases h : ‖z‖ < 2 * a
    · simp only [if_pos h, mul_one]
      calc ENNReal.ofReal (‖x - z‖ ^ (-s)) * ENNReal.ofReal (nu a z)
          ≤ ENNReal.ofReal (‖x - z‖ ^ (-s)) * ENNReal.ofReal (1 / (a ^ 3 * ∫ y, bump y)) := by
            gcongr; exact nu_le a ha z
        _ = _ := mul_comm _ _
    · simp only [if_neg h, mul_zero]
      rw [hsupp z (not_lt.1 h), ENNReal.ofReal_zero, mul_zero]
  have hpt : ∀ u : Pos,
      ENNReal.ofReal (1 / (a ^ 3 * ∫ y, bump y)) * ENNReal.ofReal (‖x - (u + x)‖ ^ (-s)) *
        (if ‖u + x‖ < 2 * a then 1 else 0) ≤
      ENNReal.ofReal (1 / (a ^ 3 * ∫ y, bump y)) *
        (ENNReal.ofReal (‖u‖ ^ (-s)) * (if ‖u‖ < 6 * a then 1 else 0)) := by
    intro u
    have e1 : ‖x - (u + x)‖ = ‖u‖ := by rw [show x - (u + x) = -u by abel, norm_neg]
    rw [e1]
    by_cases h : ‖u + x‖ < 2 * a
    · have h' : ‖u‖ < 6 * a := by
        have := norm_sub_le (u + x) x
        rw [add_sub_cancel_right] at this
        linarith
      simp only [if_pos h, if_pos h', mul_one]
      exact le_refl _
    · simp only [if_neg h, mul_zero, zero_le]
  have hind : ∀ u : Pos, ENNReal.ofReal (‖u‖ ^ (-s)) * (if ‖u‖ < 6 * a then 1 else 0) =
      (Metric.ball (0 : Pos) (6 * a)).indicator (fun u => ENNReal.ofReal (‖u‖ ^ (-s))) u := by
    intro u
    by_cases h : ‖u‖ < 6 * a
    · simp [h, Set.indicator, mem_ball_zero_iff]
    · simp [h, Set.indicator, mem_ball_zero_iff]
  calc ∫⁻ z, ENNReal.ofReal (‖x - z‖ ^ (-s)) * ENNReal.ofReal (nu a z)
      ≤ ∫⁻ z, ENNReal.ofReal (1 / (a ^ 3 * ∫ y, bump y)) * ENNReal.ofReal (‖x - z‖ ^ (-s)) *
        (if ‖z‖ < 2 * a then 1 else 0) := lintegral_mono step1
    _ = ∫⁻ u, ENNReal.ofReal (1 / (a ^ 3 * ∫ y, bump y)) * ENNReal.ofReal (‖x - (u + x)‖ ^ (-s)) *
        (if ‖u + x‖ < 2 * a then 1 else 0) :=
        (lintegral_add_right_eq_self (fun z : Pos => ENNReal.ofReal (1 / (a ^ 3 * ∫ y, bump y)) *
          ENNReal.ofReal (‖x - z‖ ^ (-s)) * (if ‖z‖ < 2 * a then 1 else 0)) x).symm
    _ ≤ ∫⁻ u, ENNReal.ofReal (1 / (a ^ 3 * ∫ y, bump y)) *
        (ENNReal.ofReal (‖u‖ ^ (-s)) * (if ‖u‖ < 6 * a then 1 else 0)) := lintegral_mono hpt
    _ = ENNReal.ofReal (1 / (a ^ 3 * ∫ y, bump y)) *
        ∫⁻ u in Metric.ball (0 : Pos) (6 * a), ENNReal.ofReal (‖u‖ ^ (-s)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_congr (fun u => by rw [hind u]), lintegral_indicator measurableSet_ball]
    _ = _ := by
        rw [ball_rpow_lintegral hs (by linarith)]

/-- Far case, `‖x‖ ≥ 4a`: the kernel is at most `(2a)^(-s)` on the support of `ν_a`. -/
theorem conv_far (a : ℝ) (ha : 0 < a) (x : Pos) (hx : 4 * a ≤ ‖x‖) {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ z, ENNReal.ofReal (‖x - z‖ ^ (-s)) * ENNReal.ofReal (nu a z) ≤
      ENNReal.ofReal ((2 * a) ^ (-s)) := by
  obtain ⟨-, -, hnn, -, -, hsupp, -, hint, -, ⟨h10, -⟩⟩ := mollifier_facts a ha
  have step : ∀ z : Pos, ENNReal.ofReal (‖x - z‖ ^ (-s)) * ENNReal.ofReal (nu a z) ≤
      ENNReal.ofReal ((2 * a) ^ (-s)) * ENNReal.ofReal (nu a z) := by
    intro z
    by_cases h : ‖z‖ < 2 * a
    · have h1 : 2 * a ≤ ‖x - z‖ := by
        have := norm_sub_norm_le x z
        linarith
      have h2 : ENNReal.ofReal (‖x - z‖ ^ (-s)) ≤ ENNReal.ofReal ((2 * a) ^ (-s)) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (by linarith) h1 (by linarith))
      gcongr
    · rw [hsupp z (not_lt.1 h), ENNReal.ofReal_zero, mul_zero, mul_zero]
  calc ∫⁻ z, ENNReal.ofReal (‖x - z‖ ^ (-s)) * ENNReal.ofReal (nu a z)
      ≤ ∫⁻ z, ENNReal.ofReal ((2 * a) ^ (-s)) * ENNReal.ofReal (nu a z) := lintegral_mono step
    _ = ENNReal.ofReal ((2 * a) ^ (-s)) * ∫⁻ z, ENNReal.ofReal (nu a z) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal ((2 * a) ^ (-s)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun z => (hnn z).2),
          h10, ENNReal.ofReal_one, mul_one]

/-- Integrability from a finite lintegral bound. -/
theorem integrable_of_lintegral_ofReal {f : Pos → ℝ} (hm : Measurable f) (hnn : ∀ z, 0 ≤ f z)
    (hfin : ∫⁻ z, ENNReal.ofReal (f z) ≠ ⊤) : Integrable f := by
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  exact (lintegral_congr fun z => Real.enorm_eq_ofReal (hnn z)).trans_lt (lt_top_iff_ne_top.2 hfin)

/-- The constants of the convolution bounds (`I = ∫ bump`). -/
noncomputable def K1 : ℝ := 1 / 2 + 72 * Real.pi / ∫ y, bump y
noncomputable def K2 : ℝ := 1 / 4 + 24 * Real.pi / ∫ y, bump y

theorem K1_pos : 0 < K1 := by
  have := bump_integral_pos; unfold K1; positivity

theorem K2_pos : 0 < K2 := by
  have := bump_integral_pos; unfold K2; positivity

/-- Real inequality for the near case with `s = 1`. -/
theorem near_one_real (a : ℝ) (ha : 0 < a) :
    1 / (a ^ 3 * ∫ y, bump y) * (4 * Real.pi * (6 * a) ^ (3 - (1:ℝ)) / (3 - (1:ℝ))) ≤ K1 / a := by
  have hI := bump_integral_pos
  have e : 4 * Real.pi * (6 * a) ^ (3 - (1:ℝ)) / (3 - (1:ℝ)) = 72 * Real.pi * a ^ 2 := by
    rw [show (3:ℝ) - 1 = 2 by norm_num, Real.rpow_two]; ring
  rw [e]
  have e2 : 1 / (a ^ 3 * ∫ y, bump y) * (72 * Real.pi * a ^ 2) = (72 * Real.pi / ∫ y, bump y) / a := by
    field_simp
  rw [e2]
  unfold K1
  gcongr
  linarith

theorem near_two_real (a : ℝ) (ha : 0 < a) :
    1 / (a ^ 3 * ∫ y, bump y) * (4 * Real.pi * (6 * a) ^ (3 - (2:ℝ)) / (3 - (2:ℝ))) ≤
      K2 / a ^ 2 := by
  have hI := bump_integral_pos
  have e : 4 * Real.pi * (6 * a) ^ (3 - (2:ℝ)) / (3 - (2:ℝ)) = 24 * Real.pi * a := by
    rw [show (3:ℝ) - 2 = 1 by norm_num, Real.rpow_one]; ring
  rw [e]
  have e2 : 1 / (a ^ 3 * ∫ y, bump y) * (24 * Real.pi * a) = (24 * Real.pi / ∫ y, bump y) / a ^ 2 := by
    field_simp
  rw [e2]
  unfold K2
  gcongr
  linarith

/-- `ν`-weighted lintegral of `|x - ·|⁻¹`: bounded by `K1 / a`. -/
theorem phi_lintegral_le (a : ℝ) (ha : 0 < a) (x : Pos) :
    ∫⁻ z, ENNReal.ofReal (‖x - z‖ ^ (-(1:ℝ))) * ENNReal.ofReal (nu a z) ≤
      ENNReal.ofReal (K1 / a) := by
  have hI := bump_integral_pos
  have hM : 0 ≤ 1 / (a ^ 3 * ∫ y, bump y) := div_nonneg zero_le_one (mul_nonneg (pow_nonneg ha.le 3) hI.le)
  rcases lt_or_ge ‖x‖ (4 * a) with hx | hx
  · refine (conv_near a ha x hx (s := 1) (by norm_num)).trans ?_
    rw [← ENNReal.ofReal_mul hM]
    exact ENNReal.ofReal_le_ofReal (near_one_real a ha)
  · refine (conv_far a ha x hx (s := 1) (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.rpow_neg_one, show (2 * a)⁻¹ = (1 / 2) / a by field_simp]
    have hc : 0 ≤ 72 * Real.pi / ∫ y, bump y := div_nonneg (by positivity) hI.le
    unfold K1
    gcongr
    linarith

/-- `ν`-weighted lintegral of `|x - ·|⁻²`: bounded by `K2 / a²`. -/
theorem kx_lintegral_le (a : ℝ) (ha : 0 < a) (x : Pos) :
    ∫⁻ z, ENNReal.ofReal (‖x - z‖ ^ (-(2:ℝ)) * nu a z) ≤ ENNReal.ofReal (K2 / a ^ 2) := by
  have hI := bump_integral_pos
  have hM : 0 ≤ 1 / (a ^ 3 * ∫ y, bump y) := div_nonneg zero_le_one (mul_nonneg (pow_nonneg ha.le 3) hI.le)
  have e1 : ∫⁻ z, ENNReal.ofReal (‖x - z‖ ^ (-(2:ℝ)) * nu a z) =
      ∫⁻ z, ENNReal.ofReal (‖x - z‖ ^ (-(2:ℝ))) * ENNReal.ofReal (nu a z) :=
    lintegral_congr fun z => ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)
  rw [e1]
  rcases lt_or_ge ‖x‖ (4 * a) with hx | hx
  · refine (conv_near a ha x hx (s := 2) (by norm_num)).trans ?_
    rw [← ENNReal.ofReal_mul hM]
    exact ENNReal.ofReal_le_ofReal (near_two_real a ha)
  · refine (conv_far a ha x hx (s := 2) (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [rpow_neg_two (2 * a) (by positivity), show (2 * a)⁻¹ ^ 2 = 1 / 4 / a ^ 2 by field_simp; ring]
    have hc : 0 ≤ 24 * Real.pi / ∫ y, bump y := div_nonneg (by positivity) hI.le
    unfold K2
    gcongr
    linarith

theorem phi_rpow (a : ℝ) (x : Pos) :
    smoothGreen (.trap 1) a x = ∫ y, ‖x - y‖ ^ (-(1:ℝ)) * nu a y := by
  unfold smoothGreen
  congr 1
  funext y
  rw [Real.rpow_neg_one]
  rfl

theorem nu_measurable (a : ℝ) (ha : 0 < a) : Measurable (nu a) :=
  (mollifier_facts a ha).2.1.continuous.measurable

theorem phi_lint' (a : ℝ) (ha : 0 < a) (x : Pos) :
    ∫⁻ z, ENNReal.ofReal (‖x - z‖ ^ (-(1:ℝ)) * nu a z) ≤ ENNReal.ofReal (K1 / a) :=
  (le_of_eq (lintegral_congr fun z => ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _))).trans
    (phi_lintegral_le a ha x)

theorem phi_upper (a : ℝ) (ha : 0 < a) (x : Pos) :
    0 ≤ smoothGreen (.trap 1) a x ∧ smoothGreen (.trap 1) a x ≤ K1 / a := by
  have hnn : ∀ y : Pos, 0 ≤ ‖x - y‖ ^ (-(1:ℝ)) * nu a y := fun y =>
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) ((mollifier_facts a ha).2.2.1 y).2
  have hF : Measurable (fun y : Pos => ‖x - y‖ ^ (-(1:ℝ)) * nu a y) :=
    ((measurable_norm.comp (measurable_const.sub measurable_id)).pow_const _).mul (nu_measurable a ha)
  constructor
  · rw [phi_rpow]; exact integral_nonneg hnn
  · rw [phi_rpow, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn) hF.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg K1_pos.le ha.le) (phi_lint' a ha x)

theorem inv_diff_le (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    |A⁻¹ - B⁻¹| ≤ |A - B| * ((A⁻¹) ^ 2 + (B⁻¹) ^ 2) := by
  have key : A⁻¹ - B⁻¹ = (B - A) * (A⁻¹ * B⁻¹) := by field_simp
  rw [key, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ A⁻¹ * B⁻¹), abs_sub_comm B A]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  nlinarith [sq_nonneg (A⁻¹ - B⁻¹), mul_pos (inv_pos.2 hA) (inv_pos.2 hB)]

/-- Pointwise Lipschitz bound of the integrand off the two points `x`, `y`. -/
theorem phi_integrand_bound (a : ℝ) (ha : 0 < a) (x y z : Pos) (hzx : z ≠ x) (hzy : z ≠ y) :
    |‖x - z‖ ^ (-(1:ℝ)) * nu a z - ‖y - z‖ ^ (-(1:ℝ)) * nu a z| ≤
      ‖x - y‖ * (‖x - z‖ ^ (-(2:ℝ)) * nu a z + ‖y - z‖ ^ (-(2:ℝ)) * nu a z) := by
  have hA : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hzx))
  have hB : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hzy))
  have hν : 0 ≤ nu a z := ((mollifier_facts a ha).2.2.1 z).2
  have hAB : |‖x - z‖ - ‖y - z‖| ≤ ‖x - y‖ := by
    have := abs_norm_sub_norm_le (x - z) (y - z)
    rwa [sub_sub_sub_cancel_right] at this
  have hg : ‖x - z‖ ^ (-(1:ℝ)) * nu a z - ‖y - z‖ ^ (-(1:ℝ)) * nu a z =
      (‖x - z‖⁻¹ - ‖y - z‖⁻¹) * nu a z := by
    rw [Real.rpow_neg_one, Real.rpow_neg_one]; ring
  rw [hg, abs_mul, abs_of_nonneg hν, rpow_neg_two _ (norm_nonneg _), rpow_neg_two _ (norm_nonneg _)]
  have h1 := inv_diff_le _ _ hA hB
  have hsum : 0 ≤ (‖x - z‖⁻¹) ^ 2 + (‖y - z‖⁻¹) ^ 2 := by positivity
  calc |‖x - z‖⁻¹ - ‖y - z‖⁻¹| * nu a z
      ≤ (|‖x - z‖ - ‖y - z‖| * ((‖x - z‖⁻¹) ^ 2 + (‖y - z‖⁻¹) ^ 2)) * nu a z :=
        mul_le_mul_of_nonneg_right h1 hν
    _ ≤ (‖x - y‖ * ((‖x - z‖⁻¹) ^ 2 + (‖y - z‖⁻¹) ^ 2)) * nu a z := by gcongr
    _ = _ := by ring

/-- Lipschitz bound for `Φ_a`, with constant `2 K2 / a²`. -/
theorem phi_lip (a : ℝ) (ha : 0 < a) (x y : Pos) :
    |smoothGreen (.trap 1) a x - smoothGreen (.trap 1) a y| ≤ 2 * K2 / a ^ 2 * ‖x - y‖ := by
  have hnn : ∀ w z : Pos, 0 ≤ ‖w - z‖ ^ (-(1:ℝ)) * nu a z := fun w z =>
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) ((mollifier_facts a ha).2.2.1 z).2
  have hmeasF : ∀ w : Pos, Measurable (fun z : Pos => ‖w - z‖ ^ (-(1:ℝ)) * nu a z) := fun w =>
    ((measurable_norm.comp (measurable_const.sub measurable_id)).pow_const _).mul (nu_measurable a ha)
  have hmeasK : ∀ w : Pos, Measurable (fun z : Pos => ‖w - z‖ ^ (-(2:ℝ)) * nu a z) := fun w =>
    ((measurable_norm.comp (measurable_const.sub measurable_id)).pow_const _).mul (nu_measurable a ha)
  have hFint : ∀ w : Pos, Integrable (fun z : Pos => ‖w - z‖ ^ (-(1:ℝ)) * nu a z) := fun w =>
    integrable_of_lintegral_ofReal (hmeasF w) (hnn w)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (phi_lint' a ha w))
  have hae1 : ∀ᵐ z ∂(volume : Measure Pos), z ≠ x :=
    (measure_eq_zero_iff_ae_notMem.1 (measure_singleton x)).mono fun z hz => fun h => hz (h ▸ rfl)
  have hae2 : ∀ᵐ z ∂(volume : Measure Pos), z ≠ y :=
    (measure_eq_zero_iff_ae_notMem.1 (measure_singleton y)).mono fun z hz => fun h => hz (h ▸ rfl)
  have hg : Measurable (fun z : Pos => ‖x - z‖ ^ (-(1:ℝ)) * nu a z - ‖y - z‖ ^ (-(1:ℝ)) * nu a z) :=
    (hmeasF x).sub (hmeasF y)
  have hdiff : smoothGreen (.trap 1) a x - smoothGreen (.trap 1) a y =
      ∫ z, (‖x - z‖ ^ (-(1:ℝ)) * nu a z - ‖y - z‖ ^ (-(1:ℝ)) * nu a z) := by
    rw [phi_rpow, phi_rpow, integral_sub (hFint x) (hFint y)]
  have hlint : ∫⁻ z, ENNReal.ofReal |‖x - z‖ ^ (-(1:ℝ)) * nu a z - ‖y - z‖ ^ (-(1:ℝ)) * nu a z| ≤
      ENNReal.ofReal (‖x - y‖ * (K2 / a ^ 2 + K2 / a ^ 2)) := by
    have hpt : ∀ᵐ z ∂(volume : Measure Pos),
        ENNReal.ofReal |‖x - z‖ ^ (-(1:ℝ)) * nu a z - ‖y - z‖ ^ (-(1:ℝ)) * nu a z| ≤
        ENNReal.ofReal ‖x - y‖ * (ENNReal.ofReal (‖x - z‖ ^ (-(2:ℝ)) * nu a z) +
          ENNReal.ofReal (‖y - z‖ ^ (-(2:ℝ)) * nu a z)) := by
      filter_upwards [hae1, hae2] with z h1 h2
      rw [← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) ((mollifier_facts a ha).2.2.1 z).2)
        (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) ((mollifier_facts a ha).2.2.1 z).2),
        ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (phi_integrand_bound a ha x y z h1 h2)
    calc ∫⁻ z, ENNReal.ofReal |‖x - z‖ ^ (-(1:ℝ)) * nu a z - ‖y - z‖ ^ (-(1:ℝ)) * nu a z|
        ≤ ∫⁻ z, ENNReal.ofReal ‖x - y‖ * (ENNReal.ofReal (‖x - z‖ ^ (-(2:ℝ)) * nu a z) +
          ENNReal.ofReal (‖y - z‖ ^ (-(2:ℝ)) * nu a z)) := lintegral_mono_ae hpt
      _ = ENNReal.ofReal ‖x - y‖ * ((∫⁻ z, ENNReal.ofReal (‖x - z‖ ^ (-(2:ℝ)) * nu a z)) +
          (∫⁻ z, ENNReal.ofReal (‖y - z‖ ^ (-(2:ℝ)) * nu a z))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          exact lintegral_add_left (hmeasK x).ennreal_ofReal _
      _ ≤ ENNReal.ofReal ‖x - y‖ * (ENNReal.ofReal (K2 / a ^ 2) + ENNReal.ofReal (K2 / a ^ 2)) := by
          have hk := add_le_add (kx_lintegral_le a ha x) (kx_lintegral_le a ha y)
          gcongr
      _ = ENNReal.ofReal (‖x - y‖ * (K2 / a ^ 2 + K2 / a ^ 2)) := by
          rw [← ENNReal.ofReal_add (div_nonneg K2_pos.le (sq_nonneg a)) (div_nonneg K2_pos.le (sq_nonneg a)),
            ← ENNReal.ofReal_mul (norm_nonneg _)]
  have hV : 0 ≤ ‖x - y‖ * (K2 / a ^ 2 + K2 / a ^ 2) :=
    mul_nonneg (norm_nonneg _) (by have := K2_pos; positivity)
  rw [hdiff]
  calc |∫ z, (‖x - z‖ ^ (-(1:ℝ)) * nu a z - ‖y - z‖ ^ (-(1:ℝ)) * nu a z)|
      ≤ ∫ z, |‖x - z‖ ^ (-(1:ℝ)) * nu a z - ‖y - z‖ ^ (-(1:ℝ)) * nu a z| := by
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_integral_norm _).trans (le_of_eq (by simp only [Real.norm_eq_abs]))
    _ = (∫⁻ z, ENNReal.ofReal |‖x - z‖ ^ (-(1:ℝ)) * nu a z - ‖y - z‖ ^ (-(1:ℝ)) * nu a z|).toReal :=
        integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun z => abs_nonneg _)
          (continuous_abs.measurable.comp hg).aestronglyMeasurable
    _ ≤ ‖x - y‖ * (K2 / a ^ 2 + K2 / a ^ 2) := ENNReal.toReal_le_of_le_ofReal hV hlint
    _ = 2 * K2 / a ^ 2 * ‖x - y‖ := by ring

theorem sk_phi_bounds : ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 →
    (∀ x, 0 ≤ smoothGreen (.trap 1) a x ∧ smoothGreen (.trap 1) a x ≤ C / a) ∧
    ∀ x y, |smoothGreen (.trap 1) a x - smoothGreen (.trap 1) a y| ≤ C / a^2 * ‖x - y‖ := by
  refine ⟨K1 + 2 * K2, by have := K1_pos; have := K2_pos; linarith, fun a ha _ => ⟨fun x => ?_, fun x y => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := phi_upper a ha x
    refine ⟨h1, h2.trans ?_⟩
    have := K2_pos
    gcongr
    linarith
  · refine (phi_lip a ha x y).trans ?_
    have := K1_pos
    gcongr
    linarith

/-! ### Trap case -/

theorem trap_dist (ω : ℝ) (x : Pos) : distance (.trap ω) x 0 = ‖x‖ := by
  simp [distance]

theorem minmax_id (t n : ℝ) : min t n + max (t - n) 0 = t := by
  rcases le_total t n with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

/-- SK1: closed form of `hKernel` on the trap. -/
theorem sk_hKernel_trap_eq (ω : ℝ) (a : ℝ) (N : ℕ) (hN : 1 ≤ N) (x : Pos) :
    hKernel (.trap ω) a N x =
      (if x = 0 then (N : ℝ) else min (1 / ‖x‖) N) - smoothGreen (.trap 1) a x := by
  have hq : (q N)⁻¹ = (N : ℝ) := by simp [q]
  by_cases hx : x = 0
  · subst hx
    simp [hKernel, trap_dist, hq]
  · have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have hmm := minmax_id ‖x‖⁻¹ (N : ℝ)
    simp only [hKernel, jKernel, shortGreen, euclidH, trap_dist, hq, hx, hr, invRadius,
      if_false, one_div, ite_false, not_false_eq_true]
    linarith

theorem phi_even (a : ℝ) (ha : 0 < a) (x : Pos) :
    smoothGreen (.trap 1) a (-x) = smoothGreen (.trap 1) a x := by
  have key : ∫ y : Pos, ‖-x - -y‖ ^ (-(1:ℝ)) * nu a (-y) = ∫ y : Pos, ‖-x - y‖ ^ (-(1:ℝ)) * nu a y :=
    integral_neg_eq_self (fun y : Pos => ‖-x - y‖ ^ (-(1:ℝ)) * nu a y) volume
  rw [phi_rpow, phi_rpow, ← key]
  congr 1
  funext y
  have hν : nu a (-y) = nu a y := ((mollifier_facts a ha).2.2.2.1 (-y) y (by rw [norm_neg])).2
  rw [show -x - -y = -(x - y) by abel, norm_neg, hν]

theorem gmax_eq (n : ℝ) (hn : 0 < n) (x : Pos) :
    (if x = 0 then n else min (1 / ‖x‖) n) = (max ‖x‖ (1 / n))⁻¹ := by
  by_cases hx : x = 0
  · subst hx
    rw [if_pos rfl, norm_zero, max_eq_right (le_of_lt (one_div_pos.2 hn)), one_div, inv_inv]
  · rw [if_neg hx]
    have ht : 0 < ‖x‖ := norm_pos_iff.2 hx
    rcases le_total ‖x‖ (1 / n) with h | h
    · have hmin : min (1 / ‖x‖) n = n :=
        min_eq_right ((le_div_iff₀ ht).2 (by linarith [(le_div_iff₀ hn).1 h]))
      rw [hmin, max_eq_right h, one_div, inv_inv]
    · have hle : 1 / ‖x‖ ≤ n := (div_le_iff₀ ht).2 (by linarith [(div_le_iff₀ hn).1 h])
      rw [min_eq_left hle, max_eq_left h, one_div]

theorem G_lip (n : ℝ) (hn : 1 ≤ n) (x y : Pos) :
    |(max ‖x‖ (1 / n))⁻¹ - (max ‖y‖ (1 / n))⁻¹| ≤ ‖x - y‖ * (2 * n ^ 2) := by
  have hc : 0 < 1 / n := one_div_pos.2 (by linarith)
  have hAx : 1 / n ≤ max ‖x‖ (1 / n) := le_max_right _ _
  have hAy : 1 / n ≤ max ‖y‖ (1 / n) := le_max_right _ _
  have hpx : 0 < max ‖x‖ (1 / n) := lt_of_lt_of_le hc hAx
  have hpy : 0 < max ‖y‖ (1 / n) := lt_of_lt_of_le hc hAy
  have hbx : (max ‖x‖ (1 / n))⁻¹ ≤ n := by
    calc (max ‖x‖ (1 / n))⁻¹ ≤ (1 / n)⁻¹ := inv_anti₀ hc hAx
      _ = n := by rw [one_div, inv_inv]
  have hby : (max ‖y‖ (1 / n))⁻¹ ≤ n := by
    calc (max ‖y‖ (1 / n))⁻¹ ≤ (1 / n)⁻¹ := inv_anti₀ hc hAy
      _ = n := by rw [one_div, inv_inv]
  have hx0 : 0 ≤ (max ‖x‖ (1 / n))⁻¹ := (inv_pos.2 hpx).le
  have hy0 : 0 ≤ (max ‖y‖ (1 / n))⁻¹ := (inv_pos.2 hpy).le
  have hd : |max ‖x‖ (1 / n) - max ‖y‖ (1 / n)| ≤ ‖x - y‖ :=
    (abs_max_sub_max_le_abs _ _ _).trans (abs_norm_sub_norm_le x y)
  have h1 := inv_diff_le (max ‖x‖ (1 / n)) (max ‖y‖ (1 / n)) hpx hpy
  have hS : (max ‖x‖ (1 / n))⁻¹ ^ 2 + (max ‖y‖ (1 / n))⁻¹ ^ 2 ≤ n ^ 2 + n ^ 2 := by
    nlinarith
  calc |(max ‖x‖ (1 / n))⁻¹ - (max ‖y‖ (1 / n))⁻¹|
      ≤ |max ‖x‖ (1 / n) - max ‖y‖ (1 / n)| *
          ((max ‖x‖ (1 / n))⁻¹ ^ 2 + (max ‖y‖ (1 / n))⁻¹ ^ 2) := h1
    _ ≤ ‖x - y‖ * (n ^ 2 + n ^ 2) :=
        mul_le_mul hd hS (by positivity) (norm_nonneg _)
    _ = ‖x - y‖ * (2 * n ^ 2) := by ring

/-- Clauses of `split_kernel` on the trap, for a fixed `N` large relative to `a`. -/
theorem trap_split_props (ω a : ℝ) (ha : 0 < a) (ha' : a < 1/16) (Cφ : ℝ)
    (hup : ∀ x : Pos, 0 ≤ smoothGreen (.trap 1) a x ∧ smoothGreen (.trap 1) a x ≤ Cφ / a)
    (hlip : ∀ x y : Pos, |smoothGreen (.trap 1) a x - smoothGreen (.trap 1) a y| ≤
      Cφ / a ^ 2 * ‖x - y‖)
    (N : ℕ) (hN : 2 ≤ N) (hA1 : Cφ / a ≤ N) (hA2 : Cφ / a ^ 2 ≤ N) (hA3 : 1 / (2 * a) ≤ N) :
    Measurable (hKernel (.trap ω) a N) ∧ Measurable (jKernel (.trap ω) N) ∧
    (∀ x, hKernel (.trap ω) a N (-x) = hKernel (.trap ω) a N x) ∧
    (∀ x, 0 ≤ hKernel (.trap ω) a N x ∧ q N * hKernel (.trap ω) a N x ≤ 1) ∧
    (∀ x, 0 ≤ jKernel (.trap ω) N x) ∧
    (∀ x ∉ singularSet (.trap ω), hKernel (.trap ω) a N x ≤ shortGreen (.trap ω) a x ∧
      shortGreen (.trap ω) a x = hKernel (.trap ω) a N x + jKernel (.trap ω) N x) ∧
    (∀ x, 2 * a ≤ distance (.trap ω) x 0 → hKernel (.trap ω) a N x = 0) ∧
    (∀ x y, |hKernel (.trap ω) a N x - hKernel (.trap ω) a N y| ≤ 3 * (N : ℝ) ^ 2 * ‖x - y‖) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hE⟩ := mollifier_facts a ha
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := by linarith
  have hform : ∀ x, hKernel (.trap ω) a N x =
      (max ‖x‖ (1 / (N : ℝ)))⁻¹ - smoothGreen (.trap 1) a x := by
    intro x
    rw [sk_hKernel_trap_eq ω a N (by omega) x, gmax_eq _ hNpos x]
  have hL : ∀ x y : Pos, |hKernel (.trap ω) a N x - hKernel (.trap ω) a N y| ≤
      3 * (N : ℝ) ^ 2 * ‖x - y‖ := by
    intro x y
    rw [hform x, hform y]
    have h1 := abs_le.1 (G_lip (N : ℝ) hN1 x y)
    have h2 := abs_le.1 (hlip x y)
    have h3 : Cφ / a ^ 2 * ‖x - y‖ ≤ (N : ℝ) * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right hA2 (norm_nonneg _)
    have h4 : (N : ℝ) * ‖x - y‖ ≤ (N : ℝ) ^ 2 * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
    apply abs_le.2
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hcont : Continuous (hKernel (.trap ω) a N) :=
    (LipschitzWith.of_dist_le' (K := 3 * (N : ℝ) ^ 2) (fun x y => by
      rw [Real.dist_eq, dist_eq_norm]; exact hL x y)).continuous
  have hPhiLe : ∀ x : Pos, smoothGreen (.trap 1) a x ≤ (if x = 0 then (N : ℝ) else min (1 / ‖x‖) N) := by
    intro x
    by_cases hx : x = 0
    · rw [if_pos hx]; exact (hup x).2.trans hA1
    · rw [if_neg hx]
      have hEx := (hE x).1
      unfold euclidH at hEx
      rw [if_neg hx] at hEx
      have e : (1 : ℝ) / ‖x‖ = ‖x‖⁻¹ := one_div _
      exact le_min (by simp only [invRadius] at hEx; linarith) ((hup x).2.trans hA1)
  have hGle : ∀ x : Pos, (if x = 0 then (N : ℝ) else min (1 / ‖x‖) N) ≤ N := by
    intro x
    by_cases hx : x = 0
    · rw [if_pos hx]
    · rw [if_neg hx]; exact min_le_right _ _
  have hq : q N * (N : ℝ) = 1 := by
    unfold q; field_simp
  have hqpos : 0 ≤ q N := by unfold q; positivity
  refine ⟨hcont.measurable, jKernel_measurable _ N, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [sk_hKernel_trap_eq ω a N (by omega) (-x), sk_hKernel_trap_eq ω a N (by omega) x,
      phi_even a ha x]
    simp only [neg_eq_zero, norm_neg]
  · intro x
    have hG := hGle x
    have hP := hPhiLe x
    rw [sk_hKernel_trap_eq ω a N (by omega) x]
    refine ⟨by linarith, ?_⟩
    have hPnn := (hup x).1
    have hle : (if x = 0 then (N : ℝ) else min (1 / ‖x‖) N) - smoothGreen (.trap 1) a x ≤ N := by
      linarith
    calc q N * ((if x = 0 then (N : ℝ) else min (1 / ‖x‖) N) - smoothGreen (.trap 1) a x)
        ≤ q N * N := mul_le_mul_of_nonneg_left hle hqpos
      _ = 1 := hq
  · intro x
    unfold jKernel
    exact le_max_right _ _
  · intro x hx
    have hx0 : x ≠ 0 := fun h => hx (by simp [singularSet, h])
    have hs : shortGreen (.trap ω) a x = ‖x‖⁻¹ - smoothGreen (.trap 1) a x := by
      simp [shortGreen, euclidH, invRadius, hx0]
    have hj : jKernel (.trap ω) N x = max (‖x‖⁻¹ - N) 0 := by
      unfold jKernel
      rw [trap_dist, one_div, show (q N)⁻¹ = (N : ℝ) by simp [q]]
    have hmm := minmax_id ‖x‖⁻¹ (N : ℝ)
    have hmx := le_max_right (‖x‖⁻¹ - N) 0
    rw [sk_hKernel_trap_eq ω a N (by omega) x, if_neg hx0, hs, hj, one_div] at *
    constructor
    · linarith
    · linarith
  · intro x hx
    rw [trap_dist] at hx
    have hx0 : x ≠ 0 := fun h => by
      rw [h, norm_zero] at hx; linarith
    have hE2 := (hE x).2.2 (by simpa [trap_dist] using hx)
    unfold euclidH at hE2
    rw [if_neg hx0] at hE2
    have hle : 1 / ‖x‖ ≤ (N : ℝ) := by
      have ha2 : 0 < 2 * a := by linarith
      exact (one_div_le_one_div_of_le ha2 hx).trans hA3
    rw [sk_hKernel_trap_eq ω a N (by omega) x, if_neg hx0, min_eq_left hle]
    simp only [invRadius] at hE2
    have e : (1 : ℝ) / ‖x‖ = ‖x‖⁻¹ := one_div _
    linarith
  · intro x y
    exact hL x y

theorem sk_trap : ∃ C : ℝ, 0 < C ∧ ∀ ω : ℝ, 0 < ω → ∀ a : ℝ, 0 < a → a < 1/16 →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Measurable (hKernel (.trap ω) a N) ∧ Measurable (jKernel (.trap ω) N) ∧
      (∀ x, hKernel (.trap ω) a N (-x) = hKernel (.trap ω) a N x) ∧
      (∀ x, 0 ≤ hKernel (.trap ω) a N x ∧ q N * hKernel (.trap ω) a N x ≤ 1) ∧
      (∀ x, 0 ≤ jKernel (.trap ω) N x) ∧
      (∀ x ∉ singularSet (.trap ω), hKernel (.trap ω) a N x ≤ shortGreen (.trap ω) a x ∧
        shortGreen (.trap ω) a x = hKernel (.trap ω) a N x + jKernel (.trap ω) N x) ∧
      (∀ x, 2 * a ≤ distance (.trap ω) x 0 → hKernel (.trap ω) a N x = 0) ∧
      (∀ x y, |hKernel (.trap ω) a N x - hKernel (.trap ω) a N y| ≤ C * (N : ℝ) ^ 2 * ‖x - y‖) := by
  refine ⟨3, by norm_num, fun ω _ a ha ha' => ?_⟩
  obtain ⟨Cφ, hCφ, hφ⟩ := sk_phi_bounds
  obtain ⟨hup, hlip⟩ := hφ a ha ha'
  have hc1 : Cφ ≤ Cφ + 1 := by linarith
  have p1 : 0 ≤ (Cφ + 1) / a ^ 2 := div_nonneg (by linarith) (sq_nonneg a)
  have p2 : 0 ≤ (Cφ + 1) / a := div_nonneg (by linarith) ha.le
  have t1 : Cφ / a ≤ (Cφ + 1) / a := div_le_div_of_nonneg_right hc1 ha.le
  have t2 : Cφ / a ^ 2 ≤ (Cφ + 1) / a ^ 2 := div_le_div_of_nonneg_right hc1 (sq_nonneg a)
  have t3 : 1 / (2 * a) ≤ 1 / a := one_div_le_one_div_of_le ha (by linarith)
  have t4 : (0:ℝ) ≤ 1 / a := by positivity
  refine ⟨⌈(Cφ + 1) / a ^ 2 + (Cφ + 1) / a + 1 / a⌉₊, fun N hN hN2 => ?_⟩
  have hM : (⌈(Cφ + 1) / a ^ 2 + (Cφ + 1) / a + 1 / a⌉₊ : ℝ) ≤ N := by exact_mod_cast hN
  have hMc := Nat.le_ceil ((Cφ + 1) / a ^ 2 + (Cφ + 1) / a + 1 / a)
  have hNM : (Cφ + 1) / a ^ 2 + (Cφ + 1) / a + 1 / a ≤ (N : ℝ) := hMc.trans hM
  have hA3 : 1 / (2 * a) ≤ N := t3.trans (by linarith)
  have hA1 : Cφ / a ≤ N := t1.trans (by linarith)
  have hA2 : Cφ / a ^ 2 ≤ N := t2.trans (by linarith)
  exact trap_split_props ω a ha ha' Cφ hup hlip N hN2 hA1 hA2 hA3

/-! ### Torus case -/

theorem intVec_neg (k : Fin 3 → ℤ) : intVec (-k) = -intVec k := by
  ext i; simp [intVec]

theorem intVec_sub (k k' : Fin 3 → ℤ) : intVec k - intVec k' = intVec (k - k') := by
  ext i; simp [intVec]

theorem norm_intVec_ge_one (m : Fin 3 → ℤ) (hm : m ≠ 0) : 1 ≤ ‖intVec m‖ := by
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hm (funext h)
  have h1 : (1 : ℝ) ≤ |(m i : ℝ)| := by
    have : (1 : ℤ) ≤ |m i| := Int.one_le_abs hi
    exact_mod_cast this
  have h2 := PiLp.norm_apply_le (intVec m) i
  have h3 : ‖intVec m i‖ = |(m i : ℝ)| := by simp [intVec]
  linarith

theorem intVec_sep (x : Pos) (m k : Fin 3 → ℤ) (hk : k ≠ m)
    (hmin : ‖x + intVec m‖ ≤ ‖x + intVec k‖) : 1 / 2 ≤ ‖x + intVec k‖ := by
  have h1 := norm_intVec_ge_one (k - m) (sub_ne_zero.2 hk)
  have e : intVec (k - m) = (x + intVec k) - (x + intVec m) := by
    rw [← intVec_sub]; abel
  have h2 := norm_sub_le (x + intVec k) (x + intVec m)
  rw [← e] at h2
  linarith

theorem trap_far_zero (a : ℝ) (ha : 0 < a) (ha' : a < 1/16) (N : ℕ) (hN : 2 ≤ N) (z : Pos)
    (hz : 1 / 2 ≤ ‖z‖) : hKernel (.trap 1) a N z = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hE⟩ := mollifier_facts a ha
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; linarith
  have h2a : 2 * a ≤ ‖z‖ := by linarith
  have hEz := (hE z).2.2 h2a
  unfold euclidH at hEz
  rw [if_neg hz0] at hEz
  simp only [invRadius] at hEz
  have hN1 : 1 / ‖z‖ ≤ (N : ℝ) := by
    have h3 : (1 : ℝ) / ‖z‖ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h4 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [sk_hKernel_trap_eq 1 a N (by omega) z, if_neg hz0, min_eq_left hN1]
  have e : (1 : ℝ) / ‖z‖ = ‖z‖⁻¹ := one_div _
  linarith

theorem torus_min_exists (x : Pos) : ∃ m : Fin 3 → ℤ, distance .torus x 0 = ‖x + intVec m‖ ∧
    ∀ k : Fin 3 → ℤ, ‖x + intVec m‖ ≤ ‖x + intVec k‖ := by
  obtain ⟨k₀, hk₀, hd, hmin⟩ := GreenProofs.ga_distance_attained x 0
  have hl : ∀ k ∈ lattice, ∃ m : Fin 3 → ℤ, k = intVec m := by
    intro k hk
    have hk' : ∀ i, ∃ n : ℤ, k i = n := hk
    choose m hm using hk'
    exact ⟨m, by ext i; simp [intVec, hm i]⟩
  obtain ⟨m₀, hm₀⟩ := hl k₀ hk₀
  have e : ‖x + intVec m₀‖ = distance .torus x 0 := by rw [hd, sub_zero, hm₀]
  refine ⟨m₀, e.symm, fun k => ?_⟩
  have hk : intVec k ∈ lattice := fun i => ⟨k i, by simp [intVec]⟩
  have h := hmin (intVec k) hk
  rw [sub_zero] at h
  rw [e]
  exact h

theorem euclid_split (a : ℝ) (N : ℕ) (hN : 1 ≤ N) (x : Pos) (hx : x ≠ 0) :
    euclidH a x = hKernel (.trap 1) a N x + max (‖x‖⁻¹ - N) 0 := by
  rw [sk_hKernel_trap_eq 1 a N hN x, if_neg hx]
  unfold euclidH
  rw [if_neg hx]
  simp only [invRadius]
  have hmm := minmax_id ‖x‖⁻¹ (N : ℝ)
  simp only [one_div] at *
  linarith

theorem torus_pieces (a : ℝ) (ha : 0 < a) (ha' : a < 1/16) (N : ℕ) (hN : 2 ≤ N) (x : Pos)
    (m : Fin 3 → ℤ) (hd : distance .torus x 0 = ‖x + intVec m‖)
    (hmin : ∀ k : Fin 3 → ℤ, ‖x + intVec m‖ ≤ ‖x + intVec k‖) :
    shortGreen .torus a x = euclidH a (x + intVec m) ∧
    jKernel .torus N x = max (‖x + intVec m‖⁻¹ - N) 0 ∧
    hKernel .torus a N x = hKernel (.trap 1) a N (x + intVec m) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hE⟩ := mollifier_facts a ha
  have hzero : ∀ k, k ≠ m → euclidH a (x + intVec k) = 0 := by
    intro k hk
    have h1 := intVec_sep x m k hk (hmin k)
    exact (hE _).2.2 (by linarith)
  have hsg : shortGreen .torus a x = euclidH a (x + intVec m) := by
    simp only [shortGreen]
    exact tsum_eq_single m hzero
  have hjk : jKernel .torus N x = max (‖x + intVec m‖⁻¹ - N) 0 := by
    unfold jKernel
    rw [hd, one_div, show (q N)⁻¹ = (N : ℝ) by simp [q]]
  refine ⟨hsg, hjk, ?_⟩
  rw [sk_hKernel_trap_eq 1 a N (by omega) (x + intVec m)]
  unfold hKernel
  rw [hd]
  by_cases h0 : ‖x + intVec m‖ = 0
  · have hz : x + intVec m = 0 := norm_eq_zero.1 h0
    rw [if_pos h0, if_pos hz, hz, show (q N)⁻¹ = (N : ℝ) by simp [q]]
  · have hz' : x + intVec m ≠ 0 := fun h => h0 (by rw [h, norm_zero])
    rw [if_neg h0, if_neg hz', hsg, hjk]
    have es := euclid_split a N (by omega) (x + intVec m) hz'
    unfold euclidH at *
    rw [if_neg hz']
    simp only [invRadius, one_div] at *
    have hmm := minmax_id ‖x + intVec m‖⁻¹ (N : ℝ)
    linarith

theorem sk_torus_periodise (a : ℝ) (ha : 0 < a) (ha' : a < 1/16) (N : ℕ) (hN : 2 ≤ N) (x : Pos) :
    hKernel .torus a N x = ∑' k : Fin 3 → ℤ, hKernel (.trap 1) a N (x + intVec k) := by
  obtain ⟨m, hd, hmin⟩ := torus_min_exists x
  have hz : ∀ k, k ≠ m → hKernel (.trap 1) a N (x + intVec k) = 0 := fun k hk =>
    trap_far_zero a ha ha' N hN _ (intVec_sep x m k hk (hmin k))
  rw [(torus_pieces a ha ha' N hN x m hd hmin).2.2, tsum_eq_single m hz]

theorem le_of_q_mul_le (N : ℕ) (hN : 0 < N) (v : ℝ) (h : q N * v ≤ 1) : v ≤ N := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast hN
  unfold q at h
  calc v = (N : ℝ) * ((N : ℝ)⁻¹ * v) := by field_simp
    _ ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left h hNp.le
    _ = N := mul_one _

theorem thresh (Cφ a : ℝ) (ha : 0 < a) (hC : 0 ≤ Cφ) :
    ∃ M : ℝ, ∀ N : ℕ, M ≤ N → Cφ / a ≤ N ∧ Cφ / a ^ 2 ≤ N ∧ 1 / (2 * a) ≤ N := by
  have hc1 : Cφ ≤ Cφ + 1 := by linarith
  have p1 : 0 ≤ (Cφ + 1) / a ^ 2 := div_nonneg (by linarith) (sq_nonneg a)
  have p2 : 0 ≤ (Cφ + 1) / a := div_nonneg (by linarith) ha.le
  have t1 : Cφ / a ≤ (Cφ + 1) / a := div_le_div_of_nonneg_right hc1 ha.le
  have t2 : Cφ / a ^ 2 ≤ (Cφ + 1) / a ^ 2 := div_le_div_of_nonneg_right hc1 (sq_nonneg a)
  have t3 : 1 / (2 * a) ≤ 1 / a := one_div_le_one_div_of_le ha (by linarith)
  have t4 : (0 : ℝ) ≤ 1 / a := by positivity
  refine ⟨(Cφ + 1) / a ^ 2 + (Cφ + 1) / a + 1 / a, fun N hN => ⟨?_, ?_, ?_⟩⟩
  · linarith
  · linarith
  · linarith

theorem sk_torus : ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Measurable (hKernel .torus a N) ∧ Measurable (jKernel .torus N) ∧
      (∀ x, hKernel .torus a N (-x) = hKernel .torus a N x) ∧
      (∀ x, 0 ≤ hKernel .torus a N x ∧ q N * hKernel .torus a N x ≤ 1) ∧
      (∀ x, 0 ≤ jKernel .torus N x) ∧
      (∀ x ∉ singularSet .torus, hKernel .torus a N x ≤ shortGreen .torus a x ∧
        shortGreen .torus a x = hKernel .torus a N x + jKernel .torus N x) ∧
      (∀ x, 2 * a ≤ distance .torus x 0 → hKernel .torus a N x = 0) ∧
      (∀ x y, |hKernel .torus a N x - hKernel .torus a N y| ≤ C * (N : ℝ) ^ 2 * ‖x - y‖) := by
  refine ⟨3, by norm_num, fun a ha ha' => ?_⟩
  obtain ⟨Cφ, hCφ, hφ⟩ := sk_phi_bounds
  obtain ⟨hup, hlip⟩ := hφ a ha ha'
  obtain ⟨M, hM⟩ := thresh Cφ a ha hCφ.le
  refine ⟨⌈M⌉₊, fun N hN hN2 => ?_⟩
  have hMN : M ≤ N := (Nat.le_ceil M).trans (by exact_mod_cast hN)
  obtain ⟨hA1, hA2, hA3⟩ := hM N hMN
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  obtain ⟨-, -, hFev, hFb, -, -, hFzero, hFL⟩ :=
    trap_split_props 1 a ha ha' Cφ hup hlip N hN2 hA1 hA2 hA3
  have hFz : ∀ z : Pos, 2 * a ≤ ‖z‖ → hKernel (.trap 1) a N z = 0 :=
    fun z hz => hFzero z (by rw [trap_dist]; exact hz)
  have hbd : ∀ z : Pos, 0 ≤ hKernel .torus a N z ∧ hKernel .torus a N z ≤ N := by
    intro z
    obtain ⟨m, hd, hmin⟩ := torus_min_exists z
    rw [(torus_pieces a ha ha' N hN2 z m hd hmin).2.2]
    obtain ⟨h1, h2⟩ := hFb (z + intVec m)
    exact ⟨h1, le_of_q_mul_le N (by omega) _ h2⟩
  have hL : ∀ x y : Pos, |hKernel .torus a N x - hKernel .torus a N y| ≤
      3 * (N : ℝ) ^ 2 * ‖x - y‖ := by
    intro x y
    by_cases hδ : ‖x - y‖ ≤ 1 / 4
    · obtain ⟨m, hd, hmin⟩ := torus_min_exists x
      rw [(torus_pieces a ha ha' N hN2 x m hd hmin).2.2]
      have hy : hKernel .torus a N y = hKernel (.trap 1) a N (y + intVec m) := by
        rw [sk_torus_periodise a ha ha' N hN2 y]
        refine tsum_eq_single m (fun k hk => hFz _ ?_)
        have h1 := intVec_sep x m k hk (hmin k)
        have h2 := norm_sub_norm_le (x + intVec k) (y + intVec k)
        rw [show x + intVec k - (y + intVec k) = x - y by abel] at h2
        linarith
      rw [hy]
      have := hFL (x + intVec m) (y + intVec m)
      rw [show x + intVec m - (y + intVec m) = x - y by abel] at this
      exact this
    · push_neg at hδ
      obtain ⟨h1, h2⟩ := hbd x
      obtain ⟨h3, h4⟩ := hbd y
      have h5 : 3 * (N : ℝ) ^ 2 * (1 / 4) ≤ 3 * (N : ℝ) ^ 2 * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left hδ.le (by positivity)
      have h6 : (N : ℝ) ≤ 3 * (N : ℝ) ^ 2 * (1 / 4) := by nlinarith
      exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨?_, jKernel_measurable _ N, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (LipschitzWith.of_dist_le' (K := 3 * (N : ℝ) ^ 2) (fun x y => by
      rw [Real.dist_eq, dist_eq_norm]; exact hL x y)).continuous.measurable
  · intro x
    rw [sk_torus_periodise a ha ha' N hN2 (-x), sk_torus_periodise a ha ha' N hN2 x]
    have hk : ∀ k : Fin 3 → ℤ, hKernel (.trap 1) a N (-x + intVec k) =
        hKernel (.trap 1) a N (x + intVec (-k)) := by
      intro k
      rw [intVec_neg, ← hFev (x + -intVec k)]
      congr 1
      abel
    simp only [hk]
    exact (Equiv.neg _).tsum_eq (fun k => hKernel (.trap 1) a N (x + intVec k))
  · intro x
    obtain ⟨m, hd, hmin⟩ := torus_min_exists x
    rw [(torus_pieces a ha ha' N hN2 x m hd hmin).2.2]
    exact hFb _
  · intro x
    unfold jKernel
    exact le_max_right _ _
  · intro x hx
    obtain ⟨m, hd, hmin⟩ := torus_min_exists x
    have hd0 : ‖x + intVec m‖ ≠ 0 := by
      intro h0
      apply hx
      have hxl : x = -intVec m := eq_neg_of_add_eq_zero_left (norm_eq_zero.1 h0)
      show x ∈ lattice
      rw [hxl]
      intro i
      exact ⟨-m i, by simp [intVec]⟩
    have hz' : x + intVec m ≠ 0 := fun h => hd0 (by rw [h, norm_zero])
    obtain ⟨hsg, hjk, hK⟩ := torus_pieces a ha ha' N hN2 x m hd hmin
    have es := euclid_split a N (by omega) (x + intVec m) hz'
    have hj := le_max_right (‖x + intVec m‖⁻¹ - (N : ℝ)) 0
    constructor
    · rw [hK, hsg, es]
      linarith
    · rw [hsg, es, hK, hjk]
  · intro x hx
    obtain ⟨m, hd, hmin⟩ := torus_min_exists x
    have hx' : 2 * a ≤ ‖x + intVec m‖ := by rw [← hd]; exact hx
    rw [(torus_pieces a ha ha' N hN2 x m hd hmin).2.2]
    exact hFz _ hx'
  · exact hL

theorem split_kernel_proof (g : Geometry) (hg : ValidGeometry g) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → a < 1/16 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Measurable (hKernel g a N) ∧ Measurable (jKernel g N) ∧
      (∀ x, hKernel g a N (-x) = hKernel g a N x) ∧
      (∀ x, 0 ≤ hKernel g a N x ∧ q N * hKernel g a N x ≤ 1) ∧
      (∀ x, 0 ≤ jKernel g N x) ∧
      (∀ x ∉ singularSet g, hKernel g a N x ≤ shortGreen g a x ∧
        shortGreen g a x = hKernel g a N x + jKernel g N x) ∧
      (∀ x, 2*a ≤ distance g x 0 → hKernel g a N x = 0) ∧
      (∀ x y, |hKernel g a N x - hKernel g a N y| ≤ C * (N:ℝ)^2 * ‖x - y‖) := by
  cases g with
  | torus => exact sk_torus
  | trap ω =>
    obtain ⟨C, hC, h⟩ := sk_trap
    exact ⟨C, hC, fun a ha ha' => by
      obtain ⟨N₀, hN₀⟩ := h ω hg a ha ha'
      exact ⟨N₀, hN₀⟩⟩

end ThermalChaos.PartitionProofs
