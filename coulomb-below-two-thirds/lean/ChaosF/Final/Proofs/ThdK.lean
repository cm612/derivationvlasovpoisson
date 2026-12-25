module

public import ChaosF.Final.Proofs.ThdH3
public import ChaosF.Final.Proofs.ThdF1

/-! # Part F, thermal data: the `x`-Lipschitz bound of `dtPot` (`thd_dtPot_lip`) and `ThermalData.logLipX'`

`dtPot f r x = int K(x-y) . w f_r(y,w) dy dw` with `K = coulombKernel 1`, `|K(z)| = |z|^(-2)`.  The substitution
`(y,w) = (x - z, w)` (measure preserving, `thd_k_shift`) puts `x` only in `f`.  For `|x - x'| <= 1` the mean value
inequality in the position (on the closed ball of radius `|x - x'|` around `x - z`, where the decay of `f` is comparable)
gives `|f(x-z,w) - f(x'-z,w)| <= C e^c |x-x'| exp(-c|x-z|) exp(-c|w|)`, and the integral of
`|z|^(-2) exp(-c|x-z|)` is bounded uniformly in `x` (`thd_k_sq_le`).  For `|x - x'| > 1` the bound `|dtPot| <= const`
is used. -/

@[expose] public section

namespace ChaosF.Thd

open MeasureTheory Set Filter Topology

/-- `exp(-c (a+b)) = exp(-(c a)) exp(-(c b))`. -/
lemma thd_k_exp_split (a b c : ℝ) :
    Real.exp (-c * (a + b)) = Real.exp (-(c * a)) * Real.exp (-(c * b)) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- The singular weight `|z|^(-2) exp(-c|x-z|)` of the position integrals. -/
noncomputable def thdAx (c : ℝ) (x z : Pos) : ℝ := (‖z‖ ^ 2)⁻¹ * Real.exp (-(c * ‖x - z‖))

/-- The velocity weight `|w| exp(-c|w|)`. -/
noncomputable def thdBw (c : ℝ) (w : Pos) : ℝ := ‖w‖ * Real.exp (-(c * ‖w‖))

/-- The uniform bound `int |z|^(-2) exp(-c|x-z|) dz <= thdM c` (independent of `x`). -/
noncomputable def thdM (c : ℝ) : ℝ := (∫ y : Pos, thb_F 2 y) + ∫ y : Pos, thb_w c y

/-- The velocity integral `int |w| exp(-c|w|) dw`. -/
noncomputable def thdB0 (c : ℝ) : ℝ := ∫ w : Pos, thdBw c w

lemma thd_k_kernel_norm (z : Pos) : ‖CoulombCutoff.coulombKernel 1 z‖ ≤ (‖z‖ ^ 2)⁻¹ := by
  unfold CoulombCutoff.coulombKernel
  rw [norm_smul, one_mul, norm_inv, norm_pow, norm_norm]
  rcases eq_or_ne z 0 with h | h
  · simp [h]
  · have hz : 0 < ‖z‖ := norm_pos_iff.2 h
    have e : (‖z‖ ^ 3)⁻¹ * ‖z‖ = (‖z‖ ^ 2)⁻¹ := by
      field_simp
    exact e.le

lemma thd_k_kernel_measurable : Measurable fun z : Pos => CoulombCutoff.coulombKernel 1 z := by
  unfold CoulombCutoff.coulombKernel
  fun_prop

lemma thd_k_bw_int {c : ℝ} (hc : 0 < c) : Integrable (thdBw c) := by
  have hg : Integrable (fun w : Pos => (2 / c) * thb_w (c / 2) w) :=
    (thb_w_integrable (half_pos hc)).const_mul (2 / c)
  refine hg.mono' ?_ (Eventually.of_forall fun w => ?_)
  · exact (by unfold thdBw; fun_prop : Continuous fun w : Pos => thdBw c w).aestronglyMeasurable
  · unfold thdBw thb_w
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
    set s := ‖w‖ with hs
    have hs0 : 0 ≤ s := norm_nonneg w
    have h1 : c * s / 2 ≤ Real.exp (c * s / 2 - 1) := by
      linarith [Real.add_one_le_exp (c * s / 2 - 1)]
    have h2 : Real.exp (c * s / 2 - 1) ≤ Real.exp (c * s / 2) :=
      Real.exp_le_exp.2 (by linarith)
    have h3 : s ≤ (2 / c) * Real.exp (c * s / 2) := by
      have e1 : s = (2 / c) * (c * s / 2) := by field_simp
      calc s = (2 / c) * (c * s / 2) := e1
        _ ≤ (2 / c) * Real.exp (c * s / 2) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    have h4 : Real.exp (c * s / 2) * Real.exp (-(c * s)) = Real.exp (-(c / 2 * s)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc s * Real.exp (-(c * s)) ≤ (2 / c) * Real.exp (c * s / 2) * Real.exp (-(c * s)) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = (2 / c) * Real.exp (-(c / 2 * s)) := by rw [mul_assoc, h4]

lemma thd_k_sq_le {c : ℝ} (hc : 0 < c) (x : Pos) : ∫ z : Pos, thdAx c x z ≤ thdM c := by
  have hF : Integrable (thb_F 2) := thb_F_integrable (by norm_num)
  have hw : Integrable (thb_w c) := thb_w_integrable hc
  have hmono : ∫ z : Pos, thdAx c x z ≤ ∫ z : Pos, (thb_F 2 z + thb_w c (x - z)) := by
    refine integral_mono (thd_sq_int hc x) (hF.add (hw.comp_sub_left x)) fun z => ?_
    have he0 : 0 ≤ Real.exp (-(c * ‖x - z‖)) := (Real.exp_pos _).le
    have he1 : Real.exp (-(c * ‖x - z‖)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [norm_nonneg (x - z)])
    show (‖z‖ ^ 2)⁻¹ * Real.exp (-(c * ‖x - z‖)) ≤ thb_F 2 z + thb_w c (x - z)
    unfold thb_w
    by_cases hz : ‖z‖ < 1
    · have hmem : z ∈ Metric.ball (0 : Pos) 1 := by
        rw [mem_ball_zero_iff]
        exact hz
      have hF2 : thb_F 2 z = (‖z‖ ^ 2)⁻¹ := by
        unfold thb_F
        rw [Set.indicator_of_mem hmem, Real.rpow_neg (norm_nonneg z), Real.rpow_two]
      rw [hF2]
      have hpos : 0 ≤ (‖z‖ ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg _)
      nlinarith
    · have hF2 : thb_F 2 z = 0 := by
        unfold thb_F
        exact Set.indicator_of_notMem (fun h => hz (mem_ball_zero_iff.1 h)) _
      rw [hF2, zero_add]
      have hz1 : 1 ≤ ‖z‖ := not_lt.1 hz
      have hle : (‖z‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      nlinarith
  rw [integral_add hF (hw.comp_sub_left x), integral_sub_left_eq_self (thb_w c) volume x] at hmono
  exact hmono

lemma thd_k_M_nonneg (c : ℝ) : 0 ≤ thdM c := by
  unfold thdM
  refine add_nonneg (integral_nonneg fun y => ?_) (integral_nonneg fun y => thb_w_nonneg c y)
  unfold thb_F
  exact Set.indicator_nonneg (fun y _ => Real.rpow_nonneg (norm_nonneg _) _) _

lemma thd_k_B0_nonneg (c : ℝ) : 0 ≤ thdB0 c :=
  integral_nonneg fun _w => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

/-- The position-shift representation: `dtPot f r x = int K(z) . w f_r(x-z, w) dz dw`. -/
lemma thd_k_shift (f : ℝ → Phase → ℝ) (r : ℝ) (x : Pos) :
    dtPot f r x = ∫ q : Phase, inner ℝ (CoulombCutoff.coulombKernel 1 q.1) q.2 * f r (x - q.1, q.2) := by
  unfold dtPot
  let e : Phase ≃ᵐ Phase := (MeasurableEquiv.subLeft x).prodCongr (MeasurableEquiv.refl Pos)
  have hmp : MeasurePreserving e volume volume :=
    (Measure.measurePreserving_sub_left (volume : Measure Pos) x).prod
      (MeasurePreserving.id (volume : Measure Pos))
  rw [← hmp.integral_comp' (fun p : Phase => inner ℝ (CoulombCutoff.coulombKernel 1 (x - p.1)) p.2 * f r p)]
  congr 1
  funext q
  change inner ℝ (CoulombCutoff.coulombKernel 1 (x - (x - q.1))) q.2 * f r (x - q.1, q.2) = _
  rw [sub_sub_cancel]

/-- The density bound `|f_r(y,w)| <= C exp(-c|y|) exp(-c|w|)` on the window. -/
lemma thd_k_f_bound {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {r : ℝ}
    (hr : r ∈ paddedWindow T pad) (y w : Pos) :
    ‖f r (y, w)‖ ≤ C * Real.exp (-(c * ‖y‖)) * Real.exp (-(c * ‖w‖)) := by
  have h := hf.density_derivatives r hr (y, w) 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero] at h
  refine h.trans (le_of_eq ?_)
  dsimp only
  rw [thd_k_exp_split, mul_assoc]

/-- The partial derivative in the position: `|D_y f_r(y,w)| <= C exp(-c|y|) exp(-c|w|)`. -/
lemma thd_k_partial {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {r : ℝ}
    (hr : r ∈ paddedWindow T pad) (y w : Pos) :
    ‖fderiv ℝ (fun y' : Pos => f r (y', w)) y‖ ≤ C * Real.exp (-(c * ‖y‖)) * Real.exp (-(c * ‖w‖)) := by
  have hd : DifferentiableAt ℝ (f r) (y, w) :=
    ((thd_slice_contDiff hf hr).differentiable (by simp)) _
  have hin : HasFDerivAt (fun y' : Pos => ((y', w) : Phase)) (ContinuousLinearMap.inl ℝ Pos Pos) y :=
    hasFDerivAt_prodMk_left y w
  have hcomp : HasFDerivAt (fun y' : Pos => f r (y', w))
      ((fderiv ℝ (f r) (y, w)).comp (ContinuousLinearMap.inl ℝ Pos Pos)) y :=
    hd.hasFDerivAt.comp y hin
  rw [hcomp.fderiv]
  have h1 := ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos
  have h2 : ‖fderiv ℝ (f r) (y, w)‖ ≤ C * Real.exp (-(c * ‖y‖)) * Real.exp (-(c * ‖w‖)) := by
    rw [← norm_iteratedFDeriv_one]
    have h := hf.density_derivatives r hr (y, w) 1 (by norm_num)
    refine h.trans (le_of_eq ?_)
    dsimp only
    rw [thd_k_exp_split, mul_assoc]
  calc ‖(fderiv ℝ (f r) (y, w)).comp (ContinuousLinearMap.inl ℝ Pos Pos)‖
      ≤ ‖fderiv ℝ (f r) (y, w)‖ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ (f r) (y, w)‖ * 1 :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact h2

/-- The `x`-Lipschitz bound of `f_r(.,w)` for `|a - b| <= 1`, with the decay at `a`. -/
lemma thd_k_f_lip {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {r : ℝ}
    (hr : r ∈ paddedWindow T pad) (a b w : Pos) (hab : ‖a - b‖ ≤ 1) :
    ‖f r (a, w) - f r (b, w)‖ ≤ C * Real.exp c * Real.exp (-(c * ‖a‖)) * Real.exp (-(c * ‖w‖)) * ‖a - b‖ := by
  have hc := hf.c_pos
  have hC := hf.C_pos
  set K := C * Real.exp c * Real.exp (-(c * ‖a‖)) * Real.exp (-(c * ‖w‖)) with hK
  have hdiff : ∀ y : Pos, DifferentiableAt ℝ (fun y' : Pos => f r (y', w)) y := by
    intro y
    have hd : DifferentiableAt ℝ (f r) (y, w) :=
      ((thd_slice_contDiff hf hr).differentiable (by simp)) _
    exact hd.comp y (differentiableAt_id.prodMk (differentiableAt_const w))
  have hb : ∀ y ∈ Metric.closedBall a ‖a - b‖, ‖fderiv ℝ (fun y' : Pos => f r (y', w)) y‖ ≤ K := by
    intro y hy
    have hy' : ‖y - a‖ ≤ ‖a - b‖ := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      exact hy
    have hn : ‖a‖ - ‖y‖ ≤ ‖a - y‖ := norm_sub_norm_le a y
    have hna : ‖a - y‖ = ‖y - a‖ := norm_sub_rev a y
    have hexp : Real.exp (-(c * ‖y‖)) ≤ Real.exp c * Real.exp (-(c * ‖a‖)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      nlinarith
    have h1 := thd_k_partial hf hr y w
    calc ‖fderiv ℝ (fun y' : Pos => f r (y', w)) y‖
        ≤ C * Real.exp (-(c * ‖y‖)) * Real.exp (-(c * ‖w‖)) := h1
      _ ≤ C * (Real.exp c * Real.exp (-(c * ‖a‖))) * Real.exp (-(c * ‖w‖)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hexp hC.le
      _ = K := by rw [hK]; ring
  have key := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun y' : Pos => f r (y', w))
    (s := Metric.closedBall a ‖a - b‖) (x := a) (y := b) (fun y _ => hdiff y) hb (convex_closedBall a _)
    (Metric.mem_closedBall_self (norm_nonneg _))
    (by simp [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev])
  have key' : ‖f r (a, w) - f r (b, w)‖ ≤ K * ‖a - b‖ := by
    rw [norm_sub_rev (f r (a, w)), norm_sub_rev a b]
    exact key
  exact key'

/-- Pointwise bound of the integrand of `thd_k_shift`. -/
lemma thd_k_G_bound {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {r : ℝ}
    (hr : r ∈ paddedWindow T pad) (x : Pos) (q : Phase) :
    ‖inner ℝ (CoulombCutoff.coulombKernel 1 q.1) q.2 * f r (x - q.1, q.2)‖ ≤
      C * (thdAx c x q.1 * thdBw c q.2) := by
  have hi : ‖inner ℝ (CoulombCutoff.coulombKernel 1 q.1) q.2‖ ≤ (‖q.1‖ ^ 2)⁻¹ * ‖q.2‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (thd_k_kernel_norm _) (norm_nonneg _))
  have hfb := thd_k_f_bound hf hr (x - q.1) q.2
  rw [norm_mul]
  calc ‖inner ℝ (CoulombCutoff.coulombKernel 1 q.1) q.2‖ * ‖f r (x - q.1, q.2)‖
      ≤ ((‖q.1‖ ^ 2)⁻¹ * ‖q.2‖) * (C * Real.exp (-(c * ‖x - q.1‖)) * Real.exp (-(c * ‖q.2‖))) :=
        mul_le_mul hi hfb (norm_nonneg _) (mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (norm_nonneg _))
    _ = C * (thdAx c x q.1 * thdBw c q.2) := by unfold thdAx thdBw; ring

/-- The difference of the integrands for `|x - x'| <= 1`. -/
lemma thd_k_G_diff {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {r : ℝ}
    (hr : r ∈ paddedWindow T pad) (x x' : Pos) (hd : ‖x - x'‖ ≤ 1) (q : Phase) :
    ‖inner ℝ (CoulombCutoff.coulombKernel 1 q.1) q.2 * f r (x - q.1, q.2) -
        inner ℝ (CoulombCutoff.coulombKernel 1 q.1) q.2 * f r (x' - q.1, q.2)‖ ≤
      (C * Real.exp c * ‖x - x'‖) * (thdAx c x q.1 * thdBw c q.2) := by
  have hi : ‖inner ℝ (CoulombCutoff.coulombKernel 1 q.1) q.2‖ ≤ (‖q.1‖ ^ 2)⁻¹ * ‖q.2‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (thd_k_kernel_norm _) (norm_nonneg _))
  have hab : ‖(x - q.1) - (x' - q.1)‖ ≤ 1 := by
    rw [sub_sub_sub_cancel_right]
    exact hd
  have hfl := thd_k_f_lip hf hr (x - q.1) (x' - q.1) q.2 hab
  rw [sub_sub_sub_cancel_right] at hfl
  rw [← mul_sub, norm_mul]
  calc ‖inner ℝ (CoulombCutoff.coulombKernel 1 q.1) q.2‖ * ‖f r (x - q.1, q.2) - f r (x' - q.1, q.2)‖
      ≤ ((‖q.1‖ ^ 2)⁻¹ * ‖q.2‖) *
          (C * Real.exp c * Real.exp (-(c * ‖x - q.1‖)) * Real.exp (-(c * ‖q.2‖)) * ‖x - x'‖) :=
        mul_le_mul hi hfl (norm_nonneg _) (mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (norm_nonneg _))
    _ = (C * Real.exp c * ‖x - x'‖) * (thdAx c x q.1 * thdBw c q.2) := by unfold thdAx thdBw; ring

/-- The integrable majorant `C |z|^(-2) exp(-c|x-z|) |w| exp(-c|w|)` of the integrand of `thd_k_shift`. -/
lemma thd_k_dom {c : ℝ} (hc : 0 < c) (C : ℝ) (x : Pos) :
    Integrable (fun q : Phase => C * (thdAx c x q.1 * thdBw c q.2)) := by
  have hA : Integrable (thdAx c x) := thd_sq_int hc x
  exact (hA.mul_prod (thd_k_bw_int hc)).const_mul C

/-- The integrand of `thd_k_shift` is integrable. -/
lemma thd_k_G_int {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {r : ℝ}
    (hr : r ∈ paddedWindow T pad) (x : Pos) :
    Integrable (fun q : Phase => inner ℝ (CoulombCutoff.coulombKernel 1 q.1) q.2 * f r (x - q.1, q.2)) := by
  have hK : Measurable fun q : Phase => CoulombCutoff.coulombKernel 1 q.1 :=
    thd_k_kernel_measurable.comp measurable_fst
  have hin : Measurable fun q : Phase => inner ℝ (CoulombCutoff.coulombKernel 1 q.1) q.2 :=
    hK.inner measurable_snd
  have hfc : Continuous fun q : Phase => f r (x - q.1, q.2) :=
    (thd_slice_contDiff hf hr).continuous.comp
      ((continuous_const.sub continuous_fst).prodMk continuous_snd)
  refine (thd_k_dom hf.c_pos C x).mono' (hin.mul hfc.measurable).aestronglyMeasurable
    (Eventually.of_forall fun q => thd_k_G_bound hf hr x q)

/-- `|dtPot f r x| <= C M B` (uniformly in `x`). -/
lemma thd_k_dtPot_bound {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {r : ℝ}
    (hr : r ∈ paddedWindow T pad) (x : Pos) :
    |dtPot f r x| ≤ C * (thdM c * thdB0 c) := by
  have hc := hf.c_pos
  have h := norm_integral_le_of_norm_le (thd_k_dom hc C x)
    (Eventually.of_forall fun q => thd_k_G_bound hf hr x q)
  rw [← Real.norm_eq_abs, thd_k_shift]
  refine h.trans ?_
  rw [integral_const_mul, show (volume : Measure Phase) = (volume : Measure Pos).prod volume from rfl,
    integral_prod_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (thd_k_sq_le hc x) le_rfl (thd_k_B0_nonneg c)
    (thd_k_M_nonneg c)) hf.C_pos.le

/-- For `|x - x'| <= 1`: `|dtPot f r x - dtPot f r x'| <= C e^c |x-x'| M B`. -/
lemma thd_k_dtPot_diff {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ThermalData γ T pad C c f) {r : ℝ}
    (hr : r ∈ paddedWindow T pad) (x x' : Pos) (hd : ‖x - x'‖ ≤ 1) :
    |dtPot f r x - dtPot f r x'| ≤ C * Real.exp c * ‖x - x'‖ * (thdM c * thdB0 c) := by
  have hc := hf.c_pos
  have hC := hf.C_pos
  have hA : Integrable (thdAx c x) := thd_sq_int hc x
  have hdom2 : Integrable (fun q : Phase => (C * Real.exp c * ‖x - x'‖) * (thdAx c x q.1 * thdBw c q.2)) :=
    (hA.mul_prod (thd_k_bw_int hc)).const_mul _
  rw [thd_k_shift, thd_k_shift, ← Real.norm_eq_abs]
  rw [← integral_sub (thd_k_G_int hf hr x) (thd_k_G_int hf hr x')]
  refine (norm_integral_le_of_norm_le hdom2 (Eventually.of_forall fun q => thd_k_G_diff hf hr x x' hd q)).trans ?_
  rw [integral_const_mul, show (volume : Measure Phase) = (volume : Measure Pos).prod volume from rfl,
    integral_prod_mul]
  have hK0 : 0 ≤ C * Real.exp c * ‖x - x'‖ := mul_nonneg (mul_nonneg hC.le (Real.exp_pos c).le) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (mul_le_mul (thd_k_sq_le hc x) le_rfl (thd_k_B0_nonneg c)
    (thd_k_M_nonneg c)) hK0

/-- **`thd_dtPot_lip`**: `dtPot` is Lipschitz in the position, with a constant depending on `(C, c)` only
(in fact on `C` and `c` alone; `gamma, T, pad` enter only through the class of `f`). -/
theorem thd_dtPot_lip (γ T pad C c : ℝ) :
    ∃ K2 : ℝ, 0 < K2 ∧ ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C c f →
      ∀ r ∈ paddedWindow T pad, ∀ x x' : Pos, |dtPot f r x - dtPot f r x'| ≤ K2 * ‖x - x'‖ := by
  by_cases hCc : 0 < C ∧ 0 < c
  · have hX0 : 0 ≤ C * (thdM c * thdB0 c) :=
      mul_nonneg hCc.1.le (mul_nonneg (thd_k_M_nonneg c) (thd_k_B0_nonneg c))
    refine ⟨(Real.exp c + 2) * (C * (thdM c * thdB0 c)) + 1, by positivity, fun f hf r hr x x' => ?_⟩
    have hdn : 0 ≤ ‖x - x'‖ := norm_nonneg _
    have hEX : 0 ≤ Real.exp c * (C * (thdM c * thdB0 c)) := mul_nonneg (Real.exp_pos c).le hX0
    rcases le_total ‖x - x'‖ 1 with h1 | h1
    · have h2 := thd_k_dtPot_diff hf hr x x' h1
      calc |dtPot f r x - dtPot f r x'|
          ≤ C * Real.exp c * ‖x - x'‖ * (thdM c * thdB0 c) := h2
        _ = Real.exp c * (C * (thdM c * thdB0 c)) * ‖x - x'‖ := by ring
        _ ≤ ((Real.exp c + 2) * (C * (thdM c * thdB0 c)) + 1) * ‖x - x'‖ :=
          mul_le_mul_of_nonneg_right (by nlinarith) hdn
    · have h2 := thd_k_dtPot_bound hf hr x
      have h3 := thd_k_dtPot_bound hf hr x'
      have h4 : |dtPot f r x - dtPot f r x'| ≤ 2 * (C * (thdM c * thdB0 c)) := by
        have := abs_sub (dtPot f r x) (dtPot f r x')
        linarith
      calc |dtPot f r x - dtPot f r x'|
          ≤ 2 * (C * (thdM c * thdB0 c)) := h4
        _ ≤ 2 * (C * (thdM c * thdB0 c)) * ‖x - x'‖ :=
          le_mul_of_one_le_right (by linarith) h1
        _ ≤ ((Real.exp c + 2) * (C * (thdM c * thdB0 c)) + 1) * ‖x - x'‖ :=
          mul_le_mul_of_nonneg_right (by nlinarith) hdn
  · exact ⟨1, one_pos, fun f hf _ _ _ _ => absurd ⟨hf.C_pos, hf.c_pos⟩ hCc⟩

end ChaosF.Thd

namespace ChaosF

/-- **`ThermalData.logLipX'`**: the log-density of thermal data is `C1`-Lipschitz in the position on `[0,T]`,
uniformly in `v`, with a constant depending on `(gamma, T, pad, C, c)` (TeX L11744-11758), proved from
`thd_logLipX_of` and `Thd.thd_dtPot_lip`. -/
theorem ThermalData.logLipX' (γ T pad C c : ℝ) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C c f → LogLipX T C1 f := by
  obtain ⟨K2, hK2, hD⟩ := Thd.thd_dtPot_lip γ T pad C c
  exact Thd.thd_logLipX_of γ T pad C c K2 hK2.le hD

end ChaosF
