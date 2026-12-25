module

public import ChaosF.Final.Proofs.ThbC
public import ChaosF.Final.Proofs.ThdH4

/-! # Thermal part, B5 (1): the core potential and the one-variable projection along the reference flow.

* `thb_V_comm`, `thb_V_hasFDerivAt_all`: `V_eps` is even and `C^1` everywhere, `grad V = -coreForce`.
* `thb_coreForce_le`, `thb_coreForce_neg`: `|coreForce| <= 2 eps^-2` and `coreForce` is odd.
* `thb_vel_integrable`: `|v|` is integrable for the one-mark law of a density in `DensData`.
* `thb_P2`: `s |-> int V(x(s) - y.1) dmarkLaw f s (y)` has derivative `int <-K(x - y.1), w - y.2> dmarkLaw f t`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Filter Topology RepulsiveChaos
open scoped ContDiff

lemma thb_V_comm (ζ : ℝ → ℝ) (ε : ℝ) (a b : Pos) : thb_V ζ ε (a - b) = thb_V ζ ε (b - a) := by
  unfold thb_V
  rw [norm_sub_rev]

lemma thb_V_hasFDerivAt_all {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    HasFDerivAt (thb_V ζ ε) (innerSL ℝ (-(coreForce ζ ε x))) x := by
  by_cases hx : x = 0
  · subst hx
    exact thb_V_hasFDerivAt_zero hζ hε
  · exact thb_V_hasFDerivAt hζ hε hx

lemma thb_g_le_two_all {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {r : ℝ} (hr : 0 < r) : coreProfile ζ r ≤ 2 := by
  rcases le_total r 1 with h | h
  · exact thb_g_le_two hζ hr h
  · rw [thb_g_eq_sq hζ h]
    have : r ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)
    linarith

lemma thb_coreForce_le {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    ‖coreForce ζ ε x‖ ≤ 2 * (ε⁻¹ * ε⁻¹) := by
  have hp : 0 ≤ ε⁻¹ * ε⁻¹ := by positivity
  by_cases hx : x = 0
  · subst hx
    have h00 : coreForce ζ ε 0 = 0 := by simp [coreForce]
    rw [h00, norm_zero]
    positivity
  · have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hr : 0 < ‖x‖ / ε := div_pos hn hε
    rw [coreForce, if_neg hx, norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne', mul_one,
      thb_eps_pow_m2 hε, Real.norm_of_nonneg (mul_nonneg hp (thb_g_nonneg hζ hr))]
    have := thb_g_le_two_all hζ hr
    nlinarith

lemma thb_coreForce_neg (ζ : ℝ → ℝ) (ε : ℝ) (x : Pos) : coreForce ζ ε (-x) = -coreForce ζ ε x := by
  by_cases hx : x = 0
  · subst hx
    simp [coreForce]
  · have hx' : -x ≠ 0 := neg_ne_zero.2 hx
    simp only [coreForce, if_neg hx, if_neg hx', norm_neg, smul_neg]

/-- `(1+|v|) exp(-c|v|)` is integrable on phase velocity space. -/
lemma thb_int_vel {c : ℝ} (hc : 0 < c) :
    Integrable (fun v : Pos => (1 + ‖v‖) * Real.exp (-(c * ‖v‖))) volume := by
  have hI : Integrable (fun v : Pos => Real.exp (-((c / 2) * ‖v‖))) volume :=
    CoulombCutoff.integrable_exp_neg_const_mul_norm (by linarith)
  refine Integrable.mono' (hI.const_mul (1 + 2 / c)) ?_ ?_
  · exact (by fun_prop : Continuous fun v : Pos => (1 + ‖v‖) * Real.exp (-(c * ‖v‖))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun v => ?_
    have hr0 : 0 ≤ ‖v‖ := norm_nonneg v
    have hpos : 0 ≤ (1 + ‖v‖) * Real.exp (-(c * ‖v‖)) := by positivity
    rw [Real.norm_of_nonneg hpos]
    have hcr : 0 ≤ (c / 2) * ‖v‖ := by positivity
    have h1 := Real.add_one_le_exp ((c / 2) * ‖v‖)
    have hexp : Real.exp (-(c * ‖v‖)) = Real.exp (-((c / 2) * ‖v‖)) * Real.exp (-((c / 2) * ‖v‖)) := by
      rw [← Real.exp_add]; ring_nf
    have hE := Real.exp_pos (-((c / 2) * ‖v‖))
    have hE2 : Real.exp ((c / 2) * ‖v‖) * Real.exp (-((c / 2) * ‖v‖)) = 1 := by
      rw [← Real.exp_add]; simp
    have hF1 : Real.exp (-((c / 2) * ‖v‖)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hk : (0 : ℝ) ≤ 2 / c := by positivity
    have hr : ‖v‖ ≤ (2 / c) * Real.exp ((c / 2) * ‖v‖) := by
      have h2 := mul_le_mul_of_nonneg_left h1 hk
      have e : 2 / c * ((c / 2) * ‖v‖ + 1) = ‖v‖ + 2 / c := by field_simp
      linarith
    have hEF : (2 / c * Real.exp ((c / 2) * ‖v‖)) * Real.exp (-((c / 2) * ‖v‖)) = 2 / c := by
      rw [mul_assoc, hE2, mul_one]
    have hmain : (1 + ‖v‖) * Real.exp (-((c / 2) * ‖v‖)) ≤ 1 + 2 / c := by
      have h3 := mul_le_mul_of_nonneg_right hr hE.le
      nlinarith
    rw [hexp]
    calc (1 + ‖v‖) * (Real.exp (-((c / 2) * ‖v‖)) * Real.exp (-((c / 2) * ‖v‖)))
        = ((1 + ‖v‖) * Real.exp (-((c / 2) * ‖v‖))) * Real.exp (-((c / 2) * ‖v‖)) := by ring
      _ ≤ (1 + 2 / c) * Real.exp (-((c / 2) * ‖v‖)) := mul_le_mul_of_nonneg_right hmain hE.le

/-- The velocity has finite first moment for the one-mark law of a density in `DensData`. -/
lemma thb_vel_integrable {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) : Integrable (fun y : Phase => ‖y.2‖) (markLaw f t) := by
  have hc : Continuous (f t) :=
    hf.smooth4.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun z => ⟨ht, mem_univ _⟩)
  have hcI : Continuous (fun y : Phase => ‖y.2‖ * f t y) :=
    (continuous_norm.comp continuous_snd).mul hc
  have hc0 : 0 < c := hf.c_pos
  have hE : Integrable (fun x : Pos => Real.exp (-(c * ‖x‖))) volume :=
    CoulombCutoff.integrable_exp_neg_const_mul_norm hc0
  have hV : Integrable (fun v : Pos => (1 + ‖v‖) * Real.exp (-(c * ‖v‖))) volume := thb_int_vel hc0
  have hP : Integrable (fun z : Phase => C * (Real.exp (-(c * ‖z.1‖)) * ((1 + ‖z.2‖) * Real.exp (-(c * ‖z.2‖)))))
      volume := (hE.mul_prod hV).const_mul C
  have hmain : Integrable (fun y : Phase => ‖y.2‖ * f t y) volume := by
    refine Integrable.mono' hP hcI.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    have h0 : ‖f t y‖ ≤ C * Real.exp (-c * (‖y.1‖ + ‖y.2‖)) := by
      have := hf.density_derivatives t ht y 0 (by norm_num)
      rwa [norm_iteratedFDeriv_zero] at this
    have he : Real.exp (-c * (‖y.1‖ + ‖y.2‖)) = Real.exp (-(c * ‖y.1‖)) * Real.exp (-(c * ‖y.2‖)) := by
      rw [← Real.exp_add]
      ring_nf
    have hpos : 0 < f t y := hf.positive t ht y
    rw [Real.norm_of_nonneg hpos.le, he] at h0
    have hA : 0 ≤ Real.exp (-(c * ‖y.1‖)) := (Real.exp_pos _).le
    have hB : 0 ≤ Real.exp (-(c * ‖y.2‖)) := (Real.exp_pos _).le
    have hfb : f t y ≤ C * (Real.exp (-(c * ‖y.1‖)) * Real.exp (-(c * ‖y.2‖))) := h0
    have hy : 0 ≤ ‖y.2‖ := norm_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg hy hpos.le)]
    have hCpos : 0 ≤ C := hf.C_pos.le
    have key : ‖y.2‖ * f t y ≤ ‖y.2‖ * (C * (Real.exp (-(c * ‖y.1‖)) * Real.exp (-(c * ‖y.2‖)))) :=
      mul_le_mul_of_nonneg_left hfb hy
    have key2 : ‖y.2‖ * (C * (Real.exp (-(c * ‖y.1‖)) * Real.exp (-(c * ‖y.2‖)))) ≤
        C * (Real.exp (-(c * ‖y.1‖)) * ((1 + ‖y.2‖) * Real.exp (-(c * ‖y.2‖)))) := by
      nlinarith [mul_nonneg hA (mul_nonneg hB hCpos), mul_nonneg (mul_nonneg hA hB) hCpos]
    exact key.trans key2
  unfold markLaw CoulombCutoff.initialMeasure
  have hm : Measurable (fun z => ENNReal.ofReal (f t z)) := ENNReal.measurable_ofReal.comp hc.measurable
  rw [integrable_withDensity_iff (f := fun z => ENNReal.ofReal (f t z)) hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine hmain.congr (Filter.Eventually.of_forall fun y => ?_)
  simp [ENNReal.toReal_ofReal (hf.positive t ht y).le]

/-- A bound `|V| <= M0` for the core potential (`0 <= V <= C/eps`). -/
lemma thb_V_bdd {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    ‖thb_V ζ ε x‖ ≤ (∫ r in Ioi (0 : ℝ), coreProfile ζ r) / ε := by
  rw [Real.norm_eq_abs, abs_of_nonneg (thb_V_nonneg hζ hε x)]
  exact thb_V_le_C hζ hε x

/-- **P2**: along the reference flow, the mean of `V(x(s) - .)` under the one-mark law at `s`
has the derivative `int <-K(x - y.1), w - y.2> dmarkLaw f t`, for a path `x` with derivative `w`
(`w` continuous at `t`). -/
theorem thb_P2 {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad C c f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    (hT : ∀ s ∈ paddedWindow T pad, ∀ t ∈ paddedWindow T pad, (markLaw f t).map (φ s t) = markLaw f s)
    (hmp : ∀ s ∈ paddedWindow T pad, ∀ t ∈ paddedWindow T pad, MeasurePreserving (φ s t) volume volume)
    {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (x w : ℝ → Pos) (hx : ∀ s, HasDerivAt x (w s) s) (hw : ContinuousAt w t) :
    HasDerivAt (fun s => ∫ y, thb_V ζ ε (x s - y.1) ∂(markLaw f s))
      (∫ y, inner ℝ (-(coreForce ζ ε (x t - y.1))) (w t - y.2) ∂(markLaw f t)) t := by
  haveI := thb_markLaw_prob hf.toDensData ht
  have hfl : ChaosF.Thd.FlowData T pad C c f := ChaosF.Thd.FlowData.of_base hf
  have hWt : ∀ s ∈ paddedWindow T pad, uIcc s t ⊆ paddedWindow T pad := fun s hs =>
    ChaosF.Thd.thd_fl_uIcc_sub hs ht
  have hwev : ∀ᶠ s in 𝓝 t, ‖w s‖ < ‖w t‖ + 1 := hw.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨δ0, hδ0, hball0⟩ := Metric.mem_nhds_iff.1 (isOpen_Ioo.mem_nhds ht)
  obtain ⟨δ1, hδ1, hball1⟩ := Metric.eventually_nhds_iff.1 hwev
  set δ : ℝ := min δ0 δ1 with hδdef
  have hδpos : 0 < δ := lt_min hδ0 hδ1
  set S : Set ℝ := Metric.ball t δ with hSdef
  have hSnhds : S ∈ 𝓝 t := Metric.ball_mem_nhds t hδpos
  have hSW : ∀ s ∈ S, s ∈ paddedWindow T pad := fun s hs =>
    hball0 (Metric.ball_subset_ball (min_le_left _ _) hs)
  have hSw : ∀ s ∈ S, ‖w s‖ ≤ ‖w t‖ + 1 := fun s hs =>
    (hball1 (lt_of_lt_of_le (Metric.mem_ball.1 hs) (min_le_right _ _))).le
  have hSd : ∀ s ∈ S, ‖s - t‖ ≤ δ := fun s hs => by
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    exact (Metric.mem_ball.1 hs).le
  have hspeed : ∀ s ∈ S, ∀ z : Phase, ‖(φ s t z).2‖ ≤ ‖z.2‖ + C * δ := by
    intro s hs z
    have h := ChaosF.Thd.thd_fl_speed hfl hφ ht z (hWt s (hSW s hs))
    rw [hφ.self t ht z] at h
    have h2 := norm_sub_norm_le (φ s t z).2 z.2
    have h3 : C * ‖s - t‖ ≤ C * δ := mul_le_mul_of_nonneg_left (hSd s hs) hfl.C_pos.le
    linarith
  have hfst : ∀ s ∈ S, ∀ z : Phase, HasDerivAt (fun u => (φ u t z).1) (φ s t z).2 s := fun s hs z =>
    ChaosF.Thd.thd_fst_hasDeriv (hφ.deriv t ht s (hSW s hs) z)
  have hF : ∀ s ∈ S, ∀ y : Phase, HasDerivAt (fun u => thb_V ζ ε (x u - (φ u t y).1))
      (inner ℝ (-(coreForce ζ ε (x s - (φ s t y).1))) (w s - (φ s t y).2)) s := by
    intro s hs y
    have hp : HasDerivAt (fun u => x u - (φ u t y).1) (w s - (φ s t y).2) s := (hx s).sub (hfst s hs y)
    exact (thb_V_hasFDerivAt_all hζ hε (x s - (φ s t y).1)).comp_hasDerivAt s hp
  have hVc : Continuous (thb_V ζ ε) := (thb_V_contDiff hζ hε).continuous
  have hmeasF : ∀ s ∈ paddedWindow T pad, Measurable (fun y : Phase => thb_V ζ ε (x s - (φ s t y).1)) :=
    fun s hs => hVc.measurable.comp (measurable_const.sub (measurable_fst.comp (hmp s hs t ht).measurable))
  have hmeasD : Measurable (fun y : Phase => inner ℝ (-(coreForce ζ ε (x t - (φ t t y).1)))
      (w t - (φ t t y).2)) := by
    have h1 : Measurable (fun y : Phase => -(coreForce ζ ε (x t - (φ t t y).1))) :=
      ((thb_coreForce_continuous hζ hε).measurable.comp
        (measurable_const.sub (measurable_fst.comp (hmp t ht t ht).measurable))).neg
    have h2 : Measurable (fun y : Phase => w t - (φ t t y).2) :=
      measurable_const.sub (measurable_snd.comp (hmp t ht t ht).measurable)
    exact h1.inner h2
  have hcong : (fun s => ∫ y, thb_V ζ ε (x s - y.1) ∂(markLaw f s)) =ᶠ[𝓝 t]
      (fun s => ∫ y, thb_V ζ ε (x s - (φ s t y).1) ∂(markLaw f t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [← hT s hs t ht]
    have hAE : AEMeasurable (φ s t) (markLaw f t) := (hmp s hs t ht).measurable.aemeasurable
    have hG : AEStronglyMeasurable (fun y : Phase => thb_V ζ ε (x s - y.1))
        (Measure.map (φ s t) (markLaw f t)) :=
      ((thb_V_contDiff hζ hε).continuous.comp (continuous_const.sub continuous_fst)).aestronglyMeasurable
    rw [integral_map hAE hG]
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := markLaw f t)
    (F := fun s y => thb_V ζ ε (x s - (φ s t y).1))
    (F' := fun s y => inner ℝ (-(coreForce ζ ε (x s - (φ s t y).1))) (w s - (φ s t y).2))
    (x₀ := t) (bound := fun y : Phase => (2 * (ε⁻¹ * ε⁻¹)) * ((‖w t‖ + 1 + C * δ) + ‖y.2‖))
    (s := S) hSnhds
    (by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (hmeasF s (by exact hs)).aestronglyMeasurable)
    (Integrable.mono' (integrable_const ((∫ r in Ioi (0 : ℝ), coreProfile ζ r) / ε))
      (hmeasF t ht).aestronglyMeasurable (Filter.Eventually.of_forall fun y => thb_V_bdd hζ hε _))
    hmeasD.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y s hs => by
      have hK : ‖-(coreForce ζ ε (x s - (φ s t y).1))‖ ≤ 2 * (ε⁻¹ * ε⁻¹) := by
        rw [norm_neg]; exact thb_coreForce_le hζ hε _
      have hK0 : 0 ≤ 2 * (ε⁻¹ * ε⁻¹) := by positivity
      have h1 : ‖inner ℝ (-(coreForce ζ ε (x s - (φ s t y).1))) (w s - (φ s t y).2)‖ ≤
          ‖-(coreForce ζ ε (x s - (φ s t y).1))‖ * ‖w s - (φ s t y).2‖ :=
        norm_inner_le_norm (𝕜 := ℝ) _ _
      have h2 := norm_sub_le (w s) ((φ s t y).2)
      have h3 := hSw s hs
      have h4 := hspeed s hs y
      refine h1.trans ((mul_le_mul hK (h2.trans (add_le_add h3 h4)) (norm_nonneg _) hK0).trans ?_)
      show _ ≤ (2 * (ε⁻¹ * ε⁻¹)) * ((‖w t‖ + 1 + C * δ) + ‖y.2‖)
      apply le_of_eq
      ring)
    (((integrable_const (‖w t‖ + 1 + C * δ)).add (thb_vel_integrable hf.toDensData ht)).const_mul _)
    (Filter.Eventually.of_forall fun y s hs => hF s hs y)
  refine (hmain.2.congr_of_eventuallyEq hcong).congr_deriv ?_
  simp only [hφ.self t ht]

