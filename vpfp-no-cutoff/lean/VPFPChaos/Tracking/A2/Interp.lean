module

public import VPFPChaos.Tracking.A2.L2Extension
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# A2: layer-cake Marcinkiewicz interpolation from a weak-(1,1) input

This file keeps the weak-type `(1,1)` estimate as an explicit hypothesis and derives
the strong `L^p` estimate for `1 < p < 2` from it and the already proved uniform
`L²` bound.  The argument is the standard layer-cake/truncation proof of the
Marcinkiewicz interpolation theorem; no Fourier transform is used.
-/

@[expose] public section

noncomputable section

open CoulombCutoff MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology Pointwise

namespace VPFPChaos.Tracking.A2

open VPFPChaos.Tracking.Interface

/-- Weak-type `(1,1)` estimate with constant `A` for an operator `T` on vector fields
over `ℝ³`, tested against Lebesgue measure. -/
def trkA2_WeakType11 (T : (Pos → Pos) → (Pos → Pos)) (A : ℝ) : Prop :=
  ∀ (Q : Pos → Pos), Measurable Q → ∀ t : ℝ, 0 < t →
    volume {y : Pos | t < ‖T Q y‖} ≤
      ENNReal.ofReal (A / t) * trkA2_lp 1 Q

lemma trkA2_lp_one_eq_lintegral (Q : Pos → Pos) :
    trkA2_lp 1 Q = ∫⁻ z : Pos, ENNReal.ofReal ‖Q z‖ := by
  unfold trkA2_lp
  simp [Real.rpow_one]

lemma trkA2_lintegral_Ioc_rpow (q : ℝ) (hq : -1 < q) (r : ℝ) (hr : 0 ≤ r) :
    ∫⁻ t in Ioc 0 r, ENNReal.ofReal (t ^ q) =
      ENNReal.ofReal (r ^ (q + 1) / (q + 1)) := by
  have hii : IntervalIntegrable (fun t : ℝ => t ^ q) volume 0 r :=
    intervalIntegral.intervalIntegrable_rpow' hq
  have hint : IntegrableOn (fun t : ℝ => t ^ q) (Ioc 0 r) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).1 hii
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 r)] (fun t : ℝ => t ^ q) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg (le_of_lt ht.1) q
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  rw [← intervalIntegral.integral_of_le hr]
  rw [integral_rpow (Or.inl hq)]
  have h0 : (0 : ℝ) ^ (q + 1) = 0 := Real.zero_rpow (by linarith)
  rw [h0, sub_zero]

lemma trkA2_lintegral_Ioi_rpow_tail (q : ℝ) (hq : q < -1) (r : ℝ) (hr : 0 < r) :
    ∫⁻ t in Ioi r, ENNReal.ofReal (t ^ q) =
      ENNReal.ofReal (r ^ (q + 1) / (-(q + 1))) := by
  have hint : IntegrableOn (fun t : ℝ => t ^ q) (Ioi r) volume :=
    integrableOn_Ioi_rpow_of_lt hq hr
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi r)] (fun t : ℝ => t ^ q) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (le_of_lt (hr.trans ht)) q
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  rw [integral_Ioi_rpow_of_lt hq hr]
  have hq1 : q + 1 ≠ 0 := by linarith
  congr 1
  field_simp [hq1]

/-- The high part `Q 1_{t < |Q|}` used at level `t`. -/
def trkA2_interpHi (t : ℝ) (Q : Pos → Pos) : Pos → Pos :=
  {z : Pos | t < ‖Q z‖}.indicator Q

/-- The low part `Q 1_{|Q| ≤ t}` used at level `t`. -/
def trkA2_interpLo (t : ℝ) (Q : Pos → Pos) : Pos → Pos :=
  {z : Pos | ‖Q z‖ ≤ t}.indicator Q

lemma trkA2_interpHi_add_lo (t : ℝ) (Q : Pos → Pos) :
    trkA2_interpHi t Q + trkA2_interpLo t Q = Q := by
  funext z
  unfold trkA2_interpHi trkA2_interpLo
  by_cases h : t < ‖Q z‖
  · have h' : ¬ ‖Q z‖ ≤ t := not_le.mpr h
    simp [h, h']
  · have h' : ‖Q z‖ ≤ t := le_of_not_gt h
    simp [h, h']

lemma trkA2_interpHi_lp_one {Q : Pos → Pos} (hQm : Measurable Q) (t : ℝ) :
    trkA2_lp 1 (trkA2_interpHi t Q) =
      ∫⁻ z in {z : Pos | t < ‖Q z‖}, ENNReal.ofReal ‖Q z‖ := by
  rw [trkA2_lp_one_eq_lintegral]
  have hfun : (fun z : Pos => ENNReal.ofReal ‖trkA2_interpHi t Q z‖) =
      {z : Pos | t < ‖Q z‖}.indicator (fun z : Pos => ENNReal.ofReal ‖Q z‖) := by
    funext z
    unfold trkA2_interpHi
    by_cases h : t < ‖Q z‖ <;> simp [h]
  rw [hfun]
  exact lintegral_indicator (μ := volume) (measurableSet_lt measurable_const
    (continuous_norm.measurable.comp hQm)) (fun z : Pos => ENNReal.ofReal ‖Q z‖)

lemma trkA2_interpLo_lp_two {Q : Pos → Pos} (hQm : Measurable Q) (t : ℝ) :
    (trkA2_lp 2 (trkA2_interpLo t Q)) ^ 2 =
      ∫⁻ z in {z : Pos | ‖Q z‖ ≤ t}, ENNReal.ofReal (‖Q z‖ ^ (2 : ℝ)) := by
  rw [trkA2_lp_two_sq_eq_lintegral]
  have hfun : (fun z : Pos => ENNReal.ofReal (‖trkA2_interpLo t Q z‖ ^ (2 : ℝ))) =
      {z : Pos | ‖Q z‖ ≤ t}.indicator (fun z : Pos => ENNReal.ofReal (‖Q z‖ ^ (2 : ℝ))) := by
    funext z
    unfold trkA2_interpLo
    by_cases h : ‖Q z‖ ≤ t <;> simp [h]
  rw [hfun]
  exact lintegral_indicator (μ := volume) (measurableSet_le (continuous_norm.measurable.comp hQm)
    measurable_const) (fun z : Pos => ENNReal.ofReal (‖Q z‖ ^ (2 : ℝ)))

lemma trkA2_interpHi_measurable {Q : Pos → Pos} (hQ : Measurable Q) (t : ℝ) :
    Measurable (trkA2_interpHi t Q) :=
  hQ.indicator (measurableSet_lt measurable_const (continuous_norm.measurable.comp hQ))

lemma trkA2_interpLo_measurable {Q : Pos → Pos} (hQ : Measurable Q) (t : ℝ) :
    Measurable (trkA2_interpLo t Q) :=
  hQ.indicator (measurableSet_le (continuous_norm.measurable.comp hQ) measurable_const)

lemma trkA2_interpHi_integrable_sq {Q : Pos → Pos} (hQ : Measurable Q)
    (hQ2 : Integrable (fun z : Pos => ‖Q z‖ ^ 2) (volume : Measure Pos)) (t : ℝ) :
    Integrable (fun z : Pos => ‖trkA2_interpHi t Q z‖ ^ 2) (volume : Measure Pos) := by
  have hs : MeasurableSet {z : Pos | t < ‖Q z‖} :=
    measurableSet_lt measurable_const (continuous_norm.measurable.comp hQ)
  refine (hQ2.indicator hs).congr (Filter.Eventually.of_forall fun z => ?_)
  unfold trkA2_interpHi
  simp only [norm_zero]
  by_cases h : t < ‖Q z‖ <;> simp [h]

lemma trkA2_interpLo_integrable_sq {Q : Pos → Pos} (hQ : Measurable Q)
    (hQ2 : Integrable (fun z : Pos => ‖Q z‖ ^ 2) (volume : Measure Pos)) (t : ℝ) :
    Integrable (fun z : Pos => ‖trkA2_interpLo t Q z‖ ^ 2) (volume : Measure Pos) := by
  have hs : MeasurableSet {z : Pos | ‖Q z‖ ≤ t} :=
    measurableSet_le (continuous_norm.measurable.comp hQ) measurable_const
  refine (hQ2.indicator hs).congr (Filter.Eventually.of_forall fun z => ?_)
  unfold trkA2_interpLo
  simp only [norm_zero]
  by_cases h : ‖Q z‖ ≤ t <;> simp [h]

/-- Pointwise-in-level distribution bound obtained by truncating `Q` at level `t`:
weak `(1,1)` on the high part and Markov plus the `L²` bound on the low part. -/
lemma trkA2_interp_meas_bound
    (T : (Pos → Pos) → (Pos → Pos)) {A₁ A₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hweak : trkA2_WeakType11 T A₁)
    (hL2 : ∀ Q : Pos → Pos, Measurable Q →
      trkA2_lp 2 (T Q) ≤ ENNReal.ofReal A₂ * trkA2_lp 2 Q)
    (hlin : ∀ F G : Pos → Pos, Measurable F → Measurable G →
      Integrable (fun z : Pos => ‖F z‖ ^ 2) (volume : Measure Pos) →
      Integrable (fun z : Pos => ‖G z‖ ^ 2) (volume : Measure Pos) →
      T (F + G) = T F + T G)
    (hmeas : ∀ G : Pos → Pos, Measurable G →
      Integrable (fun z : Pos => ‖G z‖ ^ 2) (volume : Measure Pos) →
      AEMeasurable (fun y : Pos => ‖T G y‖) (volume : Measure Pos))
    {Q : Pos → Pos} (hQm : Measurable Q)
    (hQ2 : Integrable (fun z : Pos => ‖Q z‖ ^ 2) (volume : Measure Pos))
    {t : ℝ} (ht : 0 < t) :
    volume {y : Pos | t < ‖T Q y‖} ≤
      ENNReal.ofReal (2 * A₁ / t) *
          (∫⁻ z in {z : Pos | t < ‖Q z‖}, ENNReal.ofReal ‖Q z‖) +
        ENNReal.ofReal (4 * A₂ ^ 2 / t ^ 2) *
          (∫⁻ z in {z : Pos | ‖Q z‖ ≤ t}, ENNReal.ofReal (‖Q z‖ ^ (2 : ℝ))) := by
  set hi : Pos → Pos := trkA2_interpHi t Q
  set lo : Pos → Pos := trkA2_interpLo t Q
  have hhi_m : Measurable hi := trkA2_interpHi_measurable hQm t
  have hlo_m : Measurable lo := trkA2_interpLo_measurable hQm t
  have hhi_2 : Integrable (fun z : Pos => ‖hi z‖ ^ 2) (volume : Measure Pos) :=
    trkA2_interpHi_integrable_sq hQm hQ2 t
  have hlo_2 : Integrable (fun z : Pos => ‖lo z‖ ^ 2) (volume : Measure Pos) :=
    trkA2_interpLo_integrable_sq hQm hQ2 t
  have hTQ_eq : T Q = T hi + T lo := by
    have h := hlin hi lo hhi_m hlo_m hhi_2 hlo_2
    have hsum : hi + lo = Q := trkA2_interpHi_add_lo t Q
    rw [hsum] at h
    exact h
  have hhalf : 0 < t / 2 := by positivity
  -- The set inclusion `{t < |TQ|} ⊆ {t/2 < |Thi|} ∪ {t/2 < |Tlo|}`.
  have hsub : {y : Pos | t < ‖T Q y‖} ⊆
      {y : Pos | t / 2 < ‖T hi y‖} ∪ {y : Pos | t / 2 < ‖T lo y‖} := by
    intro y hy
    by_contra hnot
    simp only [mem_union, mem_setOf_eq, not_or, not_lt] at hnot
    have hle : ‖T Q y‖ ≤ t := by
      rw [hTQ_eq]
      calc ‖T hi y + T lo y‖ ≤ ‖T hi y‖ + ‖T lo y‖ := norm_add_le _ _
        _ ≤ t / 2 + t / 2 := add_le_add hnot.1 hnot.2
        _ = t := by ring
    exact (not_le.mpr hy) hle
  calc volume {y : Pos | t < ‖T Q y‖}
      ≤ volume ({y : Pos | t / 2 < ‖T hi y‖} ∪ {y : Pos | t / 2 < ‖T lo y‖}) :=
        measure_mono hsub
    _ ≤ volume {y : Pos | t / 2 < ‖T hi y‖} + volume {y : Pos | t / 2 < ‖T lo y‖} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * A₁ / t) *
          (∫⁻ z in {z : Pos | t < ‖Q z‖}, ENNReal.ofReal ‖Q z‖) +
        ENNReal.ofReal (4 * A₂ ^ 2 / t ^ 2) *
          (∫⁻ z in {z : Pos | ‖Q z‖ ≤ t}, ENNReal.ofReal (‖Q z‖ ^ (2 : ℝ))) := by
        refine add_le_add ?_ ?_
        · -- High part from weak `(1,1)`.
          have hw := hweak hi hhi_m (t / 2) hhalf
          have hcoef : A₁ / (t / 2) = 2 * A₁ / t := by field_simp
          rw [hcoef] at hw
          have hlp : trkA2_lp 1 hi =
              ∫⁻ z in {z : Pos | t < ‖Q z‖}, ENNReal.ofReal ‖Q z‖ :=
            trkA2_interpHi_lp_one hQm t
          rw [hlp] at hw
          exact hw
        · -- Low part from Markov and the uniform `L²` bound.
          have hlo_meas : AEMeasurable (fun y : Pos => ‖T lo y‖) (volume : Measure Pos) :=
            hmeas lo hlo_m hlo_2
          let f : Pos → ℝ≥0∞ := fun y : Pos => ENNReal.ofReal (‖T lo y‖ ^ 2)
          have hf_meas : AEMeasurable f (volume : Measure Pos) := by
            have h1 : AEMeasurable (fun y : Pos => ‖T lo y‖ ^ 2) (volume : Measure Pos) := by
              simpa using hlo_meas.pow_const 2
            exact h1.ennreal_ofReal
          let eps : ℝ≥0∞ := ENNReal.ofReal ((t / 2) ^ 2)
          have heps_pos : 0 < (t / 2) ^ 2 := by positivity
          have heps_ne0 : eps ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr heps_pos
          have heps_netop : eps ≠ ⊤ := ENNReal.ofReal_ne_top
          have hmark : eps * volume {y : Pos | eps ≤ f y} ≤ ∫⁻ y : Pos, f y :=
            mul_meas_ge_le_lintegral₀ hf_meas eps
          have hsetle : {y : Pos | t / 2 < ‖T lo y‖} ⊆ {y : Pos | eps ≤ f y} := by
            intro y hy
            simp only [mem_setOf_eq, eps, f] at ⊢
            have hsq : (t / 2) ^ 2 ≤ ‖T lo y‖ ^ 2 := by
              exact pow_le_pow_left₀ hhalf.le (le_of_lt hy) 2
            exact ENNReal.ofReal_le_ofReal hsq
          have hmeas_le : volume {y : Pos | t / 2 < ‖T lo y‖} ≤
              eps⁻¹ * ∫⁻ y : Pos, f y := by
            calc volume {y : Pos | t / 2 < ‖T lo y‖}
                ≤ volume {y : Pos | eps ≤ f y} := measure_mono hsetle
              _ = eps⁻¹ * (eps * volume {y : Pos | eps ≤ f y}) := by
                  rw [← mul_assoc, ENNReal.inv_mul_cancel heps_ne0 heps_netop, one_mul]
              _ ≤ eps⁻¹ * ∫⁻ y : Pos, f y := by
                  gcongr
          have hf_eq : ∫⁻ y : Pos, f y = (trkA2_lp 2 (T lo)) ^ 2 := by
            have hfun : f = fun y : Pos => ENNReal.ofReal (‖T lo y‖ ^ (2 : ℝ)) := by
              funext y
              simp [f]
            rw [hfun]
            exact (trkA2_lp_two_sq_eq_lintegral (F := T lo)).symm
          have hL2lo := hL2 lo hlo_m
          have hsq_le : (∫⁻ y : Pos, f y) ≤
              ENNReal.ofReal A₂ ^ 2 *
                ∫⁻ z in {z : Pos | ‖Q z‖ ≤ t}, ENNReal.ofReal (‖Q z‖ ^ (2 : ℝ)) := by
            rw [hf_eq]
            have hpow : (trkA2_lp 2 (T lo)) ^ 2 ≤
                (ENNReal.ofReal A₂ * trkA2_lp 2 lo) ^ 2 := pow_le_pow_left hL2lo 2
            refine hpow.trans ?_
            rw [mul_pow]
            have hsq_lo : (trkA2_lp 2 lo) ^ 2 =
                ∫⁻ z in {z : Pos | ‖Q z‖ ≤ t}, ENNReal.ofReal (‖Q z‖ ^ (2 : ℝ)) := by
              simpa [lo] using trkA2_interpLo_lp_two hQm t
            rw [hsq_lo]
          have hcoef : eps⁻¹ * ENNReal.ofReal A₂ ^ 2 =
              ENNReal.ofReal (4 * A₂ ^ 2 / t ^ 2) := by
            have hA2sq : ENNReal.ofReal A₂ ^ 2 = ENNReal.ofReal (A₂ ^ 2) :=
              (ENNReal.ofReal_pow hA₂ 2).symm
            rw [hA2sq]
            have heps_inv : eps⁻¹ = ENNReal.ofReal (4 / t ^ 2) := by
              unfold eps
              rw [← ENNReal.ofReal_inv_of_pos heps_pos]
              congr 1
              field_simp
              norm_num
            rw [heps_inv, ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            field_simp
          have hmid : eps⁻¹ * ∫⁻ y : Pos, f y ≤
              eps⁻¹ * (ENNReal.ofReal A₂ ^ 2 *
                ∫⁻ z in {z : Pos | ‖Q z‖ ≤ t}, ENNReal.ofReal (‖Q z‖ ^ (2 : ℝ))) := by
            gcongr
          have heq : eps⁻¹ * (ENNReal.ofReal A₂ ^ 2 *
                ∫⁻ z in {z : Pos | ‖Q z‖ ≤ t}, ENNReal.ofReal (‖Q z‖ ^ (2 : ℝ))) =
              ENNReal.ofReal (4 * A₂ ^ 2 / t ^ 2) *
                ∫⁻ z in {z : Pos | ‖Q z‖ ≤ t}, ENNReal.ofReal (‖Q z‖ ^ (2 : ℝ)) := by
            rw [← mul_assoc, hcoef]
          exact hmeas_le.trans (hmid.trans_eq heq)

end VPFPChaos.Tracking.A2
