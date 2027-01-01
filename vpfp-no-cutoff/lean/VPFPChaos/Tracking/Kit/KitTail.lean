module

public import VPFPChaos.Tracking.Statements
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Tracking kit: moment bounds from polynomial tails

Block-independent `trkKit_` tail-to-moment estimates: a strict tail bound
`Q{X > w} ≤ C w^{-s}` is upgraded to the weak one `Q{X ≥ w} ≤ C w^{-s}` by a
one-sided limit, and the layer-cake formula plus the exact power integral
`∫_1^∞ t^{-s/q} dt = q/(s-q)` gives
`∫ X^q dQ ≤ D + C q/(s-q)` whenever `Q univ ≤ D`; for a probability measure
`D = 1`, and for `Q = P.restrict E` this is a truncated moment on an event `E`
of measure at most `D`.

Main declarations: `trkKit_tail_le_of_tail_lt`,
`trkKit_lintegral_rpow_le_of_tail_le`,
`trkKit_lintegral_indicator_rpow_le_of_tail_le`,
`trkKit_lintegral_rpow_le_of_tail_lt`.
-/

@[expose] public section

namespace VPFPChaos.Tracking

open CoulombCutoff MeasureTheory Set Classical Filter Topology
open scoped NNReal ENNReal

/-- Upgrade a strict tail bound `Q{X > w}` to the weak one `Q{X ≥ w}`. -/
lemma trkKit_tail_le_of_tail_lt {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {X : Ω → ℝ≥0∞} {C s : ℝ}
    (htail : ∀ w : ℝ, 1 < w → Q {ω | ENNReal.ofReal w < X ω} ≤ ENNReal.ofReal (C * w ^ (-s))) :
    ∀ w : ℝ, 1 < w → Q {ω | ENNReal.ofReal w ≤ X ω} ≤ ENNReal.ofReal (C * w ^ (-s)) := by
  intro w hw
  have htend : Tendsto (fun v : ℝ => ENNReal.ofReal (C * v ^ (-s))) (𝓝[<] w)
      (𝓝 (ENNReal.ofReal (C * w ^ (-s)))) := by
    have hcont : ContinuousAt (fun v : ℝ => C * v ^ (-s)) w := by
      have h1 : ContinuousAt (fun v : ℝ => v ^ (-s)) w :=
        Real.continuousAt_rpow_const w (-s) (Or.inl (by linarith : w ≠ 0))
      exact continuousAt_const.mul h1
    have hof : ContinuousAt ENNReal.ofReal (C * w ^ (-s)) :=
      ENNReal.continuous_ofReal.continuousAt
    exact (hof.tendsto.comp hcont.tendsto).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto htend ?_
  have hmem : Ioo (1:ℝ) w ∈ 𝓝[<] w := Ioo_mem_nhdsLT hw
  filter_upwards [hmem] with v hv
  have hv1 : 1 < v := hv.1
  have hvw : v < w := hv.2
  have hsub : {ω : Ω | ENNReal.ofReal w ≤ X ω} ⊆ {ω : Ω | ENNReal.ofReal v < X ω} := by
    intro ω hω
    exact lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr hvw) hω
  calc Q {ω : Ω | ENNReal.ofReal w ≤ X ω}
      ≤ Q {ω : Ω | ENNReal.ofReal v < X ω} := measure_mono hsub
    _ ≤ ENNReal.ofReal (C * v ^ (-s)) := htail v hv1

/-- **Moment bound from a polynomial tail** (layer cake + Chebyshev integral).
If `X ≥ 0` is `Q`-aemeasurable, `Q univ ≤ D`, `0 < q < s`, `C, D ≥ 0` and
`Q{X ≥ w} ≤ C w^{-s}` for every `w > 1`, then `∫ X^q dQ ≤ D + C q/(s-q)`. -/
lemma trkKit_lintegral_rpow_le_of_tail_le {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {X : Ω → ℝ≥0∞} (hX : AEMeasurable X Q) {q s C D : ℝ}
    (hq : 0 < q) (hqs : q < s) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hQuniv : Q Set.univ ≤ ENNReal.ofReal D)
    (htail : ∀ w : ℝ, 1 < w → Q {ω | ENNReal.ofReal w ≤ X ω} ≤ ENNReal.ofReal (C * w ^ (-s))) :
    ∫⁻ ω, X ω ^ q ∂Q ≤ ENNReal.ofReal (D + C * q / (s - q)) := by
  have hqt : 0 < 1 / q := by positivity
  have hsq : 0 < s - q := by linarith
  have hXq : AEMeasurable (fun ω => X ω ^ q) Q := hX.pow_const q
  rw [lintegral_eq_lintegral_measure_ofReal_le Q hXq]
  -- for `t > 0`, `{t ≤ X^q} = {t^{1/q} ≤ X}`
  have hfun : ∀ t : ℝ, 0 < t → Q {ω | ENNReal.ofReal t ≤ X ω ^ q}
      = Q {ω | ENNReal.ofReal (t ^ (1 / q)) ≤ X ω} := by
    intro t ht
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      have h1 := ENNReal.rpow_le_rpow h hqt.le
      have h2 : (X ω ^ q) ^ (1 / q) = X ω := by
        rw [← ENNReal.rpow_mul]
        have hmul : q * (1 / q) = 1 := by field_simp
        rw [hmul, ENNReal.rpow_one]
      have h3 : (ENNReal.ofReal t) ^ (1 / q) = ENNReal.ofReal (t ^ (1 / q)) :=
        ENNReal.ofReal_rpow_of_nonneg ht.le hqt.le
      rwa [h3, h2] at h1
    · intro h
      have h1 := ENNReal.rpow_le_rpow h hq.le
      have h2 : ENNReal.ofReal (t ^ (1 / q)) ^ q = ENNReal.ofReal t := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ht.le _) hq.le]
        congr 1
        rw [← Real.rpow_mul ht.le (1 / q) q]
        rw [one_div, inv_mul_cancel₀ hq.ne', Real.rpow_one]
      rwa [h2] at h1
  have hcongr : (fun t => Q {ω | ENNReal.ofReal t ≤ X ω ^ q})
      =ᵐ[volume.restrict (Ioi (0:ℝ))] (fun t => Q {ω | ENNReal.ofReal (t ^ (1 / q)) ≤ X ω}) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hfun t ht
  rw [lintegral_congr_ae hcongr]
  set F : ℝ → ℝ≥0∞ := fun t => Q {ω | ENNReal.ofReal (t ^ (1 / q)) ≤ X ω} with hF
  -- split `(0,∞) = (0,1] ∪ (1,∞)`
  have hunion : Ioc (0:ℝ) 1 ∪ Ioi (1:ℝ) = Ioi (0:ℝ) := by
    ext t
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (⟨h0, h1⟩ | h1) <;> linarith
    · intro h0
      by_cases h : t ≤ 1
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr (not_le.mp h)
  have hdisj : Disjoint (Ioc (0:ℝ) 1) (Ioi (1:ℝ)) := by
    rw [Set.disjoint_left]
    intro a ha hb
    simp only [mem_Ioc, mem_Ioi] at ha hb
    linarith [ha.2, hb]
  have hsplit : (∫⁻ t in Ioi (0:ℝ), F t)
      = (∫⁻ t in Ioc (0:ℝ) 1, F t) + (∫⁻ t in Ioi (1:ℝ), F t) := by
    conv_lhs => rw [← hunion]
    exact lintegral_union (f := F) (μ := volume) (A := Ioc (0:ℝ) 1) (B := Ioi (1:ℝ))
      measurableSet_Ioi hdisj
  -- the part on `(0,1]` is at most `D`
  have hle1 : ∫⁻ t in Ioc (0:ℝ) 1, F t ≤ ENNReal.ofReal D := by
    calc ∫⁻ t in Ioc (0:ℝ) 1, F t
        ≤ ∫⁻ _t in Ioc (0:ℝ) 1, ENNReal.ofReal D := by
          apply lintegral_mono
          intro t
          exact le_trans (measure_mono (subset_univ _)) hQuniv
      _ = ENNReal.ofReal D * volume (Ioc (0:ℝ) 1) := by
          rw [lintegral_const]
          simp [Measure.restrict_apply]
      _ = ENNReal.ofReal D := by
          rw [Real.volume_Ioc]
          simp
  -- the part on `(1,∞)` is the integrable power tail
  have hFbound : ∀ t ∈ Ioi (1:ℝ), F t ≤ ENNReal.ofReal (C * t ^ (-(s / q))) := by
    intro t ht
    have ht1 : (1:ℝ) < t := ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht1
    have hw1 : 1 < t ^ (1 / q) := by
      have h := Real.rpow_lt_rpow (by norm_num : (0:ℝ) ≤ 1) ht1 hqt
      simpa using h
    have h := htail (t ^ (1 / q)) hw1
    have heq : C * (t ^ (1 / q)) ^ (-s) = C * t ^ (-(s / q)) := by
      congr 1
      rw [← Real.rpow_mul ht0.le (1 / q) (-s)]
      congr 1
      field_simp
    rw [heq] at h
    exact h
  have hI1 : ∫⁻ t in Ioi (1:ℝ), F t
      ≤ ∫⁻ t in Ioi (1:ℝ), ENNReal.ofReal (C * t ^ (-(s / q))) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hFbound t ht
  have hsq' : 1 < s / q := by
    rw [lt_div_iff₀ hq]
    linarith
  have ha : -(s / q) < -1 := by linarith
  have hInt : IntegrableOn (fun t : ℝ => t ^ (-(s / q))) (Ioi (1:ℝ)) volume :=
    integrableOn_Ioi_rpow_of_lt (a := -(s / q)) (c := 1) ha zero_lt_one
  have hIntC : IntegrableOn (fun t : ℝ => C * t ^ (-(s / q))) (Ioi (1:ℝ)) volume :=
    hInt.const_mul C
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (1:ℝ))] (fun t : ℝ => C * t ^ (-(s / q))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0:ℝ) < t := lt_trans zero_lt_one ht
    positivity
  have hint_eq : ∫⁻ t in Ioi (1:ℝ), ENNReal.ofReal (C * t ^ (-(s / q)))
      = ENNReal.ofReal (C * q / (s - q)) := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hIntC hnn]
    congr 1
    rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt ha zero_lt_one]
    have ha1 : -(s / q) + 1 = (q - s) / q := by
      field_simp
      ring
    rw [ha1, Real.one_rpow]
    have hne : (q - s) ≠ 0 := by linarith
    field_simp
    ring
  calc (∫⁻ t in Ioi (0:ℝ), F t)
      = (∫⁻ t in Ioc (0:ℝ) 1, F t) + (∫⁻ t in Ioi (1:ℝ), F t) := hsplit
    _ ≤ ENNReal.ofReal D + ENNReal.ofReal (C * q / (s - q)) :=
        add_le_add hle1 (le_trans hI1 (le_of_eq hint_eq))
    _ = ENNReal.ofReal (D + C * q / (s - q)) := by
        rw [← ENNReal.ofReal_add hD (by positivity)]

/-- Probability-measure version (`D = 1`) of
`trkKit_lintegral_rpow_le_of_tail_le`. -/
lemma trkKit_lintegral_rpow_le_of_tail_le_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P) {q s C : ℝ}
    (hq : 0 < q) (hqs : q < s) (hC : 0 ≤ C)
    (htail : ∀ w : ℝ, 1 < w → P {ω | ENNReal.ofReal w ≤ X ω} ≤ ENNReal.ofReal (C * w ^ (-s))) :
    ∫⁻ ω, X ω ^ q ∂P ≤ ENNReal.ofReal (1 + C * q / (s - q)) := by
  have h := trkKit_lintegral_rpow_le_of_tail_le (Q := P) (D := 1) hX hq hqs hC
    (by norm_num) (by rw [measure_univ]; simp) htail
  simpa using h

/-- **Moment bound from a strict polynomial tail** on a probability space. -/
lemma trkKit_lintegral_rpow_le_of_tail_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} (hX : AEMeasurable X P) {q s C : ℝ}
    (hq : 0 < q) (hqs : q < s) (hC : 0 ≤ C)
    (htail : ∀ w : ℝ, 1 < w → P {ω | ENNReal.ofReal w < X ω} ≤ ENNReal.ofReal (C * w ^ (-s))) :
    ∫⁻ ω, X ω ^ q ∂P ≤ ENNReal.ofReal (1 + C * q / (s - q)) :=
  trkKit_lintegral_rpow_le_of_tail_le_prob hX hq hqs hC (trkKit_tail_le_of_tail_lt htail)

/-- **Truncated moment bound on an event**: for measurable `E` with `P E ≤ D`,
the `q`-th moment of `X` restricted to `E` is at most `D + C q/(s-q)`. -/
lemma trkKit_lintegral_indicator_rpow_le_of_tail_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ≥0∞} (hX : Measurable X) {q s C D : ℝ}
    (hq : 0 < q) (hqs : q < s) (hC : 0 ≤ C) (hD : 0 ≤ D)
    {E : Set Ω} (hE : MeasurableSet E) (hPE : P E ≤ ENNReal.ofReal D)
    (htail : ∀ w : ℝ, 1 < w → P {ω | ENNReal.ofReal w ≤ X ω} ≤ ENNReal.ofReal (C * w ^ (-s))) :
    ∫⁻ ω, E.indicator (fun ω => X ω ^ q) ω ∂P ≤ ENNReal.ofReal (D + C * q / (s - q)) := by
  have hrew : ∫⁻ ω, E.indicator (fun ω => X ω ^ q) ω ∂P
      = ∫⁻ ω, X ω ^ q ∂(P.restrict E) := by
    rw [lintegral_indicator hE]
  rw [hrew]
  refine trkKit_lintegral_rpow_le_of_tail_le (Q := P.restrict E) (D := D)
    (hX.aemeasurable.mono_measure Measure.restrict_le_self) hq hqs hC hD ?_ ?_
  · rw [Measure.restrict_apply_univ]
    exact hPE
  · intro w hw
    have hS : MeasurableSet {ω : Ω | ENNReal.ofReal w ≤ X ω} :=
      measurableSet_le measurable_const hX
    rw [Measure.restrict_apply hS]
    exact le_trans (measure_mono (inter_subset_left)) (htail w hw)

/-- Strict-tail version of `trkKit_lintegral_indicator_rpow_le_of_tail_le`. -/
lemma trkKit_lintegral_indicator_rpow_le_of_tail_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ≥0∞} (hX : Measurable X) {q s C D : ℝ}
    (hq : 0 < q) (hqs : q < s) (hC : 0 ≤ C) (hD : 0 ≤ D)
    {E : Set Ω} (hE : MeasurableSet E) (hPE : P E ≤ ENNReal.ofReal D)
    (htail : ∀ w : ℝ, 1 < w → P {ω | ENNReal.ofReal w < X ω} ≤ ENNReal.ofReal (C * w ^ (-s))) :
    ∫⁻ ω, E.indicator (fun ω => X ω ^ q) ω ∂P ≤ ENNReal.ofReal (D + C * q / (s - q)) :=
  trkKit_lintegral_indicator_rpow_le_of_tail_le hX hq hqs hC hD hE hPE
    (trkKit_tail_le_of_tail_lt htail)

end VPFPChaos.Tracking
