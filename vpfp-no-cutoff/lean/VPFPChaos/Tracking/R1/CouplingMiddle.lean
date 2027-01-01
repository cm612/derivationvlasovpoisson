module

public import VPFPChaos.Tracking.R1.Density
public import VPFPChaos.Tracking.R1.FieldMap
public import VPFPChaos.Tracking.A3.TrkA3AllClosed
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import VPFPChaos.Tracking.R1.CouplingBase

/-!
# Block R1: comparison measures and the coupling estimate

This file defines the component measures of `trkR1_eta`, proves that
`trkR1_etaMeasure` is their normalized sum, identifies the A3 Coulomb field with
the adapted mollified field, and constructs an explicit product coupling whose
cost is bounded by the empirical distance and the `U` quantities.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R1

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A1
open VPFPChaos.Tracking.A2

/-- Elementary `p`-power bound for a sum of three nonnegative numbers. -/
lemma trkR1_add3_rpow_le {p : ℝ} (hp : 1 ≤ p) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) :
    (a + b + c) ^ p ≤ (3 : ℝ) ^ (p - 1) * (a ^ p + b ^ p + c ^ p) := by
  let f : Fin 3 → ℝ := fun i =>
    if i = 0 then a else if i = 1 then b else c
  have h := Real.rpow_sum_le_const_mul_sum_rpow (s := Finset.univ) (f := f) hp
  have hsum : (∑ i : Fin 3, |f i|) = a + b + c := by
    simp [f, Fin.sum_univ_three, abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hc]
  have hpow : (∑ i : Fin 3, |f i| ^ p) = a ^ p + b ^ p + c ^ p := by
    simp [f, Fin.sum_univ_three, abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hc]
  rw [hsum, hpow] at h
  simpa using h

/-- The `p`-th moment of a single component measure about its centre is bounded by
the `p`-th power of the support radius `r_i/8`. -/
lemma trkR1_component_moment_le {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : 1 ≤ N) (X : Fin N → Pos) (i : Fin N)
    {p : ℝ} (hp : 0 ≤ p) :
    (∫⁻ x : Pos, ENNReal.ofReal (‖x - X i‖ ^ p)
        ∂(trkR1_componentMeasure φ M X i)) ≤
      ENNReal.ofReal ((trkR1Radius M (trkR1Ell N) N X i / 8) ^ p) := by
  let g : Pos → ℝ := fun x =>
    trkR1Mollify φ (trkR1Radius M (trkR1Ell N) N X i / 4) (x - X i)
  have hg_meas : Measurable g := by
    dsimp [g]
    exact trkR1_term_measurable hφ hN X i
  have hG_meas : Measurable fun x : Pos => ENNReal.ofReal (‖x - X i‖ ^ p) := by
    have hcont : Continuous fun x : Pos => ‖x - X i‖ ^ p :=
      ((continuous_id.sub continuous_const).norm).rpow_const (fun x => Or.inr hp)
    exact hcont.measurable.ennreal_ofReal
  have hIntEq : (∫⁻ x : Pos, ENNReal.ofReal (‖x - X i‖ ^ p)
        ∂(trkR1_componentMeasure φ M X i)) =
      ∫⁻ x : Pos, ENNReal.ofReal (g x) * ENNReal.ofReal (‖x - X i‖ ^ p) := by
    dsimp [trkR1_componentMeasure]
    exact lintegral_withDensity_eq_lintegral_mul₀ (μ := (volume : Measure Pos))
      hg_meas.ennreal_ofReal.aemeasurable hG_meas.aemeasurable
  have hg_nonneg : ∀ x, 0 ≤ g x := by
    intro x
    have ha : 0 < trkR1Radius M (trkR1Ell N) N X i / 4 := by
      linarith [trkR1_radius_pos (M := M) hN X i]
    dsimp [g]
    unfold trkR1Mollify
    exact mul_nonneg (by positivity) (hφ.2.1 _)
  have hsupport_le : ∀ x : Pos, g x ≠ 0 →
      ‖x - X i‖ ≤ trkR1Radius M (trkR1Ell N) N X i / 8 := by
    intro x hx
    have ha : 0 < trkR1Radius M (trkR1Ell N) N X i / 4 := by
      linarith [trkR1_radius_pos (M := M) hN X i]
    have hA1 : trkA1_Mollifier φ := trkR1_to_A1_mollifier hφ
    have h := trkA1_phiA_support hA1 ha (by simpa [g, trkR1_mollify_eq_phiA] using hx)
    calc ‖x - X i‖ ≤ (trkR1Radius M (trkR1Ell N) N X i / 4) / 2 := h
      _ = trkR1Radius M (trkR1Ell N) N X i / 8 := by ring
  have hpt : ∀ x : Pos, ENNReal.ofReal (g x) * ENNReal.ofReal (‖x - X i‖ ^ p) ≤
      ENNReal.ofReal ((trkR1Radius M (trkR1Ell N) N X i / 8) ^ p) * ENNReal.ofReal (g x) := by
    intro x
    by_cases hg0 : g x = 0
    · simp [hg0]
    · have hle := hsupport_le x hg0
      have hpow : ‖x - X i‖ ^ p ≤ (trkR1Radius M (trkR1Ell N) N X i / 8) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) hle hp
      have hof : ENNReal.ofReal (‖x - X i‖ ^ p) ≤
          ENNReal.ofReal ((trkR1Radius M (trkR1Ell N) N X i / 8) ^ p) :=
        ENNReal.ofReal_le_ofReal hpow
      have := mul_le_mul_of_nonneg_right hof (by positivity : 0 ≤ ENNReal.ofReal (g x))
      calc ENNReal.ofReal (g x) * ENNReal.ofReal (‖x - X i‖ ^ p)
          = ENNReal.ofReal (‖x - X i‖ ^ p) * ENNReal.ofReal (g x) := mul_comm _ _
        _ ≤ ENNReal.ofReal ((trkR1Radius M (trkR1Ell N) N X i / 8) ^ p) *
              ENNReal.ofReal (g x) := this
  have hlin_g : (∫⁻ x : Pos, ENNReal.ofReal (g x)) = 1 := by
    haveI : IsProbabilityMeasure (trkR1_componentMeasure φ M X i) :=
      trkR1_componentMeasure_isProbability hφ hN X i
    have h1 : (trkR1_componentMeasure φ M X i) Set.univ = 1 := by simp
    dsimp [trkR1_componentMeasure] at h1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    exact h1
  calc (∫⁻ x : Pos, ENNReal.ofReal (‖x - X i‖ ^ p)
        ∂(trkR1_componentMeasure φ M X i))
      = ∫⁻ x : Pos, ENNReal.ofReal (g x) * ENNReal.ofReal (‖x - X i‖ ^ p) := hIntEq
    _ ≤ ∫⁻ x : Pos, ENNReal.ofReal ((trkR1Radius M (trkR1Ell N) N X i / 8) ^ p) *
          ENNReal.ofReal (g x) := lintegral_mono hpt
    _ = ENNReal.ofReal ((trkR1Radius M (trkR1Ell N) N X i / 8) ^ p) *
          ∫⁻ x : Pos, ENNReal.ofReal (g x) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal ((trkR1Radius M (trkR1Ell N) N X i / 8) ^ p) := by
        rw [hlin_g, mul_one]

/-- Product coupling cost for a single pair of component measures. -/
lemma trkR1_component_prod_cost_le {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M : ℝ} (hM : 0 < M) {N : ℕ} (hN : 1 ≤ N) (X Y : Fin N → Pos) (i : Fin N)
    {p : ℝ} (hp1 : 1 ≤ p) :
    (∫⁻ q : Pos × Pos, ENNReal.ofReal (‖q.1 - q.2‖ ^ p)
        ∂((trkR1_componentMeasure φ M X i).prod
          (trkR1_componentMeasure φ M Y i))) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (p - 1) *
        ((trkR1Radius M (trkR1Ell N) N X i / 8) ^ p +
          ‖X i - Y i‖ ^ p +
          (trkR1Radius M (trkR1Ell N) N Y i / 8) ^ p)) := by
  have hp0 : 0 ≤ p := le_trans zero_le_one hp1
  let μX : Measure Pos := trkR1_componentMeasure φ M X i
  let μY : Measure Pos := trkR1_componentMeasure φ M Y i
  haveI hXprob : IsProbabilityMeasure μX := trkR1_componentMeasure_isProbability hφ hN X i
  haveI hYprob : IsProbabilityMeasure μY := trkR1_componentMeasure_isProbability hφ hN Y i
  have hmeas_prod : Measurable fun q : Pos × Pos => ENNReal.ofReal (‖q.1 - q.2‖ ^ p) := by
    have hcont : Continuous fun q : Pos × Pos => ‖q.1 - q.2‖ ^ p :=
      ((continuous_fst.sub continuous_snd).norm).rpow_const (fun q => Or.inr hp0)
    exact hcont.measurable.ennreal_ofReal
  have hfubini : (∫⁻ q : Pos × Pos, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂(μX.prod μY)) =
      ∫⁻ x : Pos, ∫⁻ y : Pos, ENNReal.ofReal (‖x - y‖ ^ p) ∂μY ∂μX :=
    lintegral_prod _ hmeas_prod.aemeasurable
  -- pointwise three-term bound inside the inner integral
  have hinner (x : Pos) :
      (∫⁻ y : Pos, ENNReal.ofReal (‖x - y‖ ^ p) ∂μY) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (p - 1)) *
          (ENNReal.ofReal (‖x - X i‖ ^ p) +
            ENNReal.ofReal (‖X i - Y i‖ ^ p) +
            ENNReal.ofReal ((trkR1Radius M (trkR1Ell N) N Y i / 8) ^ p)) := by
    let a := ‖x - X i‖
    let b := ‖X i - Y i‖
    let d := fun y : Pos => ‖y - Y i‖
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    have hd : ∀ y, 0 ≤ d y := fun y => norm_nonneg _
    have hpt : ∀ y : Pos, ENNReal.ofReal (‖x - y‖ ^ p) ≤
        ENNReal.ofReal ((3 : ℝ) ^ (p - 1)) *
          (ENNReal.ofReal (a ^ p) + ENNReal.ofReal (b ^ p) + ENNReal.ofReal (d y ^ p)) := by
      intro y
      have hnorm : ‖x - y‖ ≤ a + b + d y := by
        have h1 : ‖x - y‖ ≤ ‖(x - X i) + (X i - Y i)‖ + ‖Y i - y‖ := by
          have heq : x - y = ((x - X i) + (X i - Y i)) + (Y i - y) := by abel
          rw [heq]
          exact norm_add_le _ _
        have h2 : ‖(x - X i) + (X i - Y i)‖ ≤ ‖x - X i‖ + ‖X i - Y i‖ :=
          norm_add_le _ _
        have h3 : ‖Y i - y‖ = d y := by
          dsimp [d]
          rw [norm_sub_rev]
        dsimp [a, b]
        linarith
      have hpow := trkR1_add3_rpow_le hp1 ha hb (hd y)
      have hle : ‖x - y‖ ^ p ≤ (3 : ℝ) ^ (p - 1) * (a ^ p + b ^ p + d y ^ p) :=
        le_trans (Real.rpow_le_rpow (norm_nonneg _) hnorm hp0) hpow
      have hof := ENNReal.ofReal_le_ofReal hle
      calc ENNReal.ofReal (‖x - y‖ ^ p)
          ≤ ENNReal.ofReal ((3 : ℝ) ^ (p - 1) * (a ^ p + b ^ p + d y ^ p)) := hof
        _ = ENNReal.ofReal ((3 : ℝ) ^ (p - 1)) *
              ENNReal.ofReal (a ^ p + b ^ p + d y ^ p) := by
            rw [ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal ((3 : ℝ) ^ (p - 1)) *
              (ENNReal.ofReal (a ^ p) + ENNReal.ofReal (b ^ p) + ENNReal.ofReal (d y ^ p)) := by
            congr 1
            rw [ENNReal.ofReal_add (by positivity : 0 ≤ a ^ p + b ^ p)
              (Real.rpow_nonneg (hd y) p)]
            rw [ENNReal.ofReal_add (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb p)]
    have hIntLe := lintegral_mono (μ := μY) hpt
    let C : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (p - 1))
    have hlin : (∫⁻ y : Pos, C *
          (ENNReal.ofReal (a ^ p) + ENNReal.ofReal (b ^ p) + ENNReal.ofReal (d y ^ p)) ∂μY) =
        C * ((ENNReal.ofReal (a ^ p) + ENNReal.ofReal (b ^ p)) +
          ∫⁻ y : Pos, ENNReal.ofReal (d y ^ p) ∂μY) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      have h1 : Measurable fun y : Pos =>
          ENNReal.ofReal (a ^ p) + ENNReal.ofReal (b ^ p) := measurable_const
      rw [lintegral_add_left h1]
      simp [lintegral_const, hYprob.measure_univ]
    have hmoment := trkR1_component_moment_le hφ hM hN Y i hp0
    calc (∫⁻ y : Pos, ENNReal.ofReal (‖x - y‖ ^ p) ∂μY)
        ≤ ∫⁻ y : Pos, C *
            (ENNReal.ofReal (a ^ p) + ENNReal.ofReal (b ^ p) + ENNReal.ofReal (d y ^ p)) ∂μY := hIntLe
      _ = C * ((ENNReal.ofReal (a ^ p) + ENNReal.ofReal (b ^ p)) +
            ∫⁻ y : Pos, ENNReal.ofReal (d y ^ p) ∂μY) := hlin
      _ ≤ C * ((ENNReal.ofReal (a ^ p) + ENNReal.ofReal (b ^ p)) +
            ENNReal.ofReal ((trkR1Radius M (trkR1Ell N) N Y i / 8) ^ p)) :=
          mul_le_mul' le_rfl (add_le_add le_rfl hmoment)
      _ = ENNReal.ofReal ((3 : ℝ) ^ (p - 1)) *
            (ENNReal.ofReal (a ^ p) + ENNReal.ofReal (b ^ p) +
              ENNReal.ofReal ((trkR1Radius M (trkR1Ell N) N Y i / 8) ^ p)) := by
          dsimp [C]
  -- integrate the inner estimate over x
  have hinner_int : (∫⁻ x : Pos, ∫⁻ y : Pos, ENNReal.ofReal (‖x - y‖ ^ p) ∂μY ∂μX) ≤
      ENNReal.ofReal ((3 : ℝ) ^ (p - 1)) *
        (∫⁻ x : Pos, (ENNReal.ofReal (‖x - X i‖ ^ p) +
            ENNReal.ofReal (‖X i - Y i‖ ^ p) +
            ENNReal.ofReal ((trkR1Radius M (trkR1Ell N) N Y i / 8) ^ p)) ∂μX) := by
    have hmeas_inner : Measurable fun x : Pos =>
        ENNReal.ofReal (‖x - X i‖ ^ p) := by
      have hcont : Continuous fun x : Pos => ‖x - X i‖ ^ p :=
        ((continuous_id.sub continuous_const).norm).rpow_const (fun x => Or.inr hp0)
      exact hcont.measurable.ennreal_ofReal
    -- pull constant C out of the x-integral
    have hstep : (∫⁻ x : Pos, ∫⁻ y : Pos, ENNReal.ofReal (‖x - y‖ ^ p) ∂μY ∂μX) ≤
        ∫⁻ x : Pos, ENNReal.ofReal ((3 : ℝ) ^ (p - 1)) *
          (ENNReal.ofReal (‖x - X i‖ ^ p) + ENNReal.ofReal (‖X i - Y i‖ ^ p) +
            ENNReal.ofReal ((trkR1Radius M (trkR1Ell N) N Y i / 8) ^ p)) ∂μX :=
      lintegral_mono fun x => hinner x
    calc (∫⁻ x : Pos, ∫⁻ y : Pos, ENNReal.ofReal (‖x - y‖ ^ p) ∂μY ∂μX)
        ≤ ∫⁻ x : Pos, ENNReal.ofReal ((3 : ℝ) ^ (p - 1)) *
            (ENNReal.ofReal (‖x - X i‖ ^ p) + ENNReal.ofReal (‖X i - Y i‖ ^ p) +
              ENNReal.ofReal ((trkR1Radius M (trkR1Ell N) N Y i / 8) ^ p)) ∂μX := hstep
      _ = ENNReal.ofReal ((3 : ℝ) ^ (p - 1)) *
            (∫⁻ x : Pos, (ENNReal.ofReal (‖x - X i‖ ^ p) +
              ENNReal.ofReal (‖X i - Y i‖ ^ p) +
              ENNReal.ofReal ((trkR1Radius M (trkR1Ell N) N Y i / 8) ^ p)) ∂μX) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have houter_eval : (∫⁻ x : Pos, (ENNReal.ofReal (‖x - X i‖ ^ p) +
        ENNReal.ofReal (‖X i - Y i‖ ^ p) +
        ENNReal.ofReal ((trkR1Radius M (trkR1Ell N) N Y i / 8) ^ p)) ∂μX) ≤
      ENNReal.ofReal ((trkR1Radius M (trkR1Ell N) N X i / 8) ^ p) +
        ENNReal.ofReal (‖X i - Y i‖ ^ p) +
        ENNReal.ofReal ((trkR1Radius M (trkR1Ell N) N Y i / 8) ^ p) := by
    have hinner_meas : Measurable fun x : Pos => ENNReal.ofReal (‖x - X i‖ ^ p) := by
      have hcont : Continuous fun x : Pos => ‖x - X i‖ ^ p :=
        ((continuous_id.sub continuous_const).norm).rpow_const (fun x => Or.inr hp0)
      exact hcont.measurable.ennreal_ofReal
    have hsplit1 : (∫⁻ x : Pos, (ENNReal.ofReal (‖x - X i‖ ^ p) +
          ENNReal.ofReal (‖X i - Y i‖ ^ p) +
          ENNReal.ofReal ((trkR1Radius M (trkR1Ell N) N Y i / 8) ^ p)) ∂μX) =
        (∫⁻ x : Pos, ENNReal.ofReal (‖x - X i‖ ^ p) ∂μX) +
          ENNReal.ofReal (‖X i - Y i‖ ^ p) +
          ENNReal.ofReal ((trkR1Radius M (trkR1Ell N) N Y i / 8) ^ p) := by
      have hconst1 : Measurable fun x : Pos =>
          ENNReal.ofReal (‖X i - Y i‖ ^ p) +
          ENNReal.ofReal ((trkR1Radius M (trkR1Ell N) N Y i / 8) ^ p) := measurable_const
      rw [lintegral_add_right _ measurable_const, lintegral_add_left hinner_meas]
      simp [lintegral_const, hXprob.measure_univ]
    rw [hsplit1]
    have hmoment : (∫⁻ x : Pos, ENNReal.ofReal (‖x - X i‖ ^ p) ∂μX) ≤
        ENNReal.ofReal ((trkR1Radius M (trkR1Ell N) N X i / 8) ^ p) :=
      trkR1_component_moment_le hφ hM hN X i hp0
    exact add_le_add (add_le_add hmoment le_rfl) le_rfl
  calc (∫⁻ q : Pos × Pos, ENNReal.ofReal (‖q.1 - q.2‖ ^ p) ∂(μX.prod μY))
      ≤ ENNReal.ofReal ((3 : ℝ) ^ (p - 1)) *
          (ENNReal.ofReal ((trkR1Radius M (trkR1Ell N) N X i / 8) ^ p) +
            ENNReal.ofReal (‖X i - Y i‖ ^ p) +
            ENNReal.ofReal ((trkR1Radius M (trkR1Ell N) N Y i / 8) ^ p)) :=
        le_trans hfubini.le (le_trans hinner_int (mul_le_mul' le_rfl houter_eval))
    _ = ENNReal.ofReal ((3 : ℝ) ^ (p - 1) *
          ((trkR1Radius M (trkR1Ell N) N X i / 8) ^ p +
            ‖X i - Y i‖ ^ p +
            (trkR1Radius M (trkR1Ell N) N Y i / 8) ^ p)) := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (3 : ℝ) ^ (p - 1))]
        congr 1
        have hrx : 0 ≤ trkR1Radius M (trkR1Ell N) N X i / 8 := by
          have := trkR1_radius_pos (M := M) hN X i
          positivity
        have hry : 0 ≤ trkR1Radius M (trkR1Ell N) N Y i / 8 := by
          have := trkR1_radius_pos (M := M) hN Y i
          positivity
        have hx0 : 0 ≤ (trkR1Radius M (trkR1Ell N) N X i / 8) ^ p :=
          Real.rpow_nonneg hrx p
        have hy0 : 0 ≤ (trkR1Radius M (trkR1Ell N) N Y i / 8) ^ p :=
          Real.rpow_nonneg hry p
        have hd0 : 0 ≤ ‖X i - Y i‖ ^ p :=
          Real.rpow_nonneg (norm_nonneg _) p
        rw [ENNReal.ofReal_add (add_nonneg hx0 hd0) hy0]
        rw [ENNReal.ofReal_add hx0 hd0]

/-- The explicit product coupling of the adapted measures of `X` and `Y`. -/
noncomputable def trkR1_couplingMeasure {N : ℕ} (φ : Pos → ℝ) (M : ℝ)
    (X Y : Fin N → Pos) : Measure (Pos × Pos) :=
  (N : ℝ≥0∞)⁻¹ •
    ∑ i : Fin N, (trkR1_componentMeasure φ M X i).prod
      (trkR1_componentMeasure φ M Y i)

/-- The first marginal of the explicit coupling is `trkR1_etaMeasure` of `X`. -/
lemma trkR1_couplingMeasure_fst {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M : ℝ} {N : ℕ} (hN : 1 ≤ N) (X Y : Fin N → Pos) :
    (trkR1_couplingMeasure φ M X Y).map Prod.fst = trkR1_etaMeasure φ M X := by
  calc (trkR1_couplingMeasure φ M X Y).map Prod.fst
      = ((N : ℝ≥0∞)⁻¹ •
          ∑ i : Fin N, (trkR1_componentMeasure φ M X i).prod
            (trkR1_componentMeasure φ M Y i)).map Prod.fst := rfl
    _ = (N : ℝ≥0∞)⁻¹ •
          Measure.map Prod.fst
            (∑ i : Fin N, (trkR1_componentMeasure φ M X i).prod
              (trkR1_componentMeasure φ M Y i)) :=
        Measure.map_smul _ measurable_fst.aemeasurable
    _ = (N : ℝ≥0∞)⁻¹ •
          ∑ i : Fin N, Measure.map Prod.fst
            ((trkR1_componentMeasure φ M X i).prod
              (trkR1_componentMeasure φ M Y i)) := by
        congr 1
        exact Measure.map_finset_sum (f := Prod.fst) (s := Finset.univ)
          (m := fun i => (trkR1_componentMeasure φ M X i).prod
            (trkR1_componentMeasure φ M Y i))
          measurable_fst.aemeasurable
    _ = (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, trkR1_componentMeasure φ M X i := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        haveI : IsProbabilityMeasure (trkR1_componentMeasure φ M Y i) :=
          trkR1_componentMeasure_isProbability (M := M) hφ hN Y i
        rw [Measure.map_fst_prod]
        simp
    _ = trkR1_etaMeasure φ M X := by
        rw [trkR1_etaMeasure_eq_sum_components hφ hN X]

/-- The second marginal of the explicit coupling is `trkR1_etaMeasure` of `Y`. -/
lemma trkR1_couplingMeasure_snd {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M : ℝ} {N : ℕ} (hN : 1 ≤ N) (X Y : Fin N → Pos) :
    (trkR1_couplingMeasure φ M X Y).map Prod.snd = trkR1_etaMeasure φ M Y := by
  calc (trkR1_couplingMeasure φ M X Y).map Prod.snd
      = ((N : ℝ≥0∞)⁻¹ •
          ∑ i : Fin N, (trkR1_componentMeasure φ M X i).prod
            (trkR1_componentMeasure φ M Y i)).map Prod.snd := rfl
    _ = (N : ℝ≥0∞)⁻¹ •
          Measure.map Prod.snd
            (∑ i : Fin N, (trkR1_componentMeasure φ M X i).prod
              (trkR1_componentMeasure φ M Y i)) :=
        Measure.map_smul _ measurable_snd.aemeasurable
    _ = (N : ℝ≥0∞)⁻¹ •
          ∑ i : Fin N, Measure.map Prod.snd
            ((trkR1_componentMeasure φ M X i).prod
              (trkR1_componentMeasure φ M Y i)) := by
        congr 1
        exact Measure.map_finset_sum (f := Prod.snd) (s := Finset.univ)
          (m := fun i => (trkR1_componentMeasure φ M X i).prod
            (trkR1_componentMeasure φ M Y i))
          measurable_snd.aemeasurable
    _ = (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, trkR1_componentMeasure φ M Y i := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        haveI : IsProbabilityMeasure (trkR1_componentMeasure φ M X i) :=
          trkR1_componentMeasure_isProbability (M := M) hφ hN X i
        haveI : IsProbabilityMeasure (trkR1_componentMeasure φ M Y i) :=
          trkR1_componentMeasure_isProbability (M := M) hφ hN Y i
        rw [Measure.map_snd_prod]
        simp
    _ = trkR1_etaMeasure φ M Y := by
        rw [trkR1_etaMeasure_eq_sum_components hφ hN Y]

end VPFPChaos.Tracking.R1

end
