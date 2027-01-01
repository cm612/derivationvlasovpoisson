module

public import VPFPChaos.Tracking.A3.Maximal
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# A3 support: good-lambda and layer-cake core for the centred maximal function

This file proves the monotonicity/subadditivity of the maximal function of `Maximal.lean`
and its strong `L^p` estimate for `p > 1`, using the weak `(1,1)` estimate and the
Cavalieri/layer-cake formula.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A3

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal Pointwise Topology

/-- Monotonicity of the ball average. -/
lemma trkA3_avg_mono {f g : Pos → ℝ≥0∞} (hfg : f ≤ g) (x : Pos) (r : ℝ) :
    trkA3_avg f x r ≤ trkA3_avg g x r := by
  unfold trkA3_avg
  exact mul_le_mul_of_nonneg_left (lintegral_mono fun y => hfg y) bot_le

/-- Monotonicity of the maximal function. -/
lemma trkA3_M_mono {f g : Pos → ℝ≥0∞} (hfg : f ≤ g) (x : Pos) :
    trkA3_M f x ≤ trkA3_M g x := by
  unfold trkA3_M
  refine iSup_le fun q => iSup_le fun hq => ?_
  exact (trkA3_avg_mono hfg x (q : ℝ)).trans (le_iSup₂ (f := fun (q : ℚ) (_ : 0 < (q : ℝ)) =>
    trkA3_avg g x (q : ℝ)) q hq)

/-- Pointwise bound of a maximal function by a constant. -/
lemma trkA3_M_le_const {f : Pos → ℝ≥0∞} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ x, f x ≤ ENNReal.ofReal B) (x : Pos) :
    trkA3_M f x ≤ ENNReal.ofReal B := by
  unfold trkA3_M
  refine iSup_le fun q => iSup_le fun hq => ?_
  have hq0 : 0 < (q : ℝ) := hq
  have hVne0 : volume (ball x (q : ℝ)) ≠ 0 :=
    trkA3_volume_ball_ne_zero hq0
  have hVtop : volume (ball x (q : ℝ)) ≠ ⊤ := trkA3_volume_ball_ne_top
  calc trkA3_avg f x (q : ℝ)
      = (volume (ball x (q : ℝ)))⁻¹ * ∫⁻ y in ball x (q : ℝ), f y := rfl
    _ ≤ (volume (ball x (q : ℝ)))⁻¹ *
          ∫⁻ y in ball x (q : ℝ), ENNReal.ofReal B := by
        exact mul_le_mul_of_nonneg_left (lintegral_mono fun y => hf y) bot_le
    _ = (volume (ball x (q : ℝ)))⁻¹ *
          (ENNReal.ofReal B * volume (ball x (q : ℝ))) := by
        congr 1
        simp [lintegral_const, mul_comm]
    _ = ENNReal.ofReal B := by
        rw [mul_comm (ENNReal.ofReal B) (volume (ball x (q : ℝ))),
          ← mul_assoc, ENNReal.inv_mul_cancel hVne0 hVtop, one_mul]

/-- Subadditivity of the maximal function. -/
lemma trkA3_M_add_le {f g : Pos → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (x : Pos) :
    trkA3_M (fun y => f y + g y) x ≤ trkA3_M f x + trkA3_M g x := by
  unfold trkA3_M
  refine iSup_le fun q => iSup_le fun hq => ?_
  have hint : (∫⁻ y in ball x (q : ℝ), (f y + g y) ∂(volume : Measure Pos)) =
      ∫⁻ y in ball x (q : ℝ), f y ∂(volume : Measure Pos) +
        ∫⁻ y in ball x (q : ℝ), g y ∂(volume : Measure Pos) := by
    simpa only [Pi.add_apply] using
      lintegral_add_left (μ := (volume : Measure Pos).restrict (ball x (q : ℝ)))
        hf (g := g)
  have hfun : trkA3_avg (fun y => f y + g y) x (q : ℝ) =
      trkA3_avg f x (q : ℝ) + trkA3_avg g x (q : ℝ) := by
    simp only [trkA3_avg]
    rw [hint, mul_add]
  rw [hfun]
  have h1 : trkA3_avg f x (q : ℝ) ≤ trkA3_M f x :=
    le_iSup₂ (f := fun (q : ℚ) (_ : 0 < (q : ℝ)) => trkA3_avg f x (q : ℝ)) q hq
  have h2 : trkA3_avg g x (q : ℝ) ≤ trkA3_M g x :=
    le_iSup₂ (f := fun (q : ℚ) (_ : 0 < (q : ℝ)) => trkA3_avg g x (q : ℝ)) q hq
  exact add_le_add h1 h2


/-- Good-lambda inequality for the centred maximal function: at threshold `2t`, the level
set is controlled by the tail of `f` above `t`. -/
lemma trkA3_good_lambda {f : Pos → ℝ≥0∞} (hf : Measurable f) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (2 * t) * volume {x : Pos | ENNReal.ofReal (2 * t) < trkA3_M f x} ≤
      250 * ∫⁻ x in {x : Pos | ENNReal.ofReal t < f x}, f x := by
  let s : ℝ≥0∞ := ENNReal.ofReal t
  have hs2 : ENNReal.ofReal (2 * t) = 2 * s := by
    rw [show 2 * t = (2 : ℝ) * t from rfl, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [s]
  let A : Set Pos := {x : Pos | s < f x}
  have hAmeas : MeasurableSet A := measurableSet_lt measurable_const hf
  let fhi : Pos → ℝ≥0∞ := A.indicator f
  let flo : Pos → ℝ≥0∞ := Aᶜ.indicator f
  have hfhimeas : Measurable fhi := hf.indicator hAmeas
  have hflomeas : Measurable flo := hf.indicator hAmeas.compl
  have hsum : ∀ x, f x = flo x + fhi x := by
    intro x
    by_cases hx : x ∈ A
    · have hxA : x ∉ Aᶜ := by simpa using hx
      have h1 : flo x = 0 := by
        simp only [flo]
        exact Set.indicator_of_notMem hxA f
      have h2 : fhi x = f x := by
        simp only [fhi]
        exact Set.indicator_of_mem hx f
      rw [h1, h2]
      simp
    · have hxA : x ∈ Aᶜ := by simpa using hx
      have h1 : flo x = f x := by
        simp only [flo]
        exact Set.indicator_of_mem hxA f
      have h2 : fhi x = 0 := by
        simp only [fhi]
        exact Set.indicator_of_notMem hx f
      rw [h1, h2]
      simp
  have hflo_le : ∀ x, flo x ≤ ENNReal.ofReal t := by
    intro x
    by_cases hx : x ∈ A
    · have hxA : x ∉ Aᶜ := by simpa using hx
      have h1 : flo x = 0 := by
        simp only [flo]
        exact Set.indicator_of_notMem hxA f
      rw [h1]
      exact bot_le
    · have hxA : x ∈ Aᶜ := by simpa using hx
      have h1 : flo x = f x := by
        simp only [flo]
        exact Set.indicator_of_mem hxA f
      rw [h1]
      have hnot : ¬ s < f x := fun h => hx (show x ∈ A from h)
      exact le_of_not_gt hnot
  have hMflo : ∀ x, trkA3_M flo x ≤ ENNReal.ofReal t := fun x =>
    trkA3_M_le_const ht.le hflo_le x
  have hMsum : ∀ x, trkA3_M f x ≤ trkA3_M flo x + trkA3_M fhi x := by
    intro x
    have hf_eq : f = fun y => flo y + fhi y := funext fun y => hsum y
    rw [hf_eq]
    exact trkA3_M_add_le hflomeas hfhimeas x
  have hsubset : {x : Pos | ENNReal.ofReal (2 * t) < trkA3_M f x} ⊆
      {x : Pos | ENNReal.ofReal t < trkA3_M fhi x} := by
    intro x hx
    by_contra hnot
    have hle : trkA3_M fhi x ≤ ENNReal.ofReal t := le_of_not_gt hnot
    have hle2 : trkA3_M f x ≤ ENNReal.ofReal (2 * t) := by
      calc trkA3_M f x ≤ trkA3_M flo x + trkA3_M fhi x := hMsum x
        _ ≤ ENNReal.ofReal t + ENNReal.ofReal t := add_le_add (hMflo x) hle
        _ = ENNReal.ofReal (2 * t) := by
            rw [← ENNReal.ofReal_add ht.le ht.le]
            congr 1
            ring
    exact not_lt_of_ge hle2 hx
  have hweak := trkA3_M_weak hfhimeas (lam := ENNReal.ofReal t)
    (ENNReal.ofReal_pos.mpr ht) ENNReal.ofReal_ne_top
  have hAint : ∫⁻ x : Pos, fhi x = ∫⁻ x in A, f x := by
    simp only [fhi]
    exact lintegral_indicator hAmeas f
  calc ENNReal.ofReal (2 * t) * volume {x : Pos | ENNReal.ofReal (2 * t) < trkA3_M f x}
      ≤ ENNReal.ofReal (2 * t) * volume {x : Pos | ENNReal.ofReal t < trkA3_M fhi x} := by
        exact mul_le_mul_of_nonneg_left (measure_mono hsubset) bot_le
    _ = 2 * (ENNReal.ofReal t * volume {x : Pos | ENNReal.ofReal t < trkA3_M fhi x}) := by
        rw [hs2, mul_assoc]
    _ ≤ 2 * (125 * ∫⁻ x : Pos, fhi x) := by
        exact mul_le_mul_of_nonneg_left hweak bot_le
    _ = 250 * ∫⁻ x in A, f x := by
        rw [hAint]
        rw [← mul_assoc]
        norm_num
    _ = 250 * ∫⁻ x in {x : Pos | ENNReal.ofReal t < f x}, f x := rfl


/-- Integral of `t ↦ t^(p-2)` over `(0,b)` in `[0,∞]`. -/
lemma trkA3_lintegral_Ioo_rpow {p : ℝ} (hp : 1 < p) {b : ℝ} (hb : 0 ≤ b) :
    (∫⁻ t in Ioo (0 : ℝ) b, ENNReal.ofReal (t ^ (p - 2))) =
      ENNReal.ofReal (b ^ (p - 1) / (p - 1)) := by
  by_cases hb0 : b = 0
  · subst b
    have hp1 : p - 1 ≠ 0 := by linarith
    have hrr : (0 : ℝ) ^ (p - 1) / (p - 1) = 0 := by
      rw [Real.zero_rpow hp1]
      simp
    rw [hrr]
    simp
  have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hint_oo : IntegrableOn (fun t : ℝ => t ^ (p - 2)) (Ioo 0 b) volume := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff hbpos]
    linarith
  have hnn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioo 0 b)]
      (fun t : ℝ => t ^ (p - 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.rpow_nonneg ht.1.le _
  have hof := ofReal_integral_eq_lintegral_ofReal hint_oo hnn
  have hreal : (∫ t : ℝ, t ^ (p - 2) ∂((volume : Measure ℝ).restrict (Ioo 0 b))) =
      b ^ (p - 1) / (p - 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hbpos.le]
    rw [integral_rpow (Or.inl (by linarith))]
    rw [show p - 2 + 1 = p - 1 by ring]
    have hp1 : p - 1 ≠ 0 := by linarith
    simp [Real.zero_rpow hp1]
  rw [hreal] at hof
  exact hof.symm


/-- The inner `t`-integral appearing in the tail estimate, for a single real value `r ≥ 0`. -/
lemma trkA3_inner_rpow_tail {p : ℝ} (hp : 1 < p) {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 2)) *
      (if ENNReal.ofReal (t / 2) < ENNReal.ofReal r then ENNReal.ofReal r else 0))
      = ENNReal.ofReal (2 ^ (p - 1) / (p - 1)) * ENNReal.ofReal (r ^ p) := by
  by_cases hr0 : r = 0
  · subst r
    have : (Ioo (0 : ℝ) (2 * 0)) = (∅ : Set ℝ) := by simp
    -- the integrand vanishes on `Ioi 0`
    have hzero : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 2)) *
        (if ENNReal.ofReal (t / 2) < ENNReal.ofReal (0 : ℝ) then
          ENNReal.ofReal (0 : ℝ) else 0)) = 0 := by
      refine setLIntegral_eq_zero (measurableSet_Ioi) ?_
      intro t ht
      have hnot : ¬ ENNReal.ofReal (t / 2) < ENNReal.ofReal (0 : ℝ) := by
        simp
      simp [hnot]
    rw [hzero]
    have hp0 : p ≠ 0 := by linarith
    simp [Real.zero_rpow hp0]
  have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  have hmeasPow : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (p - 2))) := by
    fun_prop
  let S : Set ℝ := {t : ℝ | t ∈ Ioi (0 : ℝ) ∧ t / 2 < r}
  have hS_eq : S = Ioo (0 : ℝ) (2 * r) := by
    ext t
    constructor
    · intro ht
      obtain ⟨ht0, htr⟩ := ht
      exact ⟨ht0, by linarith⟩
    · intro ht
      obtain ⟨ht0, htr⟩ := ht
      exact ⟨ht0, by linarith⟩
  have hSmeas : MeasurableSet S := by
    rw [hS_eq]
    exact measurableSet_Ioo
  have hcongr : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 2)) *
        (if ENNReal.ofReal (t / 2) < ENNReal.ofReal r then ENNReal.ofReal r else 0))
      = ∫⁻ t in S, ENNReal.ofReal (t ^ (p - 2)) * ENNReal.ofReal r := by
    rw [← lintegral_indicator hSmeas
      (fun t => ENNReal.ofReal (t ^ (p - 2)) * ENNReal.ofReal r)]
    rw [← lintegral_indicator measurableSet_Ioi
      (fun t => ENNReal.ofReal (t ^ (p - 2)) *
        (if ENNReal.ofReal (t / 2) < ENNReal.ofReal r then ENNReal.ofReal r else 0))]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · have ht0 : 0 < t := ht
      have hlt : ENNReal.ofReal (t / 2) < ENNReal.ofReal r ↔ t / 2 < r := by
        rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by linarith)]
      by_cases htr : t / 2 < r
      · have htS : t ∈ S := ⟨ht, htr⟩
        rw [Set.indicator_of_mem ht, Set.indicator_of_mem htS]
        simp [hlt.mpr htr]
      · have htS : t ∉ S := fun h => htr h.2
        rw [Set.indicator_of_mem ht, Set.indicator_of_notMem htS]
        have hnot : ¬ ENNReal.ofReal (t / 2) < ENNReal.ofReal r := by
          rwa [hlt]
        simp [hnot]
    · have htS : t ∉ S := fun h => ht h.1
      rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem htS]
  rw [hcongr, hS_eq]
  rw [lintegral_mul_const _ hmeasPow]
  rw [trkA3_lintegral_Ioo_rpow hp (by positivity : 0 ≤ 2 * r)]
  -- algebra: `((2r)^(p-1)/(p-1)) * r = (2^(p-1)/(p-1)) * r^p`
  have hp1pos : 0 < p - 1 := by linarith
  have hA_nonneg : 0 ≤ (2 * r) ^ (p - 1) / (p - 1) :=
    div_nonneg (Real.rpow_nonneg (by positivity) _) hp1pos.le
  have hC_nonneg : 0 ≤ 2 ^ (p - 1) / (p - 1) :=
    div_nonneg (Real.rpow_nonneg (by norm_num) _) hp1pos.le
  have h2r : (2 * r) ^ (p - 1) = (2 : ℝ) ^ (p - 1) * r ^ (p - 1) :=
    Real.mul_rpow (by norm_num) hr
  have hrp : r ^ (p - 1) * r = r ^ p := by
    have hp1 : p - 1 + 1 = p := by ring
    rw [← Real.rpow_add_one hrpos.ne', hp1]
  have hreal : ((2 * r) ^ (p - 1) / (p - 1)) * r =
      (2 ^ (p - 1) / (p - 1)) * r ^ p := by
    calc ((2 * r) ^ (p - 1) / (p - 1)) * r
        = ((2 ^ (p - 1) * r ^ (p - 1)) / (p - 1)) * r := by rw [h2r]
      _ = (2 ^ (p - 1) / (p - 1)) * (r ^ (p - 1) * r) := by
          field_simp [hp1pos.ne']
      _ = (2 ^ (p - 1) / (p - 1)) * r ^ p := by rw [hrp]
  calc ENNReal.ofReal ((2 * r) ^ (p - 1) / (p - 1)) * ENNReal.ofReal r
      = ENNReal.ofReal (((2 * r) ^ (p - 1) / (p - 1)) * r) := by
        rw [ENNReal.ofReal_mul hA_nonneg]
    _ = ENNReal.ofReal ((2 ^ (p - 1) / (p - 1)) * r ^ p) := by rw [hreal]
    _ = ENNReal.ofReal (2 ^ (p - 1) / (p - 1)) * ENNReal.ofReal (r ^ p) := by
        rw [ENNReal.ofReal_mul hC_nonneg]


/-- Fubini reduction of the `L^p` tail integral to the `L^p` norm of `f`. -/
lemma trkA3_tail_fubini {f : Pos → ℝ≥0∞} (hf : Measurable f)
    {B : ℝ} (hB : 0 ≤ B) (hfb : ∀ x, f x ≤ ENNReal.ofReal B)
    {p : ℝ} (hp : 1 < p) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 2)) *
      ∫⁻ x in {x : Pos | ENNReal.ofReal (t / 2) < f x}, f x)
      ≤ ENNReal.ofReal (2 ^ (p - 1) / (p - 1)) * ∫⁻ x : Pos, f x ^ p := by
  let H : ℝ → Pos → ℝ≥0∞ := fun t x =>
    ENNReal.ofReal (t ^ (p - 2)) *
      ({x : Pos | ENNReal.ofReal (t / 2) < f x}.indicator f x)
  have hcond : MeasurableSet {q : ℝ × Pos | ENNReal.ofReal (q.1 / 2) < f q.2} := by
    have h1 : Measurable (fun q : ℝ × Pos => ENNReal.ofReal (q.1 / 2)) := by fun_prop
    have h2 : Measurable (fun q : ℝ × Pos => f q.2) := hf.comp measurable_snd
    exact measurableSet_lt h1 h2
  have hHmeas : Measurable (Function.uncurry H) := by
    have hpow : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (p - 2))) := by fun_prop
    have hbase : Measurable (fun q : ℝ × Pos =>
        ({x : Pos | ENNReal.ofReal (q.1 / 2) < f x}.indicator f q.2)) := by
      have : (fun q : ℝ × Pos =>
          ({x : Pos | ENNReal.ofReal (q.1 / 2) < f x}.indicator f q.2)) =
          fun q : ℝ × Pos => if ENNReal.ofReal (q.1 / 2) < f q.2 then f q.2 else 0 := by
        funext q
        by_cases hq : ENNReal.ofReal (q.1 / 2) < f q.2
        · rw [Set.indicator_of_mem (show q.2 ∈ {x : Pos | ENNReal.ofReal (q.1 / 2) < f x} from hq)]
          simp [hq]
        · rw [Set.indicator_of_notMem (show q.2 ∉ {x : Pos | ENNReal.ofReal (q.1 / 2) < f x} from hq)]
          simp [hq]
      rw [this]
      exact Measurable.ite hcond (hf.comp measurable_snd) measurable_const
    exact (hpow.comp measurable_fst).mul hbase
  have hL : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 2)) *
        ∫⁻ x in {x : Pos | ENNReal.ofReal (t / 2) < f x}, f x)
      = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : Pos, H t x ∂(volume : Measure Pos)
          ∂(volume : Measure ℝ) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have hset : MeasurableSet {x : Pos | ENNReal.ofReal (t / 2) < f x} :=
      measurableSet_lt measurable_const hf
    calc ENNReal.ofReal (t ^ (p - 2)) *
          ∫⁻ x in {x : Pos | ENNReal.ofReal (t / 2) < f x}, f x
        = ENNReal.ofReal (t ^ (p - 2)) *
            ∫⁻ x : Pos, ({x : Pos | ENNReal.ofReal (t / 2) < f x}.indicator f) x
              ∂(volume : Measure Pos) := by
          rw [lintegral_indicator hset f]
      _ = ∫⁻ x : Pos, ENNReal.ofReal (t ^ (p - 2)) *
            ({x : Pos | ENNReal.ofReal (t / 2) < f x}.indicator f) x
              ∂(volume : Measure Pos) := by
          rw [lintegral_const_mul _ (hf.indicator hset)]
      _ = ∫⁻ x : Pos, H t x ∂(volume : Measure Pos) := by rfl
  have hswap := lintegral_lintegral_swap
    (μ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ)))
    (ν := (volume : Measure Pos)) (f := H) hHmeas.aemeasurable
  have hR : (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : Pos, H t x ∂(volume : Measure Pos)
        ∂(volume : Measure ℝ))
      = ∫⁻ x : Pos, ∫⁻ t in Ioi (0 : ℝ), H t x ∂(volume : Measure ℝ)
          ∂(volume : Measure Pos) := hswap
  rw [hL, hR]
  calc (∫⁻ x : Pos, ∫⁻ t in Ioi (0 : ℝ), H t x ∂(volume : Measure ℝ)
        ∂(volume : Measure Pos))
      ≤ ∫⁻ x : Pos, ENNReal.ofReal (2 ^ (p - 1) / (p - 1)) * (f x ^ p)
          ∂(volume : Measure Pos) := by
        refine lintegral_mono fun x => ?_
        have hfx_le : f x ≤ ENNReal.ofReal B := hfb x
        have hfxtop : f x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfx_le
        let r : ℝ := (f x).toReal
        have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
        have hfx_eq : f x = ENNReal.ofReal r := (ENNReal.ofReal_toReal hfxtop).symm
        have hinner : (∫⁻ t in Ioi (0 : ℝ), H t x ∂(volume : Measure ℝ)) =
            ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 2)) *
              (if ENNReal.ofReal (t / 2) < ENNReal.ofReal r then ENNReal.ofReal r else 0) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          simp only [H]
          by_cases hcond' : ENNReal.ofReal (t / 2) < f x
          · have hmem : x ∈ {x : Pos | ENNReal.ofReal (t / 2) < f x} := hcond'
            rw [Set.indicator_of_mem hmem, hfx_eq]
            have hlt : ENNReal.ofReal (t / 2) < ENNReal.ofReal r := by rwa [← hfx_eq]
            simp [hlt]
          · have hnotmem : x ∉ {x : Pos | ENNReal.ofReal (t / 2) < f x} := hcond'
            rw [Set.indicator_of_notMem hnotmem]
            have hnotlt : ¬ ENNReal.ofReal (t / 2) < ENNReal.ofReal r := by rwa [← hfx_eq]
            rw [if_neg hnotlt]
        rw [hinner, trkA3_inner_rpow_tail hp hr0]
        have hp0 : 0 ≤ p := by linarith
        have hrw : f x ^ p = ENNReal.ofReal (r ^ p) := by
          rw [hfx_eq, ENNReal.ofReal_rpow_of_nonneg hr0 hp0]
        rw [hrw]
    _ = ENNReal.ofReal (2 ^ (p - 1) / (p - 1)) * ∫⁻ x : Pos, f x ^ p := by
        have hpowmeas : Measurable (fun x : Pos => f x ^ p) := by
          have hset : MeasurableSet {x : Pos | f x = ⊤} :=
            hf (measurableSet_singleton ⊤)
          have hfin_meas : Measurable (fun x : Pos => ENNReal.ofReal (((f x).toReal) ^ p)) := by
            have h2 : Measurable (fun x : Pos => ((f x).toReal) ^ p) := by fun_prop
            exact ENNReal.measurable_ofReal.comp h2
          have hfun : (fun x : Pos => f x ^ p) =
              fun x : Pos => if f x = ⊤ then ⊤ else ENNReal.ofReal (((f x).toReal) ^ p) := by
            funext x
            by_cases hx : f x = ⊤
            · simp [hx, ENNReal.top_rpow_of_pos (by linarith : 0 < p)]
            · simp only [hx, if_false]
              have hfx_r : f x = ENNReal.ofReal ((f x).toReal) :=
                (ENNReal.ofReal_toReal hx).symm
              calc f x ^ p = (ENNReal.ofReal ((f x).toReal)) ^ p := by
                    conv_lhs => rw [hfx_r]
                _ = ENNReal.ofReal (((f x).toReal) ^ p) :=
                    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
                      (by linarith : 0 ≤ p)
          rw [hfun]
          exact Measurable.ite hset measurable_const hfin_meas
        rw [lintegral_const_mul (μ := (volume : Measure Pos)) _ hpowmeas]


/-- Level-set bound obtained directly from the good-lambda inequality. -/
lemma trkA3_level_le {f : Pos → ℝ≥0∞} (hf : Measurable f) {t : ℝ} (ht : 0 < t) :
    volume {x : Pos | ENNReal.ofReal t < trkA3_M f x} ≤
      (ENNReal.ofReal t)⁻¹ *
        (250 * ∫⁻ x in {x : Pos | ENNReal.ofReal (t / 2) < f x}, f x) := by
  have ht2 : 0 < t / 2 := by positivity
  have hgl := trkA3_good_lambda hf ht2
  have h2t : 2 * (t / 2) = t := by ring
  rw [h2t] at hgl
  have htne0 : ENNReal.ofReal t ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr ht
  have httop : ENNReal.ofReal t ≠ ⊤ := ENNReal.ofReal_ne_top
  have h := mul_le_mul_of_nonneg_left hgl
    (bot_le : (0 : ℝ≥0∞) ≤ (ENNReal.ofReal t)⁻¹)
  rwa [← mul_assoc, ENNReal.inv_mul_cancel htne0 httop, one_mul] at h

end VPFPChaos.Tracking.A3
