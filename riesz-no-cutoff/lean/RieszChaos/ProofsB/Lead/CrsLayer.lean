module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology

/-- Antiderivative identity: `∫_{(R,∞)} 2 (a^3)⁻¹ = (R^2)⁻¹` (lintegral form). -/
theorem crs_tail_lint {R : ℝ} (hR : 0 < R) :
    ∫⁻ a in Ioi R, ENNReal.ofReal (2 * (a ^ 3)⁻¹) = ENNReal.ofReal ((R ^ 2)⁻¹) := by
  have hd : ∀ x ∈ Ioi R, HasDerivAt (fun x : ℝ => -(x ^ 2)⁻¹) (2 * (x ^ 3)⁻¹) x := by
    intro x hx
    have hx0 : 0 < x := lt_trans hR hx
    have h := ((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx0.ne')).neg
    convert h using 1
    field_simp
    push_cast
    ring
  have hlim : Tendsto (fun x : ℝ => -(x ^ 2)⁻¹) atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => (x ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
    simpa using h2.neg
  have hcont : ContinuousWithinAt (fun x : ℝ => -(x ^ 2)⁻¹) (Ici R) R := by
    apply ContinuousAt.continuousWithinAt
    exact ((continuous_pow 2).continuousAt.inv₀ (pow_ne_zero 2 hR.ne')).neg
  have hnn : ∀ x ∈ Ioi R, 0 ≤ 2 * (x ^ 3)⁻¹ := by
    intro x hx
    have hx0 : 0 < x := lt_trans hR hx
    positivity
  have hint : IntegrableOn (fun x : ℝ => 2 * (x ^ 3)⁻¹) (Ioi R) :=
    integrableOn_Ioi_deriv_of_nonneg hcont hd hnn hlim
  have hval : ∫ x in Ioi R, 2 * (x ^ 3)⁻¹ = (R ^ 2)⁻¹ := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hd hint hlim]
    simp
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint]
  exact (ae_restrict_mem measurableSet_Ioi).mono hnn


theorem crs_phi_nonpos {x : ℝ} (hx : x ≤ 0) : ENNReal.ofReal (2 * (x ^ 3)⁻¹) = 0 := by
  apply ENNReal.ofReal_eq_zero.mpr
  have h3 : x ^ 3 ≤ 0 := by
    have := pow_nonneg (neg_nonneg.mpr hx) 3
    nlinarith [sq_nonneg x]
  have : (x ^ 3)⁻¹ ≤ 0 := inv_nonpos.mpr h3
  linarith

theorem crs_tail_sq {A : ℝ} (hA : 0 < A) :
    ∫⁻ a in Ioi A, ENNReal.ofReal ((a ^ 2)⁻¹) = ENNReal.ofReal (A⁻¹) := by
  have hd : ∀ x ∈ Ioi A, HasDerivAt (fun x : ℝ => -x⁻¹) ((x ^ 2)⁻¹) x := by
    intro x hx
    have hx0 : 0 < x := lt_trans hA hx
    have h : HasDerivAt (fun y : ℝ => -y⁻¹) (-(-(x ^ 2)⁻¹)) x := (hasDerivAt_inv hx0.ne').neg
    rw [neg_neg] at h
    exact h
  have hlim : Tendsto (fun x : ℝ => -x⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  have hcont : ContinuousWithinAt (fun x : ℝ => -x⁻¹) (Ici A) A := by
    apply ContinuousAt.continuousWithinAt
    exact (continuousAt_id.inv₀ hA.ne').neg
  have hnn : ∀ x ∈ Ioi A, 0 ≤ (x ^ 2)⁻¹ := fun x _ => by positivity
  have hint : IntegrableOn (fun x : ℝ => (x ^ 2)⁻¹) (Ioi A) :=
    integrableOn_Ioi_deriv_of_nonneg hcont hd hnn hlim
  have hval : ∫ x in Ioi A, (x ^ 2)⁻¹ = A⁻¹ := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hd hint hlim]
    simp
  rw [← ofReal_integral_eq_lintegral_ofReal hint, hval]
  exact (ae_restrict_mem measurableSet_Ioi).mono hnn

theorem crs_min_cube {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) : (min a s) ^ 3 = min (a ^ 3) (s ^ 3) := by
  rcases le_total a s with h | h
  · rw [min_eq_left h, min_eq_left (pow_le_pow_left₀ ha h 3)]
  · rw [min_eq_right h, min_eq_right (pow_le_pow_left₀ hs h 3)]

theorem crs_const_Ioc (t : ℝ) (c : ENNReal) :
    ∫⁻ x, (Ioc 0 t).indicator (fun _ => c) x = c * ENNReal.ofReal t := by
  rw [lintegral_indicator_const measurableSet_Ioc, Real.volume_Ioc, sub_zero]

theorem crs_B1 {s : ℝ} (hs : 0 < s) :
    ∫⁻ x, ENNReal.ofReal (2 * (x ^ 3)⁻¹) * ENNReal.ofReal (min (x ^ 3) (s ^ 3)) ≤
      ENNReal.ofReal (3 * s) := by
  have hpt : ∀ x : ℝ, ENNReal.ofReal (2 * (x ^ 3)⁻¹) * ENNReal.ofReal (min (x ^ 3) (s ^ 3)) ≤
      (Ioc 0 s).indicator (fun _ => ENNReal.ofReal 2) x +
        (Ioi s).indicator (fun x => ENNReal.ofReal (s ^ 3) * ENNReal.ofReal (2 * (x ^ 3)⁻¹)) x := by
    intro x
    rcases le_or_gt x 0 with hx | hx
    · rw [crs_phi_nonpos hx, zero_mul]; exact zero_le
    rcases le_or_gt x s with hxs | hxs
    · have hxm : x ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hx.le hxs 3
      rw [min_eq_left hxm, Set.indicator_of_notMem (show x ∉ Ioi s from fun h => absurd hxs (not_le.mpr h)),
        Set.indicator_of_mem (show x ∈ Ioc 0 s from ⟨hx, hxs⟩), add_zero, ← ENNReal.ofReal_mul (by positivity)]
      apply le_of_eq
      congr 1
      have : (x ^ 3) ≠ 0 := by positivity
      field_simp
    · have hxm : s ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hs.le hxs.le 3
      rw [min_eq_right hxm, Set.indicator_of_notMem (show x ∉ Ioc 0 s from fun h => absurd h.2 (not_le.mpr hxs)),
        Set.indicator_of_mem (show x ∈ Ioi s from hxs), zero_add, mul_comm]
  calc ∫⁻ x, ENNReal.ofReal (2 * (x ^ 3)⁻¹) * ENNReal.ofReal (min (x ^ 3) (s ^ 3))
      ≤ ∫⁻ x, ((Ioc 0 s).indicator (fun _ => ENNReal.ofReal 2) x +
        (Ioi s).indicator (fun x => ENNReal.ofReal (s ^ 3) * ENNReal.ofReal (2 * (x ^ 3)⁻¹)) x) :=
          lintegral_mono hpt
    _ = ENNReal.ofReal 2 * ENNReal.ofReal s + ENNReal.ofReal (s ^ 3) * ENNReal.ofReal ((s ^ 2)⁻¹) := by
          rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioc)]
          rw [crs_const_Ioc, lintegral_indicator measurableSet_Ioi, lintegral_const_mul _ (by fun_prop),
            crs_tail_lint hs]
    _ = ENNReal.ofReal (3 * s) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          have : s ^ 3 * (s ^ 2)⁻¹ = s := by field_simp
          linarith


theorem crs_B2 {h : ℝ} (hh : 0 < h) :
    ∫⁻ x, ENNReal.ofReal (2 * (x ^ 3)⁻¹) * ENNReal.ofReal (min 1 (x ^ 3 / h ^ 3)) ≤
      ENNReal.ofReal (3 / h ^ 2) := by
  have hpt : ∀ x : ℝ, ENNReal.ofReal (2 * (x ^ 3)⁻¹) * ENNReal.ofReal (min 1 (x ^ 3 / h ^ 3)) ≤
      (Ioc 0 h).indicator (fun _ => ENNReal.ofReal (2 / h ^ 3)) x +
        (Ioi h).indicator (fun x => ENNReal.ofReal (2 * (x ^ 3)⁻¹)) x := by
    intro x
    rcases le_or_gt x 0 with hx | hx
    · rw [crs_phi_nonpos hx, zero_mul]; exact zero_le
    rcases le_or_gt x h with hxh | hxh
    · have hx3 : 0 < x ^ 3 := pow_pos hx 3
      have hle : x ^ 3 / h ^ 3 ≤ 1 := (div_le_one (pow_pos hh 3)).mpr (pow_le_pow_left₀ hx.le hxh 3)
      rw [min_eq_right hle, Set.indicator_of_notMem (show x ∉ Ioi h from fun h' => absurd hxh (not_le.mpr h')),
        Set.indicator_of_mem (show x ∈ Ioc 0 h from ⟨hx, hxh⟩), add_zero, ← ENNReal.ofReal_mul
        (mul_nonneg zero_le_two (inv_nonneg.mpr hx3.le))]
      apply le_of_eq
      congr 1
      have : x ^ 3 ≠ 0 := hx3.ne'
      have : h ^ 3 ≠ 0 := (pow_pos hh 3).ne'
      field_simp
    · have hge : 1 ≤ x ^ 3 / h ^ 3 := (one_le_div (pow_pos hh 3)).mpr (pow_le_pow_left₀ hh.le hxh.le 3)
      rw [min_eq_left hge, Set.indicator_of_notMem (show x ∉ Ioc 0 h from fun h' => absurd h'.2 (not_le.mpr hxh)),
        Set.indicator_of_mem (show x ∈ Ioi h from hxh), zero_add, ENNReal.ofReal_one, mul_one]
  calc ∫⁻ x, ENNReal.ofReal (2 * (x ^ 3)⁻¹) * ENNReal.ofReal (min 1 (x ^ 3 / h ^ 3))
      ≤ ∫⁻ x, ((Ioc 0 h).indicator (fun _ => ENNReal.ofReal (2 / h ^ 3)) x +
        (Ioi h).indicator (fun x => ENNReal.ofReal (2 * (x ^ 3)⁻¹)) x) := lintegral_mono hpt
    _ = ENNReal.ofReal (2 / h ^ 3) * ENNReal.ofReal h + ENNReal.ofReal ((h ^ 2)⁻¹) := by
          rw [lintegral_add_left (measurable_const.indicator measurableSet_Ioc), crs_const_Ioc,
            lintegral_indicator measurableSet_Ioi, crs_tail_lint hh]
    _ = ENNReal.ofReal (3 / h ^ 2) := by
          rw [← ENNReal.ofReal_mul (by have := pow_pos hh 3; positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          field_simp
          try ring

theorem crs_pt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal ((a ^ 2)⁻¹ * (b ^ 2)⁻¹) ≤
      ∫⁻ p : ℝ × ℝ, ({p : ℝ × ℝ | a < p.1 ∧ b < p.2}).indicator
        (fun p => ENNReal.ofReal (2 * (p.1 ^ 3)⁻¹) * ENNReal.ofReal (2 * (p.2 ^ 3)⁻¹)) p := by
  rcases eq_or_lt_of_le ha with rfl | ha
  · simp
  rcases eq_or_lt_of_le hb with rfl | hb
  · simp
  have hf : Measurable (fun x : ℝ => ENNReal.ofReal (2 * (x ^ 3)⁻¹)) := by fun_prop
  have hA : ENNReal.ofReal ((a ^ 2)⁻¹) = ∫⁻ x, (Ioi a).indicator (fun x => ENNReal.ofReal (2 * (x ^ 3)⁻¹)) x := by
    rw [lintegral_indicator measurableSet_Ioi, crs_tail_lint ha]
  have hB : ENNReal.ofReal ((b ^ 2)⁻¹) = ∫⁻ x, (Ioi b).indicator (fun x => ENNReal.ofReal (2 * (x ^ 3)⁻¹)) x := by
    rw [lintegral_indicator measurableSet_Ioi, crs_tail_lint hb]
  have hfa : Measurable (fun x : ℝ => (Ioi a).indicator (fun x => ENNReal.ofReal (2 * (x ^ 3)⁻¹)) x) :=
    hf.indicator measurableSet_Ioi
  have hgb : Measurable (fun x : ℝ => (Ioi b).indicator (fun x => ENNReal.ofReal (2 * (x ^ 3)⁻¹)) x) :=
    hf.indicator measurableSet_Ioi
  calc ENNReal.ofReal ((a ^ 2)⁻¹ * (b ^ 2)⁻¹) = ENNReal.ofReal ((a ^ 2)⁻¹) * ENNReal.ofReal ((b ^ 2)⁻¹) :=
        ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg a))
    _ = (∫⁻ x, (Ioi a).indicator (fun x => ENNReal.ofReal (2 * (x ^ 3)⁻¹)) x) *
          ∫⁻ x, (Ioi b).indicator (fun x => ENNReal.ofReal (2 * (x ^ 3)⁻¹)) x := by rw [← hA, ← hB]
    _ = ∫⁻ p : ℝ × ℝ, (Ioi a).indicator (fun x => ENNReal.ofReal (2 * (x ^ 3)⁻¹)) p.1 *
          (Ioi b).indicator (fun x => ENNReal.ofReal (2 * (x ^ 3)⁻¹)) p.2 := by
        rw [Measure.volume_eq_prod, lintegral_prod_mul hfa.aemeasurable hgb.aemeasurable]
    _ ≤ ∫⁻ p : ℝ × ℝ, ({p : ℝ × ℝ | a < p.1 ∧ b < p.2}).indicator
        (fun p => ENNReal.ofReal (2 * (p.1 ^ 3)⁻¹) * ENNReal.ofReal (2 * (p.2 ^ 3)⁻¹)) p :=
        (lintegral_congr fun p => by
          by_cases h1 : a < p.1 <;> by_cases h2 : b < p.2 <;> simp [Set.indicator_apply, h1, h2]).le

theorem crs_setLI_ind {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T S : Set Ω}
    (hT : MeasurableSet T) (hS : MeasurableSet S) (c : ENNReal) :
    ∫⁻ ω in T, S.indicator (fun _ => c) ω ∂P = c * P (T ∩ S) := by
  rw [← lintegral_indicator hT, Set.indicator_indicator, lintegral_indicator_const (hT.inter hS)]

theorem crs_core {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {R1 R2 : Ω → ℝ}
    (h1 : Measurable R1) (h2 : Measurable R2) (h10 : ∀ ω, 0 ≤ R1 ω) (h20 : ∀ ω, 0 ≤ R2 ω)
    {T : Set Ω} (hT : MeasurableSet T) :
    ∫⁻ ω in T, ENNReal.ofReal ((R1 ω ^ 2)⁻¹ * (R2 ω ^ 2)⁻¹) ∂P ≤
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (2 * (p.1 ^ 3)⁻¹) * ENNReal.ofReal (2 * (p.2 ^ 3)⁻¹) *
        P (T ∩ {ω | R1 ω < p.1 ∧ R2 ω < p.2}) := by
  have hpt : ∀ ω, ENNReal.ofReal ((R1 ω ^ 2)⁻¹ * (R2 ω ^ 2)⁻¹) ≤
      ∫⁻ p : ℝ × ℝ, ({p : ℝ × ℝ | R1 ω < p.1 ∧ R2 ω < p.2}).indicator
        (fun p => ENNReal.ofReal (2 * (p.1 ^ 3)⁻¹) * ENNReal.ofReal (2 * (p.2 ^ 3)⁻¹)) p :=
    fun ω => crs_pt (h10 ω) (h20 ω)
  have hφ : Measurable (fun x : ℝ => ENNReal.ofReal (2 * (x ^ 3)⁻¹)) := by fun_prop
  have hS : MeasurableSet {q : Ω × (ℝ × ℝ) | R1 q.1 < q.2.1 ∧ R2 q.1 < q.2.2} :=
    (measurableSet_lt (h1.comp measurable_fst) (measurable_fst.comp measurable_snd)).inter
      (measurableSet_lt (h2.comp measurable_fst) (measurable_snd.comp measurable_snd))
  have hEm : Measurable (fun q : Ω × (ℝ × ℝ) =>
      ({p : ℝ × ℝ | R1 q.1 < p.1 ∧ R2 q.1 < p.2}).indicator
        (fun p => ENNReal.ofReal (2 * (p.1 ^ 3)⁻¹) * ENNReal.ofReal (2 * (p.2 ^ 3)⁻¹)) q.2) := by
    have e : (fun q : Ω × (ℝ × ℝ) =>
        ({p : ℝ × ℝ | R1 q.1 < p.1 ∧ R2 q.1 < p.2}).indicator
          (fun p => ENNReal.ofReal (2 * (p.1 ^ 3)⁻¹) * ENNReal.ofReal (2 * (p.2 ^ 3)⁻¹)) q.2) =
        {q : Ω × (ℝ × ℝ) | R1 q.1 < q.2.1 ∧ R2 q.1 < q.2.2}.indicator
          (fun q => ENNReal.ofReal (2 * (q.2.1 ^ 3)⁻¹) * ENNReal.ofReal (2 * (q.2.2 ^ 3)⁻¹)) := by
      funext q
      simp only [Set.indicator_apply, Set.mem_setOf_eq]
    rw [e]
    exact Measurable.indicator (by fun_prop) hS
  have hSp : ∀ p : ℝ × ℝ, MeasurableSet {ω | R1 ω < p.1 ∧ R2 ω < p.2} := fun p =>
    (measurableSet_lt h1 measurable_const).inter (measurableSet_lt h2 measurable_const)
  calc ∫⁻ ω in T, ENNReal.ofReal ((R1 ω ^ 2)⁻¹ * (R2 ω ^ 2)⁻¹) ∂P
      ≤ ∫⁻ ω in T, (∫⁻ p : ℝ × ℝ, ({p : ℝ × ℝ | R1 ω < p.1 ∧ R2 ω < p.2}).indicator
        (fun p => ENNReal.ofReal (2 * (p.1 ^ 3)⁻¹) * ENNReal.ofReal (2 * (p.2 ^ 3)⁻¹)) p
        ∂(volume : Measure (ℝ × ℝ))) ∂P :=
          lintegral_mono fun ω => hpt ω
    _ = ∫⁻ p : ℝ × ℝ, (∫⁻ ω in T, ({p : ℝ × ℝ | R1 ω < p.1 ∧ R2 ω < p.2}).indicator
        (fun p => ENNReal.ofReal (2 * (p.1 ^ 3)⁻¹) * ENNReal.ofReal (2 * (p.2 ^ 3)⁻¹)) p ∂P)
        ∂(volume : Measure (ℝ × ℝ)) :=
          lintegral_lintegral_swap hEm.aemeasurable
    _ = ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (2 * (p.1 ^ 3)⁻¹) * ENNReal.ofReal (2 * (p.2 ^ 3)⁻¹) *
        P (T ∩ {ω | R1 ω < p.1 ∧ R2 ω < p.2}) := lintegral_congr fun p => by
          have e : (fun ω => ({p' : ℝ × ℝ | R1 ω < p'.1 ∧ R2 ω < p'.2}).indicator
              (fun p' => ENNReal.ofReal (2 * (p'.1 ^ 3)⁻¹) * ENNReal.ofReal (2 * (p'.2 ^ 3)⁻¹)) p) =
              {ω | R1 ω < p.1 ∧ R2 ω < p.2}.indicator
                (fun _ => ENNReal.ofReal (2 * (p.1 ^ 3)⁻¹) * ENNReal.ofReal (2 * (p.2 ^ 3)⁻¹)) := by
            funext ω
            simp only [Set.indicator_apply, Set.mem_setOf_eq]
          simp only [e]
          exact crs_setLI_ind hT (hSp p) _


theorem crs_near_pt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {R1 R2 : Ω → ℝ} {C h s : ℝ}
    (hP : ∀ a b : ℝ, 0 < a → 0 < b → P {ω | R1 ω ≤ a ∧ R2 ω ≤ b} ≤
      ENNReal.ofReal (C * min (min (a ^ 3) (b ^ 3)) (a ^ 3 * b ^ 3 / h ^ 3)))
    (hC : 0 ≤ C) (hh : 0 < h) (hs : 0 < s) (a b : ℝ) :
    ENNReal.ofReal (2 * (a ^ 3)⁻¹) * ENNReal.ofReal (2 * (b ^ 3)⁻¹) *
        P ({ω | R1 ω ≤ s} ∩ {ω | R1 ω < a ∧ R2 ω < b}) ≤
      ENNReal.ofReal C * ((ENNReal.ofReal (2 * (a ^ 3)⁻¹) * ENNReal.ofReal (min (a ^ 3) (s ^ 3))) *
        (ENNReal.ofReal (2 * (b ^ 3)⁻¹) * ENNReal.ofReal (min 1 (b ^ 3 / h ^ 3)))) := by
  rcases le_or_gt a 0 with ha | ha
  · rw [crs_phi_nonpos ha]; simp
  rcases le_or_gt b 0 with hb | hb
  · rw [crs_phi_nonpos hb]; simp
  have hm : 0 < min a s := lt_min ha hs
  have hsub : ({ω | R1 ω ≤ s} ∩ {ω | R1 ω < a ∧ R2 ω < b}) ⊆ {ω | R1 ω ≤ min a s ∧ R2 ω ≤ b} := by
    rintro ω ⟨hR1s, hR1a, hR2b⟩
    exact ⟨le_min hR1a.le hR1s, hR2b.le⟩
  have hX : min (min ((min a s) ^ 3) (b ^ 3)) ((min a s) ^ 3 * b ^ 3 / h ^ 3) ≤
      (min a s) ^ 3 * min 1 (b ^ 3 / h ^ 3) := by
    have hX1 : min (min ((min a s) ^ 3) (b ^ 3)) ((min a s) ^ 3 * b ^ 3 / h ^ 3) ≤ (min a s) ^ 3 :=
      (min_le_left _ _).trans (min_le_left _ _)
    have hX2 : min (min ((min a s) ^ 3) (b ^ 3)) ((min a s) ^ 3 * b ^ 3 / h ^ 3) ≤
        (min a s) ^ 3 * (b ^ 3 / h ^ 3) :=
      (min_le_right _ _).trans (le_of_eq (by ring))
    rw [mul_min_of_nonneg _ _ (pow_nonneg hm.le 3), mul_one]
    exact le_min hX1 hX2
  have hbound : P ({ω | R1 ω ≤ s} ∩ {ω | R1 ω < a ∧ R2 ω < b}) ≤
      ENNReal.ofReal (C * ((min a s) ^ 3 * min 1 (b ^ 3 / h ^ 3))) :=
    (measure_mono hsub).trans ((hP (min a s) b hm hb).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hX hC)))
  rw [crs_min_cube ha.le hs.le] at hbound
  have hX0 : 0 ≤ min (a ^ 3) (s ^ 3) := le_min (by positivity) (by positivity)
  have hM0 : 0 ≤ min 1 (b ^ 3 / h ^ 3) := le_min zero_le_one (by positivity)
  calc ENNReal.ofReal (2 * (a ^ 3)⁻¹) * ENNReal.ofReal (2 * (b ^ 3)⁻¹) *
        P ({ω | R1 ω ≤ s} ∩ {ω | R1 ω < a ∧ R2 ω < b})
      ≤ ENNReal.ofReal (2 * (a ^ 3)⁻¹) * ENNReal.ofReal (2 * (b ^ 3)⁻¹) *
        ENNReal.ofReal (C * (min (a ^ 3) (s ^ 3) * min 1 (b ^ 3 / h ^ 3))) :=
          by gcongr
    _ = ENNReal.ofReal C * ((ENNReal.ofReal (2 * (a ^ 3)⁻¹) * ENNReal.ofReal (min (a ^ 3) (s ^ 3))) *
        (ENNReal.ofReal (2 * (b ^ 3)⁻¹) * ENNReal.ofReal (min 1 (b ^ 3 / h ^ 3)))) := by
          rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hX0]
          ring

theorem crs_far_pt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {R1 R2 : Ω → ℝ} {C h A : ℝ}
    (hP : ∀ a b : ℝ, 0 < a → 0 < b → P {ω | R1 ω ≤ a ∧ R2 ω ≤ b} ≤
      ENNReal.ofReal (C * min (min (a ^ 3) (b ^ 3)) (a ^ 3 * b ^ 3 / h ^ 3)))
    (hC : 0 ≤ C) (hA : 0 < A) (a b : ℝ) :
    ENNReal.ofReal (2 * (a ^ 3)⁻¹) * ENNReal.ofReal (2 * (b ^ 3)⁻¹) *
        P ({ω | A ≤ R1 ω} ∩ {ω | R1 ω < a ∧ R2 ω < b}) ≤
      ENNReal.ofReal C * ((Ioi A).indicator (fun x => ENNReal.ofReal (2 * (x ^ 3)⁻¹)) a *
        (ENNReal.ofReal (2 * (b ^ 3)⁻¹) * ENNReal.ofReal (min (a ^ 3) (b ^ 3)))) := by
  by_cases haA : A < a
  · have ha : 0 < a := lt_trans hA haA
    rw [Set.indicator_of_mem (show a ∈ Ioi A from haA)]
    rcases le_or_gt b 0 with hb | hb
    · rw [crs_phi_nonpos hb]; simp
    have hsub : ({ω | A ≤ R1 ω} ∩ {ω | R1 ω < a ∧ R2 ω < b}) ⊆ {ω | R1 ω ≤ a ∧ R2 ω ≤ b} := by
      rintro ω ⟨_, hR1a, hR2b⟩
      exact ⟨hR1a.le, hR2b.le⟩
    have hX : min (min (a ^ 3) (b ^ 3)) (a ^ 3 * b ^ 3 / h ^ 3) ≤ min (a ^ 3) (b ^ 3) :=
      min_le_left _ _
    have hbound : P ({ω | A ≤ R1 ω} ∩ {ω | R1 ω < a ∧ R2 ω < b}) ≤
        ENNReal.ofReal (C * min (a ^ 3) (b ^ 3)) :=
      (measure_mono hsub).trans ((hP a b ha hb).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hX hC)))
    have hX0 : 0 ≤ min (a ^ 3) (b ^ 3) := le_min (by positivity) (by positivity)
    calc ENNReal.ofReal (2 * (a ^ 3)⁻¹) * ENNReal.ofReal (2 * (b ^ 3)⁻¹) *
          P ({ω | A ≤ R1 ω} ∩ {ω | R1 ω < a ∧ R2 ω < b})
        ≤ ENNReal.ofReal (2 * (a ^ 3)⁻¹) * ENNReal.ofReal (2 * (b ^ 3)⁻¹) *
          ENNReal.ofReal (C * min (a ^ 3) (b ^ 3)) := by gcongr
      _ = ENNReal.ofReal C * (ENNReal.ofReal (2 * (a ^ 3)⁻¹) *
          (ENNReal.ofReal (2 * (b ^ 3)⁻¹) * ENNReal.ofReal (min (a ^ 3) (b ^ 3)))) := by
          rw [ENNReal.ofReal_mul hC]
          ring
  · have hE : ({ω | A ≤ R1 ω} ∩ {ω | R1 ω < a ∧ R2 ω < b}) = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1', h1'', -⟩
      have := not_lt.mp haA
      linarith
    rw [hE, measure_empty, mul_zero]
    exact zero_le

theorem crs_far_inner {A C : ℝ} (hA : 0 < A) (hC : 0 ≤ C) (a : ℝ) :
    ∫⁻ b, ENNReal.ofReal C * ((Ioi A).indicator (fun x => ENNReal.ofReal (2 * (x ^ 3)⁻¹)) a *
        (ENNReal.ofReal (2 * (b ^ 3)⁻¹) * ENNReal.ofReal (min (a ^ 3) (b ^ 3)))) ≤
      (Ioi A).indicator (fun a => ENNReal.ofReal (6 * C) * ENNReal.ofReal ((a ^ 2)⁻¹)) a := by
  by_cases ha : A < a
  · have ha0 : 0 < a := lt_trans hA ha
    have ha3 : 0 < a ^ 3 := pow_pos ha0 3
    have h2a : 0 ≤ 2 * (a ^ 3)⁻¹ := mul_nonneg zero_le_two (inv_nonneg.mpr ha3.le)
    have h6C : 0 ≤ 6 * C := by linarith
    have hB' : ∫⁻ b, ENNReal.ofReal (2 * (b ^ 3)⁻¹) * ENNReal.ofReal (min (a ^ 3) (b ^ 3)) ≤
        ENNReal.ofReal (3 * a) := by
      calc _ = ∫⁻ x, ENNReal.ofReal (2 * (x ^ 3)⁻¹) * ENNReal.ofReal (min (x ^ 3) (a ^ 3)) :=
            lintegral_congr fun x => by rw [min_comm]
        _ ≤ _ := crs_B1 ha0
    have e : ENNReal.ofReal C * (ENNReal.ofReal (2 * (a ^ 3)⁻¹) * ENNReal.ofReal (3 * a)) =
        ENNReal.ofReal (6 * C) * ENNReal.ofReal ((a ^ 2)⁻¹) := by
      rw [← ENNReal.ofReal_mul h2a, ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul h6C]
      congr 1
      have : a ≠ 0 := ha0.ne'
      field_simp
      ring
    simp only [Set.indicator_of_mem (show a ∈ Ioi A from ha)]
    rw [lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
    have hmul : ENNReal.ofReal C * (ENNReal.ofReal (2 * (a ^ 3)⁻¹) *
        ∫⁻ b, ENNReal.ofReal (2 * (b ^ 3)⁻¹) * ENNReal.ofReal (min (a ^ 3) (b ^ 3))) ≤
        ENNReal.ofReal C * (ENNReal.ofReal (2 * (a ^ 3)⁻¹) * ENNReal.ofReal (3 * a)) := by
      gcongr
    exact hmul.trans e.le
  · simp [Set.indicator_apply, ha]

theorem crs_layer_near {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {R1 R2 : Ω → ℝ}
    (h1 : Measurable R1) (h2 : Measurable R2)
    (h10 : ∀ ω, 0 ≤ R1 ω) (h20 : ∀ ω, 0 ≤ R2 ω) {h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    (hP : ∀ a b : ℝ, 0 < a → 0 < b → P {ω | R1 ω ≤ a ∧ R2 ω ≤ b} ≤
      ENNReal.ofReal (C * min (min (a ^ 3) (b ^ 3)) (a ^ 3 * b ^ 3 / h ^ 3)))
    {s : ℝ} (hs : 0 < s) :
    ∫⁻ ω in {ω | R1 ω ≤ s}, ENNReal.ofReal ((R1 ω ^ 2)⁻¹ * (R2 ω ^ 2)⁻¹) ∂P ≤
      ENNReal.ofReal (9 * C * s / h ^ 2) := by
  have hh0 : h ≠ 0 := hh.ne'
  have hT : MeasurableSet {ω | R1 ω ≤ s} := measurableSet_le h1 measurable_const
  have hF : Measurable (fun a : ℝ => ENNReal.ofReal (2 * (a ^ 3)⁻¹) * ENNReal.ofReal (min (a ^ 3) (s ^ 3))) := by
    fun_prop
  have hG : Measurable (fun b : ℝ => ENNReal.ofReal (2 * (b ^ 3)⁻¹) * ENNReal.ofReal (min 1 (b ^ 3 / h ^ 3))) := by
    fun_prop
  have hprod : Measurable (fun p : ℝ × ℝ =>
      (ENNReal.ofReal (2 * (p.1 ^ 3)⁻¹) * ENNReal.ofReal (min (p.1 ^ 3) (s ^ 3))) *
        (ENNReal.ofReal (2 * (p.2 ^ 3)⁻¹) * ENNReal.ofReal (min 1 (p.2 ^ 3 / h ^ 3)))) := by
    fun_prop
  calc ∫⁻ ω in {ω | R1 ω ≤ s}, ENNReal.ofReal ((R1 ω ^ 2)⁻¹ * (R2 ω ^ 2)⁻¹) ∂P
      ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (2 * (p.1 ^ 3)⁻¹) * ENNReal.ofReal (2 * (p.2 ^ 3)⁻¹) *
        P ({ω | R1 ω ≤ s} ∩ {ω | R1 ω < p.1 ∧ R2 ω < p.2}) :=
          crs_core h1 h2 h10 h20 hT
    _ ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal C * ((ENNReal.ofReal (2 * (p.1 ^ 3)⁻¹) *
          ENNReal.ofReal (min (p.1 ^ 3) (s ^ 3))) *
          (ENNReal.ofReal (2 * (p.2 ^ 3)⁻¹) * ENNReal.ofReal (min 1 (p.2 ^ 3 / h ^ 3)))) :=
          lintegral_mono fun p => crs_near_pt hP hC hh hs p.1 p.2
    _ = ENNReal.ofReal C * ((∫⁻ a, ENNReal.ofReal (2 * (a ^ 3)⁻¹) * ENNReal.ofReal (min (a ^ 3) (s ^ 3))) *
          ∫⁻ b, ENNReal.ofReal (2 * (b ^ 3)⁻¹) * ENNReal.ofReal (min 1 (b ^ 3 / h ^ 3))) := by
          rw [lintegral_const_mul _ hprod, Measure.volume_eq_prod,
            lintegral_prod_mul hF.aemeasurable hG.aemeasurable]
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (3 * s) * ENNReal.ofReal (3 / h ^ 2)) :=
          by
            have hB1 := crs_B1 hs
            have hB2 := crs_B2 hh
            gcongr
    _ = ENNReal.ofReal (9 * C * s / h ^ 2) := by
          rw [← ENNReal.ofReal_mul (by linarith : (0:ℝ) ≤ 3 * s), ← ENNReal.ofReal_mul hC]
          congr 1
          field_simp
          try ring

theorem crs_layer_near' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {R1 R2 : Ω → ℝ}
    (h1 : Measurable R1) (h2 : Measurable R2)
    (h10 : ∀ ω, 0 ≤ R1 ω) (h20 : ∀ ω, 0 ≤ R2 ω) {h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    (hP : ∀ a b : ℝ, 0 < a → 0 < b → P {ω | R1 ω ≤ a ∧ R2 ω ≤ b} ≤
      ENNReal.ofReal (C * min (min (a ^ 3) (b ^ 3)) (a ^ 3 * b ^ 3 / h ^ 3)))
    {s : ℝ} (hs : 0 < s) :
    ∫⁻ ω in {ω | R2 ω ≤ s}, ENNReal.ofReal ((R1 ω ^ 2)⁻¹ * (R2 ω ^ 2)⁻¹) ∂P ≤
      ENNReal.ofReal (9 * C * s / h ^ 2) := by
  have hP' : ∀ a b : ℝ, 0 < a → 0 < b → P {ω | R2 ω ≤ a ∧ R1 ω ≤ b} ≤
      ENNReal.ofReal (C * min (min (a ^ 3) (b ^ 3)) (a ^ 3 * b ^ 3 / h ^ 3)) := by
    intro a b ha hb
    have e : {ω | R2 ω ≤ a ∧ R1 ω ≤ b} = {ω | R1 ω ≤ b ∧ R2 ω ≤ a} := by
      ext ω
      exact and_comm
    have e2 : min (min (a ^ 3) (b ^ 3)) (a ^ 3 * b ^ 3 / h ^ 3) =
        min (min (b ^ 3) (a ^ 3)) (b ^ 3 * a ^ 3 / h ^ 3) := by
      rw [min_comm (a ^ 3) (b ^ 3), mul_comm (a ^ 3) (b ^ 3)]
    rw [e, e2]
    exact hP b a hb ha
  have key := crs_layer_near h2 h1 h20 h10 hh hC hP' hs
  have e : (fun ω => ENNReal.ofReal ((R2 ω ^ 2)⁻¹ * (R1 ω ^ 2)⁻¹)) =
      (fun ω => ENNReal.ofReal ((R1 ω ^ 2)⁻¹ * (R2 ω ^ 2)⁻¹)) := by
    funext ω
    rw [mul_comm]
  simp only [e] at key
  exact key

theorem crs_layer_far {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {R1 R2 : Ω → ℝ}
    (h1 : Measurable R1) (h2 : Measurable R2)
    (h10 : ∀ ω, 0 ≤ R1 ω) (h20 : ∀ ω, 0 ≤ R2 ω) {h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    (hP : ∀ a b : ℝ, 0 < a → 0 < b → P {ω | R1 ω ≤ a ∧ R2 ω ≤ b} ≤
      ENNReal.ofReal (C * min (min (a ^ 3) (b ^ 3)) (a ^ 3 * b ^ 3 / h ^ 3)))
    {A : ℝ} (hA : 0 < A) :
    ∫⁻ ω in {ω | A ≤ R1 ω}, ENNReal.ofReal ((R1 ω ^ 2)⁻¹ * (R2 ω ^ 2)⁻¹) ∂P ≤
      ENNReal.ofReal (6 * C / A) := by
  have hT : MeasurableSet {ω | A ≤ R1 ω} := measurableSet_le measurable_const h1
  have hφ : Measurable (fun x : ℝ => ENNReal.ofReal (2 * (x ^ 3)⁻¹)) := by fun_prop
  have hI : Measurable (fun x : ℝ => (Ioi A).indicator (fun x => ENNReal.ofReal (2 * (x ^ 3)⁻¹)) x) :=
    hφ.indicator measurableSet_Ioi
  have hH : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal C * ((Ioi A).indicator (fun x => ENNReal.ofReal (2 * (x ^ 3)⁻¹)) p.1 *
        (ENNReal.ofReal (2 * (p.2 ^ 3)⁻¹) * ENNReal.ofReal (min (p.1 ^ 3) (p.2 ^ 3))))) := by
    fun_prop
  calc ∫⁻ ω in {ω | A ≤ R1 ω}, ENNReal.ofReal ((R1 ω ^ 2)⁻¹ * (R2 ω ^ 2)⁻¹) ∂P
      ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (2 * (p.1 ^ 3)⁻¹) * ENNReal.ofReal (2 * (p.2 ^ 3)⁻¹) *
        P ({ω | A ≤ R1 ω} ∩ {ω | R1 ω < p.1 ∧ R2 ω < p.2}) :=
          crs_core h1 h2 h10 h20 hT
    _ ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal C * ((Ioi A).indicator (fun x => ENNReal.ofReal (2 * (x ^ 3)⁻¹)) p.1 *
        (ENNReal.ofReal (2 * (p.2 ^ 3)⁻¹) * ENNReal.ofReal (min (p.1 ^ 3) (p.2 ^ 3)))) :=
          lintegral_mono fun p => crs_far_pt hP hC hA p.1 p.2
    _ = ∫⁻ a, ∫⁻ b, ENNReal.ofReal C * ((Ioi A).indicator (fun x => ENNReal.ofReal (2 * (x ^ 3)⁻¹)) a *
        (ENNReal.ofReal (2 * (b ^ 3)⁻¹) * ENNReal.ofReal (min (a ^ 3) (b ^ 3)))) := by
          rw [Measure.volume_eq_prod, lintegral_prod _ hH.aemeasurable]
    _ ≤ ∫⁻ a, (Ioi A).indicator (fun a => ENNReal.ofReal (6 * C) * ENNReal.ofReal ((a ^ 2)⁻¹)) a :=
          lintegral_mono fun a => crs_far_inner hA hC a
    _ = ∫⁻ a in Ioi A, ENNReal.ofReal (6 * C) * ENNReal.ofReal ((a ^ 2)⁻¹) :=
          lintegral_indicator measurableSet_Ioi _
    _ = ENNReal.ofReal (6 * C) * ENNReal.ofReal (A⁻¹) := by
          rw [lintegral_const_mul _ (by fun_prop), crs_tail_sq hA]
    _ = ENNReal.ofReal (6 * C / A) := by
          rw [← ENNReal.ofReal_mul (by linarith : (0:ℝ) ≤ 6 * C), div_eq_mul_inv]

theorem crs_layer_all {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {R1 R2 : Ω → ℝ}
    (h1 : Measurable R1) (h2 : Measurable R2)
    (h10 : ∀ ω, 0 ≤ R1 ω) (h20 : ∀ ω, 0 ≤ R2 ω) {h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C)
    (hP : ∀ a b : ℝ, 0 < a → 0 < b → P {ω | R1 ω ≤ a ∧ R2 ω ≤ b} ≤
      ENNReal.ofReal (C * min (min (a ^ 3) (b ^ 3)) (a ^ 3 * b ^ 3 / h ^ 3))) :
    ∫⁻ ω, ENNReal.ofReal ((R1 ω ^ 2)⁻¹ * (R2 ω ^ 2)⁻¹) ∂P ≤ ENNReal.ofReal (15 * C / h) := by
  have hT : MeasurableSet {ω | R1 ω ≤ h} := measurableSet_le h1 measurable_const
  calc ∫⁻ ω, ENNReal.ofReal ((R1 ω ^ 2)⁻¹ * (R2 ω ^ 2)⁻¹) ∂P
      = ∫⁻ ω in {ω | R1 ω ≤ h}, ENNReal.ofReal ((R1 ω ^ 2)⁻¹ * (R2 ω ^ 2)⁻¹) ∂P +
        ∫⁻ ω in {ω | R1 ω ≤ h}ᶜ, ENNReal.ofReal ((R1 ω ^ 2)⁻¹ * (R2 ω ^ 2)⁻¹) ∂P :=
          (lintegral_add_compl _ hT).symm
    _ ≤ ∫⁻ ω in {ω | R1 ω ≤ h}, ENNReal.ofReal ((R1 ω ^ 2)⁻¹ * (R2 ω ^ 2)⁻¹) ∂P +
        ∫⁻ ω in {ω | h ≤ R1 ω}, ENNReal.ofReal ((R1 ω ^ 2)⁻¹ * (R2 ω ^ 2)⁻¹) ∂P := by
          refine add_le_add le_rfl ?_
          apply lintegral_mono_set
          intro ω hω
          simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hω
          exact le_of_lt hω
    _ ≤ ENNReal.ofReal (9 * C * h / h ^ 2) + ENNReal.ofReal (6 * C / h) :=
          add_le_add (crs_layer_near h1 h2 h10 h20 hh hC hP hh) (crs_layer_far h1 h2 h10 h20 hh hC hP hh)
    _ = ENNReal.ofReal (15 * C / h) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          field_simp
          try ring

end RieszChaos.ProofsB
