module

public import RepulsiveChaos.Long.Observations
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Green representation of a chord error (helper for G5a, `affine_green_error`)

For `u` with `u b = u d = 0` and continuous second derivative `w`,
`u t = -∫_b^d K(t,y) • w y` on `[b,d]`, where the kernel
`K(t,y) = (min t y - b)(d - max t y)/(d - b)` is nonnegative and `K ≤ min (y-b) (d-y)`.
The proof uses the integral Taylor formula at `b` (integration by parts). -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]

namespace RepulsiveChaos

open MeasureTheory Set

section Green

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Green kernel of the chord interpolation on `[b,d]`. -/
noncomputable def chordKernel (b d t y : ℝ) : ℝ :=
  (min t y - b) * (d - max t y) / (d - b)

/-- Integral Taylor formula at the left endpoint: `u t = u b + (t-b) v b + ∫_b^t (t-y) w y`. -/
theorem taylor_at_left (u v w : ℝ → E) (hu : ∀ s, HasDerivAt u (v s) s)
    (hv : ∀ s, HasDerivAt v (w s) s) (hw : Continuous w) (b t : ℝ) :
    u t = u b + (t - b) • v b + ∫ y in b..t, (t - y) • w y := by
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun s => (hv s).continuousAt
  have hF : ∀ y ∈ uIcc b t, HasDerivAt (fun y => (t - y) • v y)
      ((-1 : ℝ) • v y + (t - y) • w y) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => t - y) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub t
    have h2 := h1.smul (hv y)
    rw [show ((-1 : ℝ) • v y + (t - y) • w y) = ((t - y) • w y + (-1 : ℝ) • v y) from add_comm _ _]
    exact h2
  have hint1 : IntervalIntegrable (fun y => (-1 : ℝ) • v y + (t - y) • w y) volume b t := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint1
  have hvint : IntervalIntegrable v volume b t := hvc.intervalIntegrable b t
  have hU := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hu y) hvint
  have hf1 : IntervalIntegrable (fun y => (-1 : ℝ) • v y) volume b t := by
    apply Continuous.intervalIntegrable; fun_prop
  have hf2 : IntervalIntegrable (fun y => (t - y) • w y) volume b t := by
    apply Continuous.intervalIntegrable; fun_prop
  have hsplit := intervalIntegral.integral_add hf1 hf2
  rw [intervalIntegral.integral_smul, hU] at hsplit
  rw [hsplit] at hFTC
  linear_combination (norm := module) -hFTC

/-- Green representation of a function vanishing at both ends of `[b,d]`. -/
theorem green_rep (u v w : ℝ → E) (hu : ∀ s, HasDerivAt u (v s) s)
    (hv : ∀ s, HasDerivAt v (w s) s) (hw : Continuous w) (b d : ℝ) (hbd : b < d)
    (hub : u b = 0) (hud : u d = 0) (t : ℝ) (ht : t ∈ Icc b d) :
    u t = -∫ y in b..d, chordKernel b d t y • w y := by
  have hdb : d - b ≠ 0 := (sub_pos.2 hbd).ne'
  have hbt : b ≤ t := ht.1
  have htd : t ≤ d := ht.2
  set κ : ℝ := (t - b) / (d - b) with hκ
  have h1 := taylor_at_left u v w hu hv hw b t
  have h2 := taylor_at_left u v w hu hv hw b d
  rw [hub, zero_add] at h1
  rw [hud, hub, zero_add] at h2
  have hvb : (d - b) • v b = -∫ y in b..d, (d - y) • w y :=
    eq_neg_of_add_eq_zero_left h2.symm
  have hvb2 : (t - b) • v b = -(κ • ∫ y in b..d, (d - y) • w y) := by
    have h3 : (t - b) • v b = κ • ((d - b) • v b) := by
      rw [smul_smul, hκ, div_mul_cancel₀ _ hdb]
    rw [h3, hvb, smul_neg]
  have hut : u t = -(κ • ∫ y in b..d, (d - y) • w y) + ∫ y in b..t, (t - y) • w y := by
    rw [h1, hvb2]
  have hKc : Continuous (fun y => chordKernel b d t y • w y) := by
    unfold chordKernel
    fun_prop
  have hKi : ∀ a c : ℝ, IntervalIntegrable (fun y => chordKernel b d t y • w y) volume a c :=
    fun a c => hKc.intervalIntegrable a c
  have hdi : ∀ a c : ℝ, IntervalIntegrable (fun y => (d - y) • w y) volume a c := by
    intro a c
    exact (by fun_prop : Continuous fun y : ℝ => (d - y) • w y).intervalIntegrable a c
  have hti : ∀ a c : ℝ, IntervalIntegrable (fun y => (t - y) • w y) volume a c := by
    intro a c
    exact (by fun_prop : Continuous fun y : ℝ => (t - y) • w y).intervalIntegrable a c
  have hκi : ∀ a c : ℝ, IntervalIntegrable (fun y => κ • ((d - y) • w y)) volume a c := by
    intro a c
    exact (by fun_prop : Continuous fun y : ℝ => κ • ((d - y) • w y)).intervalIntegrable a c
  have hint_K : ∫ y in b..d, chordKernel b d t y • w y
      = (∫ y in b..t, chordKernel b d t y • w y) + ∫ y in t..d, chordKernel b d t y • w y := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hKi b t) (hKi t d)]
  have hKt : ∫ y in b..t, chordKernel b d t y • w y
      = κ • (∫ y in b..t, (d - y) • w y) - ∫ y in b..t, (t - y) • w y := by
    have hc : EqOn (fun y => chordKernel b d t y • w y)
        (fun y => κ • ((d - y) • w y) - (t - y) • w y) (uIcc b t) := by
      intro y hy
      rw [uIcc_of_le hbt] at hy
      have hyt : y ≤ t := hy.2
      have hk : chordKernel b d t y = κ * (d - y) - (t - y) := by
        unfold chordKernel
        rw [min_eq_right hyt, max_eq_left hyt, hκ]
        field_simp
        ring
      simp only
      rw [hk, sub_smul, mul_smul]
    rw [intervalIntegral.integral_congr hc,
      intervalIntegral.integral_sub (hκi b t) (hti b t),
      intervalIntegral.integral_smul]
  have hKd : ∫ y in t..d, chordKernel b d t y • w y
      = κ • ∫ y in t..d, (d - y) • w y := by
    have hc : EqOn (fun y => chordKernel b d t y • w y)
        (fun y => κ • ((d - y) • w y)) (uIcc t d) := by
      intro y hy
      rw [uIcc_of_le htd] at hy
      have hty : t ≤ y := hy.1
      have hk : chordKernel b d t y = κ * (d - y) := by
        unfold chordKernel
        rw [min_eq_left hty, max_eq_right hty, hκ]
        field_simp
      simp only
      rw [hk, mul_smul]
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_smul]
  have hId : ∫ y in b..d, (d - y) • w y
      = (∫ y in b..t, (d - y) • w y) + ∫ y in t..d, (d - y) • w y := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hdi b t) (hdi t d)]
  rw [hint_K, hKt, hKd, hut, hId]
  module


/-! ## Kernel bounds and the chord error -/

theorem chordKernel_bounds {b d t y : ℝ} (hbd : b < d) (ht : t ∈ Icc b d) (hy : y ∈ Icc b d) :
    0 ≤ chordKernel b d t y ∧ chordKernel b d t y ≤ y - b ∧ chordKernel b d t y ≤ d - y := by
  obtain ⟨hbt, htd⟩ := ht
  obtain ⟨hby, hyd⟩ := hy
  have hdb : 0 < d - b := sub_pos.2 hbd
  have hm1 : b ≤ min t y := le_min hbt hby
  have hm2 : min t y ≤ y := min_le_right _ _
  have hM1 : max t y ≤ d := max_le htd hyd
  have hM2 : y ≤ max t y := le_max_right _ _
  have hA : 0 ≤ min t y - b := by linarith
  have hB : 0 ≤ d - max t y := by linarith
  have hC1 : (d - max t y) / (d - b) ≤ 1 := (div_le_one hdb).2 (by linarith)
  have hC2 : (min t y - b) / (d - b) ≤ 1 := (div_le_one hdb).2 (by linarith)
  have hK0 : 0 ≤ chordKernel b d t y := by
    unfold chordKernel
    exact div_nonneg (mul_nonneg hA hB) hdb.le
  refine ⟨hK0, ?_, ?_⟩
  · unfold chordKernel
    rw [mul_div_assoc]
    have := mul_le_of_le_one_right hA hC1
    linarith
  · have hid : chordKernel b d t y = (d - max t y) * ((min t y - b) / (d - b)) := by
      unfold chordKernel; ring
    rw [hid]
    have := mul_le_of_le_one_right hB hC2
    linarith

theorem chordKernel_le_oneSub {b d t y : ℝ} (hb : -1 ≤ b) (hd : d ≤ 1) (hbd : b < d)
    (ht : t ∈ Icc b d) (hy : y ∈ Icc b d) :
    chordKernel b d t y ≤ 1 - |y| := by
  obtain ⟨_, h1, h2⟩ := chordKernel_bounds hbd ht hy
  obtain ⟨hby, hyd⟩ := hy
  have h3 : |y| ≤ 1 - chordKernel b d t y := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

/-- Pointwise chord-error bound: the error at `t` is at most the weighted integral
`∫_b^d (1-|y|) ‖X''(y)‖`. -/
theorem affine_green_bound (X : ℝ → Pos) (hX : ContDiff ℝ 2 X)
    (b d δ : ℝ) (hb : -1 ≤ b) (hbd : b < d) (hd : d ≤ 1)
    (hint : (∫ y in Icc b d, (1-|y|)*‖deriv (deriv X) y‖) ≤ δ) (t : ℝ) (ht : t ∈ Icc b d) :
    ‖X t - chord ((t-b)/(d-b)) (X d) (X b)‖ ≤ δ := by
  have hdb : d - b ≠ 0 := (sub_pos.2 hbd).ne'
  have hX0 : Differentiable ℝ X := hX.differentiable (by norm_num)
  have hX1 : ContDiff ℝ 1 (deriv X) := (contDiff_succ_iff_deriv.mp hX).2.2
  have hX1d : Differentiable ℝ (deriv X) := hX1.differentiable (by norm_num)
  have hw : Continuous (deriv (deriv X)) := hX1.continuous_deriv le_rfl
  have ha : ∀ s : ℝ, HasDerivAt (fun s => (s - b) / (d - b)) (1 / (d - b)) s := fun s => by
    have := ((hasDerivAt_id s).sub_const b).div_const (d - b)
    simpa using this
  set u : ℝ → Pos := fun s => X s - (X b + ((s - b) / (d - b)) • (X d - X b)) with hu_def
  set v : ℝ → Pos := fun s => deriv X s - (1 / (d - b)) • (X d - X b) with hv_def
  have hu : ∀ s, HasDerivAt u (v s) s := by
    intro s
    have h1 : HasDerivAt X (deriv X s) s := (hX0 s).hasDerivAt
    have h2 := ((ha s).smul_const (X d - X b)).const_add (X b)
    exact h1.sub h2
  have hv : ∀ s, HasDerivAt v (deriv (deriv X) s) s := fun s =>
    ((hX1d s).hasDerivAt).sub_const _
  have hub : u b = 0 := by
    simp [u]
  have hud : u d = 0 := by
    simp only [u, div_self hdb, one_smul]
    abel
  have hrep := green_rep u v (deriv (deriv X)) hu hv hw b d hbd hub hud t ht
  have hgoal : X t - chord ((t - b) / (d - b)) (X d) (X b) = u t := by
    simp only [u, chord, smul_sub, sub_smul, one_smul]
    abel
  rw [hgoal, hrep, norm_neg]
  have hpt : ∀ y ∈ Ioc b d,
      ‖chordKernel b d t y • deriv (deriv X) y‖ ≤ (1 - |y|) * ‖deriv (deriv X) y‖ := by
    intro y hy
    have hyI : y ∈ Icc b d := Ioc_subset_Icc_self hy
    obtain ⟨hK0, -, -⟩ := chordKernel_bounds hbd ht hyI
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hK0]
    exact mul_le_mul_of_nonneg_right (chordKernel_le_oneSub hb hd hbd ht hyI) (norm_nonneg _)
  have hgi : IntervalIntegrable (fun y => (1 - |y|) * ‖deriv (deriv X) y‖) volume b d := by
    apply Continuous.intervalIntegrable
    exact (continuous_const.sub continuous_abs).mul hw.norm
  have hbound := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hbd.le
    (Filter.Eventually.of_forall fun y hy => hpt y hy) hgi
  refine le_trans hbound ?_
  have hconv : ∫ y in b..d, (1 - |y|) * ‖deriv (deriv X) y‖
      = ∫ y in Icc b d, (1 - |y|) * ‖deriv (deriv X) y‖ := by
    rw [intervalIntegral.integral_of_le hbd.le, integral_Icc_eq_integral_Ioc]
  rw [hconv]
  exact hint

end Green

end RepulsiveChaos
