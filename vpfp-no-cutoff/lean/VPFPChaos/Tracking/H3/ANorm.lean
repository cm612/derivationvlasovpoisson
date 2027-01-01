module

public import VPFPChaos.Tracking.Interface.H3
public import VPFPChaos.Tracking.A1.All
public import VPFPChaos.Tracking.A1.RadialTools
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Partial results for block H3: the one-variable norm of `A`

This module collects two self-contained parts of the H3 interface (`Interface/H3.lean`):
the elementary comparison `a ^ (1 - 3/q) ≤ exp 1 * a` for `q = ⌈log(e+N)⌉`, and the
weighted `L^{q'}` estimate for `A = K - K_a` when `q ≥ 4`.  The case `q = 3` is
critical for the pointwise bound `|A(x)| ≤ |x|⁻² 1_{|x| ≤ a}` and is treated separately.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- `L = log(e+N)` is positive. -/
lemma trkH3_L_pos (N : ℕ) : 0 < Interface.trkH3_L N := by
  unfold Interface.trkH3_L
  apply Real.log_pos
  have he : (1 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith

/-- `a = (L²/N)^{1/3}` is positive for `N ≥ 2`. -/
lemma trkH3_a_pos {N : ℕ} (hN : 2 ≤ N) : 0 < Interface.trkH3_a N := by
  unfold Interface.trkH3_a
  apply Real.rpow_pos_of_pos
  apply div_pos (sq_pos_of_pos (trkH3_L_pos N))
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  exact hNpos

/-- `a ^ (1 - 3/q) ≤ exp 1 * a` when `q = ⌈L⌉` and `N ≥ 2`. -/
lemma trkH3_a_rpow_le_exp_mul {N q : ℕ} (hN : 2 ≤ N)
    (hq : q = Interface.trkH3_q N) :
    (Interface.trkH3_a N) ^ (1 - 3 / (q : ℝ)) ≤
      Real.exp 1 * Interface.trkH3_a N := by
  set L : ℝ := Interface.trkH3_L N with hLdef
  set a : ℝ := Interface.trkH3_a N with hadef
  have hLpos : 0 < L := trkH3_L_pos N
  have hapos : 0 < a := trkH3_a_pos hN
  have hLge1 : 1 ≤ L := by
    rw [hLdef, Interface.trkH3_L]
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.zero_le N
    have h := Real.log_le_log (Real.exp_pos 1)
      (show Real.exp 1 ≤ Real.exp 1 + (N : ℝ) by linarith)
    simpa [Real.log_exp] using h
  have hlogL_nonneg : 0 ≤ Real.log L := Real.log_nonneg hLge1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hqpos_nat : 0 < q := by
    rw [hq]
    unfold Interface.trkH3_q
    change 0 < Nat.ceil L
    have hceil : L ≤ (Nat.ceil L : ℝ) := Nat.le_ceil L
    have h1 : (1 : ℝ) ≤ (Nat.ceil L : ℝ) := le_trans hLge1 hceil
    have h2 : 1 ≤ Nat.ceil L := by exact_mod_cast h1
    omega
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hqpos_nat
  have hLq : L ≤ (q : ℝ) := by
    rw [hq]
    unfold Interface.trkH3_q
    change L ≤ (Nat.ceil L : ℝ)
    exact Nat.le_ceil L
  have hlogN_le_L : Real.log (N : ℝ) ≤ L := by
    rw [hLdef, Interface.trkH3_L]
    apply Real.log_le_log (by exact_mod_cast (by omega : 0 < N))
    linarith [Real.exp_pos 1]
  have hloga : Real.log a = (1 / 3 : ℝ) * (2 * Real.log L - Real.log (N : ℝ)) := by
    rw [hadef, Interface.trkH3_a]
    have hbase : 0 < L ^ 2 / (N : ℝ) := by positivity
    rw [Real.log_rpow hbase]
    congr 1
    rw [Real.log_div (by positivity) hNpos.ne']
    rw [Real.log_pow]
    ring
  have hsmall : a ^ (-(3 / (q : ℝ))) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hapos]
    apply Real.exp_le_exp.mpr
    have hmul : Real.log a * -(3 / (q : ℝ)) =
        (Real.log (N : ℝ) - 2 * Real.log L) / (q : ℝ) := by
      rw [hloga]
      field_simp [hqpos.ne']
      ring
    rw [hmul]
    rw [div_le_one hqpos]
    have hle : Real.log (N : ℝ) - 2 * Real.log L ≤ L := by
      linarith
    exact hle.trans hLq
  have hsplit : (1 : ℝ) - 3 / (q : ℝ) = 1 + (-(3 / (q : ℝ))) := by ring
  rw [hsplit, Real.rpow_add hapos, Real.rpow_one]
  calc a * a ^ (-(3 / (q : ℝ))) ≤ a * Real.exp 1 :=
        mul_le_mul_of_nonneg_left hsmall hapos.le
    _ = Real.exp 1 * a := by ring

/-- Radial integral of `|x|^{-2p}` over the ball of radius `a` in `ℝ³`, for `1 < p < 3/2`. -/
lemma trkH3_lintegral_rpow_ball_le {p a : ℝ} (hp1 : 1 < p) (hp2 : p < 3 / 2) (ha : 0 < a) :
    (∫⁻ y : Pos, ENNReal.ofReal (if ‖y‖ ≤ a then ‖y‖ ^ (-(2 * p)) else 0)) ≤
      ENNReal.ofReal (4 * Real.pi * a ^ (3 - 2 * p) / (3 - 2 * p)) := by
  let f : ℝ → ℝ := fun s => if s ∈ Ioc (0 : ℝ) a then s ^ (-(2 * p)) else 0
  have hf_nonneg : ∀ s : ℝ, 0 ≤ f s := by
    intro s
    unfold f
    split_ifs
    · exact Real.rpow_nonneg (by linarith [show (0:ℝ) < s from ‹s ∈ Ioc (0:ℝ) a›.1]) _
    · exact le_rfl
  have hfl : ∀ y : Pos, (if ‖y‖ ≤ a then ‖y‖ ^ (-(2 * p)) else 0) = f ‖y‖ := by
    intro y
    unfold f
    by_cases hy : y = 0
    · subst hy
      have h0 : ‖(0 : Pos)‖ = 0 := norm_zero
      rw [h0]
      rw [if_pos ha.le]
      rw [if_neg (by simp : ¬ (0 : ℝ) ∈ Ioc (0 : ℝ) a)]
      exact Real.zero_rpow (by linarith [hp1] : -(2 * p) ≠ 0)
    · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hmem : ‖y‖ ∈ Ioc (0 : ℝ) a ↔ ‖y‖ ≤ a := by
        constructor
        · intro h; exact h.2
        · intro h; exact ⟨hpos, h⟩
      by_cases hle : ‖y‖ ≤ a
      · have hmem' : ‖y‖ ∈ Ioc (0 : ℝ) a := hmem.mpr hle
        rw [if_pos hle, if_pos hmem']
      · have hmem' : ‖y‖ ∉ Ioc (0 : ℝ) a := fun h => hle (hmem.mp h)
        rw [if_neg hle, if_neg hmem']
  have hp_lt : p < 3 / 2 := hp2
  have h3_2p_pos : 0 < 3 - 2 * p := by linarith
  have h2_2p_gt : (-1 : ℝ) < 2 - 2 * p := by linarith
  -- integrability of the radial profile on `Pos`
  have hIoc_int : IntegrableOn (fun y : ℝ => y ^ (2 - 2 * p)) (Ioc (0 : ℝ) a) volume := by
    have hint : IntervalIntegrable (fun y : ℝ => y ^ (2 - 2 * p)) volume 0 a :=
      intervalIntegral.intervalIntegrable_rpow' h2_2p_gt
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp hint
  have hg_int : IntegrableOn ((Ioc (0 : ℝ) a).indicator (fun y : ℝ => y ^ (2 - 2 * p)))
      (Ioi (0 : ℝ)) volume := by
    rw [integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet]
    have hinter : Ioc (0 : ℝ) a ∩ Ioi (0 : ℝ) = Ioc (0 : ℝ) a := by
      ext y; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
      constructor
      · rintro ⟨h, _⟩; exact h
      · intro h; exact ⟨h, h.1⟩
    rw [hinter]
    exact hIoc_int
  have hrad_int : Integrable (fun x : Pos => f ‖x‖) volume := by
    rw [integrable_fun_norm_addHaar (volume : Measure Pos)]
    have hfin : Module.finrank ℝ Pos = 3 := by simp
    rw [hfin]
    refine hg_int.congr_fun ?_ measurableSet_Ioi
    intro y hy
    have hypos : 0 < y := hy
    by_cases hle : y ≤ a
    · have hmem : y ∈ Ioc (0 : ℝ) a := ⟨hypos, hle⟩
      rw [indicator_of_mem hmem]
      dsimp only [f]
      rw [if_pos hmem]
      rw [smul_eq_mul]
      rw [show (3 : ℕ) - 1 = 2 by norm_num]
      rw [← Real.rpow_natCast y 2, ← Real.rpow_add hypos]
      congr 1
    · have hmem : y ∉ Ioc (0 : ℝ) a := fun h => hle h.2
      rw [indicator_of_notMem hmem]
      dsimp only [f]
      rw [if_neg hmem]
      simp
  -- evaluate the Bochner integral
  have h_integral_eq : ∫ x : Pos, f ‖x‖ ∂volume =
      4 * Real.pi * a ^ (3 - 2 * p) / (3 - 2 * p) := by
    rw [integral_fun_norm_addHaar (volume : Measure Pos) f]
    have hfin : Module.finrank ℝ Pos = 3 := by simp
    rw [hfin]
    have hvol : (volume : Measure Pos).real (Metric.ball (0 : Pos) 1) = 4 * Real.pi / 3 :=
      VPFPChaos.Tracking.A1.trkA1_RadialDensity.trkA1_volume_real_ball_one
    rw [hvol]
    -- swap real `smul` scalar multiplications and evaluate the 1-D integral
    have hinner : (∫ y : ℝ in Ioi (0 : ℝ), y ^ (3 - 1) • f y) =
        ∫ y : ℝ in Ioc (0 : ℝ) a, y ^ (2 - 2 * p) := by
      have hcongr : ∀ y ∈ Ioi (0 : ℝ), y ^ (3 - 1) • f y =
          (Ioc (0 : ℝ) a).indicator (fun y : ℝ => y ^ (2 - 2 * p)) y := by
        intro y hy
        have hypos : 0 < y := hy
        unfold f
        by_cases hmem : y ∈ Ioc (0 : ℝ) a
        · rw [if_pos hmem, indicator_of_mem hmem]
          rw [smul_eq_mul]
          rw [show (3 : ℕ) - 1 = 2 by norm_num]
          rw [← Real.rpow_natCast y 2, ← Real.rpow_add hypos]
          congr 1
        · rw [if_neg hmem, indicator_of_notMem hmem]
          simp
      calc (∫ y : ℝ in Ioi (0 : ℝ), y ^ (3 - 1) • f y)
          = ∫ y : ℝ in Ioi (0 : ℝ),
              (Ioc (0 : ℝ) a).indicator (fun y : ℝ => y ^ (2 - 2 * p)) y :=
            setIntegral_congr_fun measurableSet_Ioi hcongr
        _ = ∫ y : ℝ in Ioi (0 : ℝ) ∩ Ioc (0 : ℝ) a, y ^ (2 - 2 * p) := by
            rw [setIntegral_indicator measurableSet_Ioc]
        _ = ∫ y : ℝ in Ioc (0 : ℝ) a, y ^ (2 - 2 * p) := by
            rw [show Ioi (0 : ℝ) ∩ Ioc (0 : ℝ) a = Ioc (0 : ℝ) a from
              inter_eq_right.mpr (fun y hy => hy.1)]
    rw [hinner, ← intervalIntegral.integral_of_le ha.le]
    rw [integral_rpow (Or.inl h2_2p_gt)]
    have hzero : (0 : ℝ) ^ (2 - 2 * p + 1) = 0 := by
      apply Real.zero_rpow
      linarith
    rw [hzero, sub_zero]
    have hexp : 2 - 2 * p + 1 = 3 - 2 * p := by ring
    rw [hexp]
    -- simplify the scalar coefficients
    rw [show (3 : ℕ) • ((4 * Real.pi / 3 : ℝ) • (a ^ (3 - 2 * p) / (3 - 2 * p))) =
        (3 : ℝ) * ((4 * Real.pi / 3 : ℝ) * (a ^ (3 - 2 * p) / (3 - 2 * p))) by
      simp [nsmul_eq_mul, smul_eq_mul]]
    field_simp [h3_2p_pos.ne']
  -- convert the lintegral to the integral
  have hlin_eq : (∫⁻ x : Pos, ENNReal.ofReal (f ‖x‖)) =
      ENNReal.ofReal (4 * Real.pi * a ^ (3 - 2 * p) / (3 - 2 * p)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hrad_int
      (Filter.Eventually.of_forall fun x => hf_nonneg ‖x‖)]
    rw [h_integral_eq]
  refine le_of_eq ?_
  calc (∫⁻ y : Pos, ENNReal.ofReal (if ‖y‖ ≤ a then ‖y‖ ^ (-(2 * p)) else 0))
      = ∫⁻ y : Pos, ENNReal.ofReal (f ‖y‖) := by
        refine lintegral_congr fun y => ?_
        rw [hfl y]
    _ = ENNReal.ofReal (4 * Real.pi * a ^ (3 - 2 * p) / (3 - 2 * p)) := hlin_eq

/-- Pointwise majorant for `‖trkH3_A φ a x‖ ^ p` by the radial profile `‖x‖^{-2p}`. -/
lemma trkH3_A_rpow_le_majorant (φ : Pos → ℝ) (hφ : Interface.trkH3_Mollifier φ)
    {N : ℕ} (hN : 2 ≤ N) {p : ℝ} (hp : 0 < p) (x : Pos) :
    ENNReal.ofReal (‖Interface.trkH3_A φ (Interface.trkH3_a N) x‖ ^ p) ≤
      ENNReal.ofReal (if ‖x‖ ≤ Interface.trkH3_a N then
        ‖x‖ ^ (-(2 * p)) else 0) := by
  set a : ℝ := Interface.trkH3_a N with hadef
  have hapos : 0 < a := trkH3_a_pos hN
  have hφA1 : Interface.trkA1_Mollifier φ :=
    ⟨hφ.contDiff, hφ.nonneg, hφ.radial, hφ.support, hφ.integral⟩
  have hbound : ‖Interface.trkH3_A φ a x‖ ≤
      if ‖x‖ ≤ a then (‖x‖ ^ 2)⁻¹ else 0 := by
    have hAeq : Interface.trkH3_A φ a x = Interface.trkA1_A φ a x := rfl
    rw [hAeq]
    exact VPFPChaos.Tracking.A1.trkA1_A_norm_bound hφA1 hapos x
  apply ENNReal.ofReal_le_ofReal
  by_cases hle : ‖x‖ ≤ a
  · rw [if_pos hle]
    have hle' : ‖Interface.trkH3_A φ a x‖ ≤ (‖x‖ ^ 2)⁻¹ := by
      simpa [if_pos hle] using hbound
    calc ‖Interface.trkH3_A φ a x‖ ^ p ≤ ((‖x‖ ^ 2)⁻¹) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) hle' hp.le
      _ = ‖x‖ ^ (-(2 * p)) := by
        by_cases hx0 : ‖x‖ = 0
        · rw [hx0]
          simp [Real.zero_rpow (by linarith : -(2 * p) ≠ 0),
            Real.zero_rpow (by linarith : p ≠ 0)]
        · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
          rw [Real.inv_rpow (sq_nonneg ‖x‖), ← Real.rpow_neg (sq_nonneg ‖x‖) p]
          rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hxpos.le]
          congr 1
          ring
  · rw [if_neg hle]
    have hzero : ‖Interface.trkH3_A φ a x‖ = 0 := by
      have hle' : ‖Interface.trkH3_A φ a x‖ ≤ 0 := by
        simpa [if_neg hle] using hbound
      exact le_antisymm hle' (norm_nonneg _)
    rw [hzero]
    simp [Real.zero_rpow (ne_of_gt hp)]

/-- **H3, one-variable norm of `A` for `q ≥ 4`.**  Under the frozen H3 mollifier
hypotheses, the `L^{q'}` norm of `A = K - K_a` is at most
`12 π a^{1 - 3/q}`.  The case `q = 3` is excluded: at `q = 3` the pointwise bound
`|A(x)| ≤ |x|⁻²` makes the `L^{3/2}` norm diverge logarithmically at the origin. -/
theorem trkH3_A_norm_le {φ : Pos → ℝ} (hφ : Interface.trkH3_Mollifier φ)
    {N q : ℕ} (hN : 2 ≤ N) (hq : 4 ≤ q) :
    Interface.trkH3_A_norm φ N q ≤
      ENNReal.ofReal (12 * Real.pi *
        (Interface.trkH3_a N) ^ (1 - 3 / (q : ℝ))) := by
  set a : ℝ := Interface.trkH3_a N with hadef
  set p : ℝ := (q : ℝ) / ((q : ℝ) - 1) with hpdef
  have hapos : 0 < a := trkH3_a_pos hN
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq4 : (4 : ℝ) ≤ q := by exact_mod_cast hq
  have hpden : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hp1 : 1 < p := by
    rw [hpdef]
    rw [one_lt_div hpden]
    linarith
  have hp2 : p < 3 / 2 := by
    rw [hpdef]
    rw [div_lt_iff₀ hpden]
    linarith
  have hp_pos : 0 < p := by linarith
  have hp_le : p ≤ 4 / 3 := by
    rw [hpdef]
    rw [div_le_iff₀ hpden]
    linarith
  have hinvpos : 0 < 1 / p := one_div_pos.mpr hp_pos
  have hden_ge : (1 / 3 : ℝ) ≤ 3 - 2 * p := by linarith
  have h3_2p_pos : 0 < 3 - 2 * p := by linarith
  -- first pass to the radial majorant
  have hmono : (∫⁻ y : Pos,
        ENNReal.ofReal (‖Interface.trkH3_A φ a y‖ ^ p)) ≤
      ∫⁻ y : Pos, ENNReal.ofReal (if ‖y‖ ≤ a then ‖y‖ ^ (-(2 * p)) else 0) := by
    refine lintegral_mono fun y => ?_
    exact trkH3_A_rpow_le_majorant φ hφ hN hp_pos y
  have hstep1 : (∫⁻ y : Pos,
        ENNReal.ofReal (‖Interface.trkH3_A φ a y‖ ^ p)) ^ (1 / p) ≤
      (∫⁻ y : Pos, ENNReal.ofReal (if ‖y‖ ≤ a then ‖y‖ ^ (-(2 * p)) else 0)) ^
        (1 / p) :=
    ENNReal.rpow_le_rpow hmono hinvpos.le
  -- bound for the radial majorant
  have hrad := trkH3_lintegral_rpow_ball_le (p := p) (a := a) hp1 hp2 hapos
  have hstep2 : (∫⁻ y : Pos,
        ENNReal.ofReal (if ‖y‖ ≤ a then ‖y‖ ^ (-(2 * p)) else 0)) ^ (1 / p) ≤
      ENNReal.ofReal ((4 * Real.pi * a ^ (3 - 2 * p) / (3 - 2 * p)) ^ (1 / p)) := by
    have hpow := ENNReal.rpow_le_rpow hrad hinvpos.le
    have hnonneg : 0 ≤ 4 * Real.pi * a ^ (3 - 2 * p) / (3 - 2 * p) := by positivity
    have hof : (ENNReal.ofReal (4 * Real.pi * a ^ (3 - 2 * p) / (3 - 2 * p))) ^ (1 / p) =
        ENNReal.ofReal ((4 * Real.pi * a ^ (3 - 2 * p) / (3 - 2 * p)) ^ (1 / p)) :=
      ENNReal.ofReal_rpow_of_nonneg hnonneg hinvpos.le
    exact hpow.trans (le_of_eq hof)
  -- real-variable comparison of the constants
  have hconst : (4 * Real.pi * a ^ (3 - 2 * p) / (3 - 2 * p)) ^ (1 / p) ≤
      12 * Real.pi * a ^ (1 - 3 / (q : ℝ)) := by
    have hA_nonneg : 0 ≤ a ^ (3 - 2 * p) := Real.rpow_nonneg hapos.le _
    have hfac_nonneg : 0 ≤ 4 * Real.pi / (3 - 2 * p) := by positivity
    have hrewrite : 4 * Real.pi * a ^ (3 - 2 * p) / (3 - 2 * p) =
        (4 * Real.pi / (3 - 2 * p)) * a ^ (3 - 2 * p) := by ring
    rw [hrewrite, Real.mul_rpow hfac_nonneg hA_nonneg]
    have hexp : (a ^ (3 - 2 * p)) ^ (1 / p) = a ^ (1 - 3 / (q : ℝ)) := by
      rw [← Real.rpow_mul hapos.le]
      congr 1
      rw [hpdef]
      field_simp [hqpos.ne']
      ring
    rw [hexp]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hapos.le _)
    -- bound the constant factor
    have hratio_le : 4 * Real.pi / (3 - 2 * p) ≤ 12 * Real.pi := by
      rw [div_le_iff₀ h3_2p_pos]
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith
    have hbase_one : (1 : ℝ) ≤ 12 * Real.pi := by
      have hpi : 3 < Real.pi := Real.pi_gt_three
      linarith
    have hbase_nonneg : 0 ≤ 4 * Real.pi / (3 - 2 * p) := hfac_nonneg
    have hpow1 : (4 * Real.pi / (3 - 2 * p)) ^ (1 / p) ≤
        (12 * Real.pi) ^ (1 / p) :=
      Real.rpow_le_rpow hbase_nonneg hratio_le hinvpos.le
    have hinv_le_one : 1 / p ≤ 1 := by
      rw [div_le_one hp_pos]
      linarith
    have hpow2 : (12 * Real.pi) ^ (1 / p) ≤ (12 * Real.pi) ^ (1 : ℝ) := by
      have hbase_gt : 1 < 12 * Real.pi := by
        have hpi : 3 < Real.pi := Real.pi_gt_three
        linarith
      exact (Real.rpow_le_rpow_left_iff hbase_gt).mpr hinv_le_one
    simpa using hpow1.trans hpow2
  have hstep3 : ENNReal.ofReal ((4 * Real.pi * a ^ (3 - 2 * p) / (3 - 2 * p)) ^ (1 / p)) ≤
      ENNReal.ofReal (12 * Real.pi * a ^ (1 - 3 / (q : ℝ))) :=
    ENNReal.ofReal_le_ofReal hconst
  -- assemble
  unfold Interface.trkH3_A_norm
  exact hstep1.trans (hstep2.trans hstep3)

/-- The fourth conjunct of H3 (`trkH3All`) with the repaired hypothesis `4 ≤ q`:
there is a positive constant `C`, independent of `N` and `q`, such that both the
`L^{q'}` bound for `A` and the elementary comparison `a^{1-3/q} ≤ C a` hold. -/
theorem trkH3_ANorm_clause_q4 (φ : Pos → ℝ) (hφ : Interface.trkH3_Mollifier φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N q : ℕ), 2 ≤ N → 4 ≤ q → q = Interface.trkH3_q N →
      Interface.trkH3_A_norm φ N q ≤
          ENNReal.ofReal (C * (Interface.trkH3_a N) ^ (1 - 3 / (q : ℝ))) ∧
        (Interface.trkH3_a N) ^ (1 - 3 / (q : ℝ)) ≤ C * Interface.trkH3_a N := by
  refine ⟨max (12 * Real.pi) (Real.exp 1), ?_, ?_⟩
  · have hpi : 0 < Real.pi := Real.pi_pos
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  · intro N q hN hq hqeq
    have ha : 0 < Interface.trkH3_a N := trkH3_a_pos hN
    have hpow_nonneg : 0 ≤ (Interface.trkH3_a N) ^ (1 - 3 / (q : ℝ)) :=
      Real.rpow_nonneg ha.le _
    have h1 : Interface.trkH3_A_norm φ N q ≤
        ENNReal.ofReal (max (12 * Real.pi) (Real.exp 1) *
          (Interface.trkH3_a N) ^ (1 - 3 / (q : ℝ))) := by
      refine (trkH3_A_norm_le (φ := φ) hφ hN hq).trans ?_
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hpow_nonneg
    have h2 : (Interface.trkH3_a N) ^ (1 - 3 / (q : ℝ)) ≤
        max (12 * Real.pi) (Real.exp 1) * Interface.trkH3_a N := by
      refine (trkH3_a_rpow_le_exp_mul hN hqeq).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) ha.le
    exact ⟨h1, h2⟩

end VPFPChaos.Tracking.H3
