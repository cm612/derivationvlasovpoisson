module

public import ChaosF.Section3.GroupsDefs
public import ChaosF.Section3.Scales
public import RepulsiveChaos.Step.Rest.Scales

/-! # Numerics for the lists of test paths (Job 3, `ln_`)

With `p = likelihoodScale N`, `P = sc eP N`, `L = logScale N`, and `κ ∈ (0,1]`, the integers
`b = ⌈p P^{-κ}⌉₊` and `r = ⌈p/(m₀' b)⌉₊`, and `A₀ = p P^{-2κ}`, satisfy for all large `N` the size
bounds used in the list counts, and the exponential bound
`exp(C_m L(1+A₀) r) (e C₂ A₀/b)^{rb} ≤ exp(-a p)`. -/

@[expose] public section

open MeasureTheory Set Finset Classical Filter Topology

namespace ChaosF.Proofs

open ChaosF S3

lemma ln_mul_sq {x : ℝ} (hx : 0 < x) (a b : ℝ) : x ^ a * (x ^ b) ^ 2 = x ^ (a + 2 * b) := by
  rw [← Real.rpow_natCast (x ^ b) 2, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
  congr 1
  push_cast
  ring

lemma ln_exp_pow (x : ℝ) (n : ℕ) : Real.exp x ^ n = Real.exp (n * x) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, ← Real.exp_add]
    congr 1
    push_cast
    ring

/-- The pointwise numerics for one large `N`. -/
lemma ln_point (a κ Cm C₂ m₀' : ℝ) (ha : 0 < a) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hCm : 0 ≤ Cm) (hC₂ : 0 ≤ C₂)
    (hm₀ : 1 ≤ m₀') {N : ℕ} (hN : 2 ≤ N)
    (h1 : 4 * Cm * (N : ℝ) ^ (-(κ * eP)) * m₀' ≤ κ * eP / 8)
    (h2 : 2 * m₀' * (N : ℝ) ^ (-(κ * eP)) ≤ 1)
    (h3 : 8 * m₀' * a ≤ κ * eP * logScale N)
    (h4 : Real.exp 1 * C₂ ≤ (N : ℝ) ^ (κ * eP / 2))
    (b r : ℕ) (A₀ : ℝ) (hb : b = ⌈likelihoodScale N * sc (-κ * eP) N⌉₊)
    (hr : r = ⌈likelihoodScale N / (m₀' * (b : ℝ))⌉₊)
    (hA : A₀ = likelihoodScale N * sc (-(2 * κ) * eP) N) :
    1 ≤ b ∧ (b : ℝ) ≤ 2 * (likelihoodScale N * sc (-κ * eP) N) ∧ 1 ≤ r ∧
      (r : ℝ) * b * m₀' ≤ 2 * likelihoodScale N ∧
      1024 * A₀ + A₀ ^ 2 * ((N : ℝ) ^ 9)⁻¹ ≤ 1025 * A₀ ∧ A₀ ≤ likelihoodScale N ∧
      likelihoodScale N ≤ N ∧
      Real.exp (Cm * logScale N * (1 + A₀) * r) * (Real.exp 1 * C₂ * A₀ / b) ^ (r * b) ≤
        Real.exp (-(a * likelihoodScale N)) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have heP : eP = 20069 / 1000000 := by unfold eP eta; norm_num
  have heta : (0 : ℝ) < eta := by unfold eta; norm_num
  have hq : (100315 : ℝ) * eta = 100315 / 1000000 := by unfold eta; norm_num
  have hpdef : likelihoodScale N = (N : ℝ) ^ ((100315 : ℝ) * eta) := rfl
  have hscdef : ∀ e : ℝ, sc e N = (N : ℝ) ^ e := fun e => rfl
  have hLdef : logScale N = Real.log (2 * N) := rfl
  have hκeP0 : 0 ≤ κ * eP := by rw [heP]; nlinarith
  have hkeP : κ * eP ≤ eP := by nlinarith
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = (N : ℝ) ^ (-(κ * eP)) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu_def]; exact Real.rpow_pos_of_pos hN0 _
  have hu1 : u ≤ 1 := by
    rw [hu_def]; exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have e1 : sc (-κ * eP) N = u := by rw [hscdef, hu_def]; congr 1; ring
  have e2 : sc (-(2 * κ) * eP) N = u ^ 2 := by
    rw [hscdef, hu_def, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    congr 1
    push_cast
    ring
  rw [e1] at hb ⊢
  rw [e2] at hA
  obtain ⟨p, hp_def⟩ : ∃ p : ℝ, p = likelihoodScale N := ⟨_, rfl⟩
  rw [← hp_def] at hb hr hA ⊢
  have hpq : p = (N : ℝ) ^ ((100315 : ℝ) * eta) := by rw [hp_def]; rfl
  have hp0 : 0 < p := by rw [hpq]; exact Real.rpow_pos_of_pos hN0 _
  have hq1 : (100315 : ℝ) * eta ≤ 1 := by rw [hq]; norm_num
  have hqnn : (0 : ℝ) ≤ (100315 : ℝ) * eta := by rw [hq]; norm_num
  have hpN : p ≤ N := by
    rw [hpq]
    calc (N : ℝ) ^ ((100315 : ℝ) * eta) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 hq1
      _ = N := Real.rpow_one _
  have hpu : 1 ≤ p * u := by
    have : p * u = (N : ℝ) ^ ((100315 : ℝ) * eta + -(κ * eP)) := by
      rw [hpq, hu_def, Real.rpow_add hN0]
    rw [this]
    apply Real.one_le_rpow hN1
    rw [hq]
    linarith
  have hpu2 : 1 ≤ p * u ^ 2 := by
    have : p * u ^ 2 = (N : ℝ) ^ ((100315 : ℝ) * eta + 2 * (-(κ * eP))) := by
      rw [hpq, hu_def, ln_mul_sq hN0]
    rw [this]
    apply Real.one_le_rpow hN1
    rw [hq]
    linarith
  -- the grid of `b`
  have hbge : p * u ≤ b := by rw [hb]; exact Nat.le_ceil _
  have hblt : (b : ℝ) < p * u + 1 := by
    rw [hb]; exact Nat.ceil_lt_add_one (mul_pos hp0 hu0).le
  have hb1 : 1 ≤ b := by
    have : (1 : ℝ) ≤ b := le_trans hpu hbge
    exact_mod_cast this
  have hb2 : (b : ℝ) ≤ 2 * (p * u) := by linarith
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  -- the grid of `r`
  have hmb : 0 < m₀' * (b : ℝ) := mul_pos (by linarith) hbpos
  have hx0 : 0 < p / (m₀' * (b : ℝ)) := div_pos hp0 hmb
  have hrlt : (r : ℝ) < p / (m₀' * (b : ℝ)) + 1 := by
    rw [hr]; exact Nat.ceil_lt_add_one hx0.le
  have hrge : p / (m₀' * (b : ℝ)) ≤ r := by rw [hr]; exact Nat.le_ceil _
  have hrpos : (0 : ℝ) < r := lt_of_lt_of_le hx0 hrge
  have hr1 : 1 ≤ r := by
    have : 0 < r := by exact_mod_cast hrpos
    omega
  have hxmb : p / (m₀' * (b : ℝ)) * (m₀' * (b : ℝ)) = p := div_mul_cancel₀ p hmb.ne'
  have hxu : p / (m₀' * (b : ℝ)) * u ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hmb]
    linarith [mul_le_mul_of_nonneg_right hm₀ hbpos.le]
  have hru : (r : ℝ) * u ≤ 2 := by
    linarith [mul_le_mul_of_nonneg_right hrlt.le hu0.le]
  have hh2 : 2 * m₀' * u ≤ 1 := by rw [hu_def]; exact h2
  have hrb : (r : ℝ) * b * m₀' ≤ 2 * p := by
    have hA1 : (r : ℝ) * b * m₀' ≤ (p / (m₀' * (b : ℝ)) + 1) * b * m₀' :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrlt.le hbpos.le) (by linarith)
    have hA2 : (p / (m₀' * (b : ℝ)) + 1) * b * m₀' = p + b * m₀' := by
      have : (p / (m₀' * (b : ℝ)) + 1) * b * m₀' = p / (m₀' * (b : ℝ)) * (m₀' * (b : ℝ)) + b * m₀' := by
        ring
      rw [this, hxmb]
    have hB : (b : ℝ) * m₀' ≤ p := by
      have h := mul_le_mul_of_nonneg_right hb2 (by linarith : (0 : ℝ) ≤ m₀')
      have h' : p * (2 * m₀' * u) ≤ p * 1 := mul_le_mul_of_nonneg_left hh2 hp0.le
      linarith
    linarith
  have hR_ge : p ≤ (r : ℝ) * b * m₀' := by
    have : p / (m₀' * (b : ℝ)) * (m₀' * (b : ℝ)) ≤ (r : ℝ) * (m₀' * (b : ℝ)) :=
      mul_le_mul_of_nonneg_right hrge hmb.le
    linarith
  -- the set `A₀`
  have hA_def : A₀ = p * u ^ 2 := hA
  have hA1 : 1 ≤ A₀ := by rw [hA_def]; exact hpu2
  have hA0 : 0 ≤ A₀ := by linarith
  have hAu : A₀ ≤ p := by
    rw [hA_def]
    exact mul_le_of_le_one_right hp0.le (pow_le_one₀ hu0.le hu1)
  have hAb : A₀ ≤ u * b := by
    rw [hA_def]; linarith [mul_le_mul_of_nonneg_left hbge hu0.le]
  -- the size of `r`
  have G1 : (1 + A₀) * r ≤ 4 * p * u := by
    have h5 : (1 + A₀) * r * u ≤ 4 * A₀ := by
      have : (1 + A₀) * (r * u) ≤ (1 + A₀) * 2 := mul_le_mul_of_nonneg_left hru (by linarith)
      linarith
    have h6 : 4 * A₀ = 4 * p * u * u := by rw [hA_def]; ring
    exact le_of_mul_le_mul_right (by linarith) hu0
  -- the logarithm
  have hLl : logScale N ≤ 2 * Real.log N := by
    rw [hLdef, Real.log_mul (by norm_num) hN0.ne']
    have : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hNr
    linarith
  have hLpos : 0 < logScale N := by
    rw [hLdef]; exact Real.log_pos (by linarith)
  -- the bound on `A₀ / b`
  have hX : Real.exp 1 * C₂ * A₀ / b ≤ Real.exp (Real.log N * (-(κ * eP / 2))) := by
    calc Real.exp 1 * C₂ * A₀ / b = (Real.exp 1 * C₂) * (A₀ / b) := by ring
      _ ≤ (Real.exp 1 * C₂) * u := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.exp_pos 1).le hC₂)
          rw [div_le_iff₀ hbpos]; exact hAb
      _ ≤ (N : ℝ) ^ (κ * eP / 2) * u := mul_le_mul_of_nonneg_right h4 hu0.le
      _ = (N : ℝ) ^ (-(κ * eP / 2)) := by
          rw [hu_def, ← Real.rpow_add hN0]; congr 1; ring
      _ = Real.exp (Real.log N * (-(κ * eP / 2))) := Real.rpow_def_of_pos hN0 _
  have hXnn : 0 ≤ Real.exp 1 * C₂ * A₀ / b :=
    div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos 1).le hC₂) hA0) hbpos.le
  have hpow : (Real.exp 1 * C₂ * A₀ / b) ^ (r * b) ≤ Real.exp (Real.log N * (-(κ * eP / 2))) ^ (r * b) :=
    pow_le_pow_left₀ hXnn hX _
  rw [ln_exp_pow] at hpow
  push_cast at hpow
  -- the exponent
  have hR0 : 0 ≤ (r : ℝ) * b := by positivity
  have hLl2 : logScale N / 2 ≤ Real.log N := by linarith
  have T1 : Cm * logScale N * (1 + A₀) * r ≤ Cm * logScale N * (4 * p * u) := by
    have := mul_le_mul_of_nonneg_left G1 (mul_nonneg hCm hLpos.le)
    linarith
  have T2 : (r : ℝ) * b * (Real.log N * (-(κ * eP / 2))) ≤ -(κ * eP / 4) * logScale N * ((r : ℝ) * b) := by
    have := mul_le_mul_of_nonneg_left hLl2 (mul_nonneg hκeP0 hR0)
    linarith
  have h1' : 4 * Cm * u * m₀' ≤ κ * eP / 8 := by rw [hu_def]; exact h1
  have M2 : 4 * Cm * u * m₀' * (logScale N * p) ≤ κ * eP / 8 * (logScale N * p) :=
    mul_le_mul_of_nonneg_right h1' (mul_nonneg hLpos.le hp0.le)
  have M3 : 8 * m₀' * a * p ≤ κ * eP * logScale N * p := mul_le_mul_of_nonneg_right h3 hp0.le
  have M1 : (κ * eP / 4) * logScale N * p ≤ (κ * eP / 4) * logScale N * ((r : ℝ) * b * m₀') := by
    apply mul_le_mul_of_nonneg_left hR_ge
    exact mul_nonneg (by linarith) hLpos.le
  have hm0pos : (0 : ℝ) < m₀' := by linarith
  have key0 : (4 * Cm * (logScale N) * (p * u) - (κ * eP / 4) * logScale N * ((r : ℝ) * b)) * m₀' ≤
      -(a * p) * m₀' := by
    linarith
  have key1 : 4 * Cm * (logScale N) * (p * u) - (κ * eP / 4) * logScale N * ((r : ℝ) * b) ≤ -(a * p) :=
    le_of_mul_le_mul_right key0 hm0pos
  have key : Cm * logScale N * (1 + A₀) * r + (r : ℝ) * b * (Real.log N * (-(κ * eP / 2))) ≤ -(a * p) := by
    linarith
  -- the constant part `1024 A₀ + A₀² N^{-9} ≤ 1025 A₀`
  have hq9 : A₀ * ((N : ℝ) ^ 9)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (pow_pos hN0 9)]
    have : (N : ℝ) ≤ (N : ℝ) ^ 9 := le_self_pow₀ hN1 (by norm_num)
    linarith
  have hsq : A₀ ^ 2 * ((N : ℝ) ^ 9)⁻¹ ≤ A₀ := by
    linarith [mul_le_mul_of_nonneg_left hq9 hA0]
  have hpN' : p ≤ N := hpN
  refine ⟨hb1, by linarith, hr1, hrb, by linarith, hAu, hpN', ?_⟩
  calc Real.exp (Cm * logScale N * (1 + A₀) * r) * (Real.exp 1 * C₂ * A₀ / b) ^ (r * b)
      ≤ Real.exp (Cm * logScale N * (1 + A₀) * r) * Real.exp (((r : ℝ) * b) * (Real.log N * (-(κ * eP / 2)))) :=
        mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
    _ = Real.exp (Cm * logScale N * (1 + A₀) * r + (r : ℝ) * b * (Real.log N * (-(κ * eP / 2)))) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(a * p)) := Real.exp_le_exp.2 key

/-- **The numerics of the lists.**  For `a > 0`, `0 < κ ≤ 1`, and constants `C_m, C₂ ≥ 0`, `m₀ ≥ 1`, for all large `N`
the integers `b = ⌈p P^{-κ}⌉₊`, `r = ⌈p/(m₀ b)⌉₊` and the number `A₀ = p P^{-2κ}` satisfy the size bounds of the
list counts and the exponential bound `exp(C_m L(1+A₀) r)(e C₂ A₀/b)^{rb} ≤ exp(-a p)`. -/
theorem ln_numeric (a κ Cm C₂ : ℝ) (m₀ : ℕ) (ha : 0 < a) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hCm : 0 ≤ Cm)
    (hC₂ : 0 ≤ C₂) (hm₀ : 1 ≤ m₀) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ b r : ℕ, ∀ A₀ : ℝ,
      b = ⌈likelihoodScale N * sc (-κ * eP) N⌉₊ → r = ⌈likelihoodScale N / ((m₀ : ℝ) * (b : ℝ))⌉₊ →
      A₀ = likelihoodScale N * sc (-(2 * κ) * eP) N →
      1 ≤ b ∧ (b : ℝ) ≤ 2 * (likelihoodScale N * sc (-κ * eP) N) ∧ 1 ≤ r ∧
        (r : ℝ) * b * m₀ ≤ 2 * likelihoodScale N ∧
        1024 * A₀ + A₀ ^ 2 * ((N : ℝ) ^ 9)⁻¹ ≤ 1025 * A₀ ∧ A₀ ≤ likelihoodScale N ∧
        likelihoodScale N ≤ N ∧
        Real.exp (Cm * logScale N * (1 + A₀) * r) * (Real.exp 1 * C₂ * A₀ / b) ^ (r * b) ≤
          Real.exp (-(a * likelihoodScale N)) := by
  have hm' : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
  have hs : 0 < κ * eP := by
    have : 0 < eP := by unfold eP eta; norm_num
    positivity
  have hs2 : 0 < κ * eP / 2 := by linarith
  have ev1 := RepulsiveChaos.StepRest.logPow_rpow_small (4 * Cm * m₀) (κ * eP) (κ * eP / 8) 0 hs
    (by positivity)
  have ev2 := RepulsiveChaos.StepRest.logPow_rpow_small (2 * m₀) (κ * eP) 1 0 hs one_pos
  have hT : Tendsto (fun N : ℕ => 2 * (N : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have ev3 : ∀ᶠ N : ℕ in atTop, 8 * (m₀ : ℝ) * a / (κ * eP) ≤ Real.log (2 * (N : ℝ)) :=
    (Real.tendsto_log_atTop.comp hT).eventually_ge_atTop _
  have ev4 : ∀ᶠ N : ℕ in atTop, Real.exp 1 * C₂ ≤ (N : ℝ) ^ (κ * eP / 2) :=
    ((tendsto_rpow_atTop hs2).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have ev5 : ∀ᶠ N : ℕ in atTop, 2 ≤ N := eventually_ge_atTop 2
  have hev : ∀ᶠ N : ℕ in atTop, 4 * Cm * (N : ℝ) ^ (-(κ * eP)) * (m₀ : ℝ) ≤ κ * eP / 8 ∧
      2 * (m₀ : ℝ) * (N : ℝ) ^ (-(κ * eP)) ≤ 1 ∧ 8 * (m₀ : ℝ) * a ≤ κ * eP * logScale N ∧
      Real.exp 1 * C₂ ≤ (N : ℝ) ^ (κ * eP / 2) ∧ 2 ≤ N := by
    filter_upwards [ev1, ev2, ev3, ev4, ev5] with N e1 e2 e3 e4 e5
    refine ⟨?_, ?_, ?_, e4, e5⟩
    · simp only [pow_zero, mul_one] at e1
      linarith
    · simp only [pow_zero, mul_one] at e2
      linarith
    · have h := (div_le_iff₀ hs).1 e3
      have hL : logScale N = Real.log (2 * (N : ℝ)) := rfl
      rw [hL]
      linarith
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨N₀, fun N hN b r A₀ hb hr hA => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hN₀ N hN
  exact ln_point a κ Cm C₂ m₀ ha hκ hκ1 hCm hC₂ hm' h5 h1 h2 h3 h4 b r A₀ hb hr hA

end ChaosF.Proofs
