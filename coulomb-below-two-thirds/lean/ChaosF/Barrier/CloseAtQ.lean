module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.ClusterTailMain
public import ChaosF.Barrier.ProbCluster
public import ChaosF.Barrier.LaunchData
public import ChaosF.Barrier.Label
public import ChaosF.Barrier.ClusterPower
public import ChaosF.Barrier.ClusterMono
public import ChaosF.Barrier.CloseTail
public import ChaosF.Barrier.Flow.Assembly
public import ChaosF.Barrier.Flow.Kernel

/-! # Section 13, B8: `tail_barrier_at_q_of` and `gaussian_barrier_at_q_of`: the bound at `ε = q = 1/N` (`ε N = N⁻¹`,
`R N = N^{-2/3}`), with the cluster construction and `μ = max 1 (p^{1-1/j})`, `j = 3` (chaos) or `j = 2` (Maxwellian).

Helpers prefixed `aq_`. -/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter Topology
open ChaosF

/-- `x_N ≥ 0` and `x_N^k → 0` give `x_N → 0`. -/
theorem aq_root (x : ℕ → ℝ) (k : ℕ) (hk : k ≠ 0) (hx0 : ∀ N, 0 ≤ x N)
    (h : Tendsto (fun N => x N ^ k) atTop (𝓝 0)) : Tendsto x atTop (𝓝 0) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have hk' : (k : ℝ) ≠ 0 := hkpos.ne'
  have h2 := h.rpow_const (p := (k : ℝ)⁻¹) (Or.inr (inv_nonneg.2 hkpos.le))
  rw [Real.zero_rpow (inv_ne_zero hk')] at h2
  refine h2.congr' ?_
  filter_upwards with N
  rw [← Real.rpow_natCast, ← Real.rpow_mul (hx0 N), mul_inv_cancel₀ hk', Real.rpow_one]

/-- `log^j / p → 0` with `j ≠ 0` forces `p → ∞`. -/
theorem aq_pinf (p : ℕ → ℝ) (hp : ∀ N, 0 < p N) (j : ℕ) (hj : j ≠ 0)
    (hlog : Tendsto (fun N : ℕ => Real.log N ^ j / p N) atTop (𝓝 0)) : Tendsto p atTop atTop := by
  have hL : Tendsto (fun N : ℕ => Real.log N ^ j) atTop atTop :=
    (tendsto_pow_atTop hj).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_atTop_mono' atTop ?_ hL
  filter_upwards [hlog.eventually (Iio_mem_nhds one_pos)] with N hN
  exact ((div_lt_one (hp N)).1 hN).le

/-- The `N^{-2/3}` cube identity: `N^2 (N^{-2/3})^3 = 1`. -/
theorem aq_R {N : ℕ} (hN : 1 ≤ N) : (N : ℝ) ^ 2 * ((N : ℝ) ^ (-(2 / 3 : ℝ))) ^ 3 = 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [cp_pow3 hN0.le, ← Real.rpow_natCast ((N : ℝ)) 2, ← Real.rpow_add hN0,
    show ((2 : ℕ) : ℝ) + -(2 / 3 : ℝ) * 3 = 0 by norm_num, Real.rpow_zero]

/-- `p^{r} ≤ m` with `r = 2/3`, `m ≥ 0`, gives `p ≤ m √m`. -/
theorem aq_gain1 (p m : ℝ) (hp : 0 < p) (hm : p ^ (2 / 3 : ℝ) ≤ m) (hm0 : 0 ≤ m) :
    p ≤ m * Real.sqrt m := by
  have hq : (p ^ (2 / 3 : ℝ)) ^ 3 = p ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    norm_num
  have hq0 : 0 ≤ p ^ (2 / 3 : ℝ) := Real.rpow_nonneg hp.le _
  have h3 : (p ^ (2 / 3 : ℝ)) ^ 3 ≤ m ^ 3 := pow_le_pow_left₀ hq0 hm 3
  have hX : (m * Real.sqrt m) ^ 2 = m ^ 3 := by
    rw [mul_pow, Real.sq_sqrt hm0]
    ring
  have hX0 : 0 ≤ m * Real.sqrt m := mul_nonneg hm0 (Real.sqrt_nonneg _)
  nlinarith

/-- `p^{1/2} ≤ m`, `m ≥ 0`, gives `p ≤ m · m`. -/
theorem aq_gain2 (p m : ℝ) (hp : 0 < p) (hm : p ^ (1 / 2 : ℝ) ≤ m) (hm0 : 0 ≤ m) :
    p ≤ m * Real.sqrt m ^ 2 := by
  have hq : (p ^ (1 / 2 : ℝ)) ^ 2 = p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
    norm_num
  have hq0 : 0 ≤ p ^ (1 / 2 : ℝ) := Real.rpow_nonneg hp.le _
  have h2 : (p ^ (1 / 2 : ℝ)) ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hq0 hm 2
  rw [Real.sq_sqrt hm0]
  nlinarith

/-- `μ = max 1 (p^r) ≤ 1 + p^r` gives `m/N → 0` from `p/N → 0`. -/
theorem aq_mN (p m : ℕ → ℝ) (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (hp : ∀ N, 0 < p N)
    (hm1 : ∀ N : ℕ, 1 ≤ N → 1 ≤ m N) (hmle : ∀ N : ℕ, 1 ≤ N → m N ≤ 1 + p N ^ r)
    (hpN : Tendsto (fun N : ℕ => p N / N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => m N / N) atTop (𝓝 0) := by
  have hbound : ∀ N : ℕ, 1 ≤ N → m N / N ≤ 1 / (N : ℝ) + (p N / N) ^ r := by
    intro N hN
    have hNle : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    have hNr : (N : ℝ) ^ r ≤ N := by
      calc (N : ℝ) ^ r ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNle hr1
        _ = N := Real.rpow_one _
    have hNr0 : (0 : ℝ) < (N : ℝ) ^ r := Real.rpow_pos_of_pos hN0 r
    have hpr : 0 ≤ p N ^ r := (Real.rpow_pos_of_pos (hp N) r).le
    rw [Real.div_rpow (hp N).le hN0.le]
    have h1 : m N / N ≤ (1 + p N ^ r) / N := div_le_div_of_nonneg_right (hmle N hN) hN0.le
    have h2 : p N ^ r / N ≤ p N ^ r / (N : ℝ) ^ r := div_le_div_of_nonneg_left hpr hNr0 hNr
    calc m N / N ≤ (1 + p N ^ r) / N := h1
      _ = 1 / N + p N ^ r / N := by ring
      _ ≤ 1 / N + p N ^ r / (N : ℝ) ^ r := by linarith
  have hlim : Tendsto (fun N : ℕ => 1 / (N : ℝ) + (p N / N) ^ r) atTop (𝓝 (0 + 0 ^ r)) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add (hpN.rpow_const (Or.inr hr.le))
  rw [Real.zero_rpow hr.ne', add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have : (1 : ℝ) ≤ m N := hm1 N hN
    exact div_nonneg (by linarith) (Nat.cast_nonneg N)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact hbound N hN

/-- `(log N)^j / p → 0`, `j ≠ 0`, `r = 1 - 1/j`: then `(2 + 2 max(1, p^r) log N)/p → 0`. -/
theorem aq_gfun (p : ℕ → ℝ) (hp : ∀ N, 0 < p N) (j : ℕ) (hj : j ≠ 0) (r : ℝ) (hr : r = 1 - 1 / (j : ℝ))
    (hlog : Tendsto (fun N : ℕ => Real.log N ^ j / p N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (2 + 2 * max 1 (p N ^ r) * Real.log N) / p N) atTop (𝓝 0) := by
  have hpinf := aq_pinf p hp j hj hlog
  have hjpos : (0 : ℝ) < j := Nat.cast_pos.2 (Nat.pos_of_ne_zero hj)
  have hj' : (j : ℝ) ≠ 0 := hjpos.ne'
  have hpow : ∀ N : ℕ, (p N ^ (1 / (j : ℝ))) ^ j = p N := by
    intro N
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hp N).le, one_div, inv_mul_cancel₀ hj', Real.rpow_one]
  have hwj : Tendsto (fun N : ℕ => (Real.log N / p N ^ (1 / (j : ℝ))) ^ j) atTop (𝓝 0) := by
    refine hlog.congr (fun N => ?_)
    rw [div_pow, hpow N]
  have hw0 : ∀ N : ℕ, 0 ≤ Real.log N / p N ^ (1 / (j : ℝ)) := fun N =>
    div_nonneg (Real.log_natCast_nonneg N) (Real.rpow_nonneg (hp N).le _)
  have hwt := aq_root (fun N : ℕ => Real.log N / p N ^ (1 / (j : ℝ))) j hj hw0 hwj
  have hmain : ∀ N : ℕ, 1 ≤ N → 1 ≤ p N →
      (2 + 2 * max 1 (p N ^ r) * Real.log N) / p N
        ≤ 2 / p N + 4 * (Real.log N / p N ^ (1 / (j : ℝ))) := by
    intro N hN hp1
    have hL0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    have hpN0 : 0 < p N := hp N
    have hpr0 : 0 ≤ p N ^ r := Real.rpow_nonneg hpN0.le r
    have hmax : max 1 (p N ^ r) ≤ 1 + p N ^ r := max_le (by linarith) (by linarith)
    have hq : p N ^ r * Real.log N / p N = Real.log N / p N ^ (1 / (j : ℝ)) := by
      rw [hr, Real.rpow_sub hpN0, Real.rpow_one]
      field_simp
    have hle : Real.log N / p N ≤ Real.log N / p N ^ (1 / (j : ℝ)) := by
      have hs1 : p N ^ (1 / (j : ℝ)) ≤ p N := by
        calc p N ^ (1 / (j : ℝ)) ≤ p N ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hp1 (by
                rw [div_le_one hjpos]
                exact_mod_cast Nat.one_le_iff_ne_zero.2 hj)
          _ = p N := Real.rpow_one _
      exact div_le_div_of_nonneg_left hL0 (Real.rpow_pos_of_pos hpN0 _) hs1
    have hnum : (2 + 2 * max 1 (p N ^ r) * Real.log N) / p N
        ≤ (2 + 2 * (1 + p N ^ r) * Real.log N) / p N :=
      div_le_div_of_nonneg_right (by nlinarith) hpN0.le
    have hsplit : (2 + 2 * (1 + p N ^ r) * Real.log N) / p N
        = 2 / p N + 2 * (Real.log N / p N) + 2 * (p N ^ r * Real.log N / p N) := by ring
    rw [hsplit, hq] at hnum
    have hw := hwt
    linarith
  have hlim2 : Tendsto (fun N : ℕ => 2 / p N + 4 * (Real.log N / p N ^ (1 / (j : ℝ)))) atTop
      (𝓝 (0 + 4 * 0)) :=
    (tendsto_const_nhds.div_atTop hpinf).add (hwt.const_mul 4)
  rw [mul_zero, add_zero] at hlim2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim2 ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hpinf.eventually (eventually_ge_atTop 1)] with N hN hp1
    have hL0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    have hm1 : (1 : ℝ) ≤ max 1 (p N ^ r) := le_max_left _ _
    apply div_nonneg _ (hp N).le
    have : 0 ≤ max 1 (p N ^ r) * Real.log N := mul_nonneg (by linarith) hL0
    linarith
  · filter_upwards [eventually_ge_atTop 1, hpinf.eventually (eventually_ge_atTop 1)] with N hN hp1
    exact hmain N hN hp1

/-- The cluster scales at `ε = q = 1/N`, `R = N^{-2/3}`, for any `p` and `m` with the listed properties. -/
theorem aq_scales (θ : ℕ) (p m : ℕ → ℝ) (hp : ∀ N, 0 < p N) (hm1 : ∀ N : ℕ, 1 ≤ N → 1 ≤ m N)
    (hmtop : Tendsto m atTop atTop) (hmN : Tendsto (fun N : ℕ => m N / N) atTop (𝓝 0))
    (hgain : ∀ N : ℕ, 1 ≤ N → p N ≤ m N * Real.sqrt (m N) ^ θ)
    (hcost0 : Tendsto (fun N : ℕ => (Real.log N ^ 2) ^ (θ - 1) / p N) atTop (𝓝 0)) :
    ClusterScales θ p (fun N : ℕ => (N : ℝ)⁻¹) m (fun N : ℕ => (N : ℝ) ^ (-(2 / 3 : ℝ))) := by
  have hNle : ∀ N : ℕ, 1 ≤ N → (1 : ℝ) ≤ N := fun N hN => by exact_mod_cast hN
  have hNpos : ∀ N : ℕ, 1 ≤ N → (0 : ℝ) < N := fun N hN => by linarith [hNle N hN]
  have hNN : ∀ N : ℕ, 1 ≤ N → (N : ℝ) * (N : ℝ)⁻¹ = 1 := fun N hN => mul_inv_cancel₀ (hNpos N hN).ne'
  have hsq : ∀ N : ℕ, 1 ≤ N → m N / ((N : ℝ) * (N : ℝ)⁻¹) = m N := fun N hN => by
    rw [hNN N hN, div_one]
  have hsqrt1 : ∀ N : ℕ, 1 ≤ N → 1 ≤ Real.sqrt (m N) := fun N hN => by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (hm1 N hN)
  have hsinv : ∀ N : ℕ, 1 ≤ N → (Real.sqrt (m N))⁻¹ ≤ 1 := fun N hN =>
    inv_le_one_of_one_le₀ (hsqrt1 N hN)
  have hsinv0 : ∀ N : ℕ, 0 ≤ (Real.sqrt (m N))⁻¹ := fun N => inv_nonneg.2 (Real.sqrt_nonneg _)
  have hN23 : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ^ (-(2 / 3 : ℝ)) = ((N : ℝ) ^ (2 / 3 : ℝ))⁻¹ := fun N hN => by
    rw [Real.rpow_neg (hNpos N hN).le]
  have hN13 : ∀ N : ℕ, 1 ≤ N → (N : ℝ)⁻¹ * (N : ℝ) ^ (2 / 3 : ℝ) = (N : ℝ) ^ (-(1 / 3 : ℝ)) := fun N hN => by
    rw [← Real.rpow_neg_one, ← Real.rpow_add (hNpos N hN)]
    congr 1
    norm_num
  have hdrift_val : ∀ N : ℕ, 1 ≤ N →
      (N : ℝ)⁻¹ / Real.sqrt (m N / ((N : ℝ) * (N : ℝ)⁻¹)) * Real.log N ^ 2 / (N : ℝ) ^ (-(2 / 3 : ℝ))
        = (N : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log N ^ 2 * (Real.sqrt (m N))⁻¹ := fun N hN => by
    rw [hsq N hN, hN23 N hN, div_inv_eq_mul, ← hN13 N hN]
    ring
  have haccel_far : ∀ N : ℕ, 1 ≤ N →
      ((N : ℝ)⁻¹ / Real.sqrt (m N / ((N : ℝ) * (N : ℝ)⁻¹))) ^ 2 * (N : ℝ) ^ (-(2 / 3 : ℝ))
        / ((N : ℝ) ^ (-(2 / 3 : ℝ))) ^ 3 = (N : ℝ) ^ (-(2 / 3 : ℝ)) * (m N)⁻¹ := fun N hN => by
    have hN0 := hNpos N hN
    have hmN0 : 0 ≤ m N := by linarith [hm1 N hN]
    have hm' : m N ≠ 0 := by linarith [hm1 N hN]
    have key : ((N : ℝ) ^ (-1 : ℝ)) ^ 2 * (N : ℝ) ^ (-(2 / 3 : ℝ)) / ((N : ℝ) ^ (-(2 / 3 : ℝ))) ^ 3
        = (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
      rw [cp_pow2 hN0.le, cp_pow3 hN0.le, ← Real.rpow_add hN0, ← Real.rpow_sub hN0]
      congr 1
      norm_num
    rw [hsq N hN, div_pow, Real.sq_sqrt hmN0, ← Real.rpow_neg_one (N : ℝ)]
    calc _ = ((N : ℝ) ^ (-1 : ℝ)) ^ 2 * (N : ℝ) ^ (-(2 / 3 : ℝ)) / ((N : ℝ) ^ (-(2 / 3 : ℝ))) ^ 3 * (m N)⁻¹ := by
          ring
      _ = _ := by rw [key]
  have haccel_near : ∀ N : ℕ, 1 ≤ N →
      ((N : ℝ)⁻¹ / Real.sqrt (m N / ((N : ℝ) * (N : ℝ)⁻¹))) ^ 2 * m N * (N : ℝ) ^ (-(1 / 3 : ℝ))
        / (N : ℝ) ^ (-(2 / 3 : ℝ)) = (N : ℝ) ^ (-(5 / 3 : ℝ)) := fun N hN => by
    have hN0 := hNpos N hN
    have hmN0 : 0 ≤ m N := by linarith [hm1 N hN]
    have hm' : m N ≠ 0 := by linarith [hm1 N hN]
    have key : ((N : ℝ) ^ (-1 : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 / 3 : ℝ)) / (N : ℝ) ^ (-(2 / 3 : ℝ))
        = (N : ℝ) ^ (-(5 / 3 : ℝ)) := by
      rw [cp_pow2 hN0.le, ← Real.rpow_add hN0, ← Real.rpow_sub hN0]
      congr 1
      norm_num
    rw [hsq N hN, div_pow, Real.sq_sqrt hmN0, ← Real.rpow_neg_one (N : ℝ)]
    calc _ = ((N : ℝ) ^ (-1 : ℝ)) ^ 2 * (N : ℝ) ^ (-(1 / 3 : ℝ)) / (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
          field_simp
      _ = _ := key
  have hexterior_val : ∀ N : ℕ, 1 ≤ N →
      (N : ℝ)⁻¹ / Real.sqrt (m N / ((N : ℝ) * (N : ℝ)⁻¹)) *
        ((N : ℝ) ^ (-(2 / 3 : ℝ)) / ((N : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 + m N * (N : ℝ) ^ (-(1 / 3 : ℝ)))
        = ((N : ℝ) ^ (-(1 / 3 : ℝ)) + m N / N * (N : ℝ) ^ (-(1 / 3 : ℝ))) * (Real.sqrt (m N))⁻¹ := fun N hN => by
    have hN0 := hNpos N hN
    have v1 : (N : ℝ) ^ (-(2 / 3 : ℝ)) / ((N : ℝ) ^ (-(2 / 3 : ℝ))) ^ 2 = (N : ℝ) ^ (2 / 3 : ℝ) := by
      rw [cp_pow2 hN0.le, ← Real.rpow_sub hN0]
      congr 1
      norm_num
    rw [hsq N hN, v1, ← hN13 N hN]
    ring
  have h13 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
    (cm_rpow_log_tendsto (-(1 / 3 : ℝ)) (by norm_num) 0).congr (fun N => by simp)
  have h23 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) :=
    (cm_rpow_log_tendsto (-(2 / 3 : ℝ)) (by norm_num) 0).congr (fun N => by simp)
  have h53 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(5 / 3 : ℝ))) atTop (𝓝 0) :=
    (cm_rpow_log_tendsto (-(5 / 3 : ℝ)) (by norm_num) 0).congr (fun N => by simp)
  have hYt : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 3 : ℝ)) + m N / N * (N : ℝ) ^ (-(1 / 3 : ℝ)))
      atTop (𝓝 0) := by
    have := h13.add (hmN.mul h13)
    rwa [mul_zero, add_zero] at this

  refine
    { p_pos := hp, eps_pos := ?_, mu_one := hm1, R_pos := ?_, R_le := ?_, gain := ?_, speed := ?_,
      mu_small := hmN, eps_small := ?_, R_small := ?_, cost := ?_, drift := ?_, accel_far := ?_,
      accel_near := ?_, exterior_speed := ?_ }
  · intro N hN
    exact inv_pos.2 (hNpos N hN)
  · intro N hN
    exact Real.rpow_pos_of_pos (hNpos N hN) _
  · intro N hN
    exact Real.rpow_le_rpow_of_exponent_le (hNle N hN) (by norm_num)
  · refine ⟨1, one_pos, fun N hN => ?_⟩
    show 1 * p N ≤ m N * Real.sqrt (m N / ((N : ℝ) * (N : ℝ)⁻¹)) ^ θ
    rw [hsq N hN, one_mul]
    exact hgain N hN
  · refine hmtop.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (hsq N hN).symm
  · refine cp_tendsto_zero (e := -(2 / 3 : ℝ)) (k := 0) (by norm_num) (fun N hN => ?_)
    show (N : ℝ)⁻¹ * (N : ℝ) ^ (1 / 3 : ℝ) = (N : ℝ) ^ (-(2 / 3 : ℝ)) * Real.log N ^ 0
    rw [pow_zero, mul_one, ← Real.rpow_neg_one, ← Real.rpow_add (hNpos N hN)]
    congr 1
    norm_num
  · refine cp_tendsto_zero (e := -1) (k := 0) (by norm_num) (fun N hN => ?_)
    show (N : ℝ) * ((N : ℝ) ^ (-(2 / 3 : ℝ))) ^ 3 = (N : ℝ) ^ (-1 : ℝ) * Real.log N ^ 0
    rw [pow_zero, mul_one, cp_pow3 (hNpos N hN).le, show (-1 : ℝ) = 1 + (-(2 / 3 : ℝ)) * 3 by norm_num,
      Real.rpow_add (hNpos N hN), Real.rpow_one]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcost0 ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hval : (N : ℝ) * ((N : ℝ)⁻¹ / Real.sqrt (m N / ((N : ℝ) * (N : ℝ)⁻¹))) * (Real.log N ^ 2) ^ (θ - 1) / p N
          = (Real.log N ^ 2) ^ (θ - 1) / p N * (Real.sqrt (m N))⁻¹ := by
        rw [hsq N hN]
        have : Real.sqrt (m N) ≠ 0 := (Real.sqrt_pos.2 (by linarith [hm1 N hN])).ne'
        have : (N : ℝ) ≠ 0 := (hNpos N hN).ne'
        field_simp
      show 0 ≤ (N : ℝ) * ((N : ℝ)⁻¹ / Real.sqrt (m N / ((N : ℝ) * (N : ℝ)⁻¹))) * (Real.log N ^ 2) ^ (θ - 1) / p N
      rw [hval]
      exact mul_nonneg (div_nonneg (pow_nonneg (sq_nonneg _) _) (hp N).le) (hsinv0 N)
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hval : (N : ℝ) * ((N : ℝ)⁻¹ / Real.sqrt (m N / ((N : ℝ) * (N : ℝ)⁻¹))) * (Real.log N ^ 2) ^ (θ - 1) / p N
          = (Real.log N ^ 2) ^ (θ - 1) / p N * (Real.sqrt (m N))⁻¹ := by
        rw [hsq N hN]
        have : Real.sqrt (m N) ≠ 0 := (Real.sqrt_pos.2 (by linarith [hm1 N hN])).ne'
        have : (N : ℝ) ≠ 0 := (hNpos N hN).ne'
        field_simp
      show (N : ℝ) * ((N : ℝ)⁻¹ / Real.sqrt (m N / ((N : ℝ) * (N : ℝ)⁻¹))) * (Real.log N ^ 2) ^ (θ - 1) / p N
        ≤ (Real.log N ^ 2) ^ (θ - 1) / p N
      rw [hval]
      exact mul_le_of_le_one_right (div_nonneg (pow_nonneg (sq_nonneg _) _) (hp N).le) (hsinv N hN)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (cm_rpow_log_tendsto (-(1 / 3 : ℝ)) (by norm_num) 2) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      rw [hdrift_val N hN]
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (sq_nonneg _)) (hsinv0 N)
    · filter_upwards [eventually_ge_atTop 1] with N hN
      rw [hdrift_val N hN]
      have h0 : 0 ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) * Real.log N ^ 2 :=
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (sq_nonneg _)
      exact mul_le_of_le_one_right h0 (hsinv N hN)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h23 ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      rw [haccel_far N hN]
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) (inv_nonneg.2 (by linarith [hm1 N hN]))
    · filter_upwards [eventually_ge_atTop 1] with N hN
      rw [haccel_far N hN]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg N) _) (inv_le_one_of_one_le₀ (hm1 N hN))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h53 ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      rw [haccel_near N hN]
      exact (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    · filter_upwards [eventually_ge_atTop 1] with N hN
      rw [haccel_near N hN]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hYt ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      rw [hexterior_val N hN]
      have h0 : 0 ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) + m N / N * (N : ℝ) ^ (-(1 / 3 : ℝ)) :=
        add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)
          (mul_nonneg (div_nonneg (by linarith [hm1 N hN]) (Nat.cast_nonneg N)) (Real.rpow_nonneg (Nat.cast_nonneg N) _))
      exact mul_nonneg h0 (hsinv0 N)
    · filter_upwards [eventually_ge_atTop 1] with N hN
      rw [hexterior_val N hN]
      have h0 : 0 ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) + m N / N * (N : ℝ) ^ (-(1 / 3 : ℝ)) :=
        add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _)
          (mul_nonneg (div_nonneg (by linarith [hm1 N hN]) (Nat.cast_nonneg N)) (Real.rpow_nonneg (Nat.cast_nonneg N) _))
      exact mul_le_of_le_one_right h0 (hsinv N hN)

/-- The cluster bound at `ε N = N⁻¹`: a `ClusterScales` instance with the `X/p → 0` condition gives the claim. -/
theorem aq_main (θ : ℕ) (hθ : θ = 1 ∨ θ = 2) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (ζ : ℝ → ℝ)
    (hζ : Cutoff ζ) (T : ℝ) (hT : 0 < T) (f : ℝ → Phase → ℝ) (hf : LaunchDensity (f 0))
    (hpos : ∀ t ∈ Icc 0 T, ∀ z, 0 < f t z) (hL : LabelBounds θ T f)
    (p m : ℕ → ℝ) (hs : ClusterScales θ p (fun N : ℕ => (N : ℝ)⁻¹) m (fun N : ℕ => (N : ℝ) ^ (-(2 / 3 : ℝ))))
    (hX : Tendsto (fun N : ℕ => (2 + 2 * m N * Real.log N) / p N) atTop (𝓝 0)) (A : ℝ) (hA : 0 < A) :
    ∃ t : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < t N) ∧ Tendsto t atTop (𝓝 0) ∧
      ∀ κ : ℝ, 0 < κ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        LikelihoodTail N (barrierForce σ ζ (N : ℝ)⁻¹) f (t N) (A * p N) (Real.exp (-(κ * p N))) := by
  obtain ⟨c₀, B, Cc, N₀, hc₀, hB1, hCc, hmain⟩ := cluster_tail_of θ hθ σ hσ hσ' ζ hζ T hT f hf hpos hL
    p (fun N : ℕ => (N : ℝ)⁻¹) m (fun N : ℕ => (N : ℝ) ^ (-(2 / 3 : ℝ))) hs A hA
    (tb_flow σ hσ hσ' ζ hζ (fun N : ℕ => (N : ℝ)⁻¹) (fun N => inv_nonneg.2 (Nat.cast_nonneg N)))
    (cluster_event_probability (f 0) hf)
  have hεpos : ∀ N : ℕ, 1 ≤ N → 0 < (N : ℝ)⁻¹ := fun N hN => hs.eps_pos N hN
  have hk1 : ∀ N : ℕ, 1 ≤ N → 1 ≤ halfSize B m N := fun N hN =>
    (ct_halfSize_bounds B m N hB1 (hs.mu_one N hN)).2.2
  have hepsS := ct_eps_over_Smu hs.drift hs.R_pos hs.R_le hεpos
  have hτ0 : Tendsto (fun N : ℕ => clusterTime c₀ B m (fun N : ℕ => (N : ℝ)⁻¹) N) atTop (𝓝 0) :=
    ct_tau_tendsto c₀ B m (fun N : ℕ => (N : ℝ)⁻¹) hc₀.le hB1 hεpos hs.mu_one hepsS
  have htpos : ∀ N : ℕ, 1 ≤ N → 0 < clusterTime c₀ B m (fun N : ℕ => (N : ℝ)⁻¹) N := by
    intro N hN
    have hk' : (0 : ℝ) < halfSize B m N := by exact_mod_cast (show 0 < halfSize B m N by have := hk1 N hN; omega)
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    unfold clusterTime
    apply div_pos (mul_pos hc₀ (hεpos N hN))
    apply Real.sqrt_pos.2
    exact div_pos (div_pos (mul_pos two_pos hk') hN0) (hεpos N hN)
  refine ⟨fun N => clusterTime c₀ B m (fun N : ℕ => (N : ℝ)⁻¹) N, htpos, hτ0, fun κ hκ => ?_⟩
  have hCpos : 0 < Cc := hCc
  have hev : ∀ᶠ N : ℕ in atTop, (2 + 2 * m N * Real.log N) / p N < κ / Cc :=
    hX.eventually (gt_mem_nhds (div_pos hκ hCpos))
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max N₀ (max N₁ 1), fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1' : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN1 : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hm := hmain N hN0
  have hp0 : 0 < p N := hs.p_pos N
  have h1 : 2 + 2 * m N * Real.log N < κ / Cc * p N := (div_lt_iff₀ hp0).1 (hN₁ N hN1')
  have h2 : Cc * (2 + 2 * m N * Real.log N) ≤ κ * p N := by
    have := mul_le_mul_of_nonneg_left h1.le hCpos.le
    rwa [show Cc * (κ / Cc * p N) = κ * p N by field_simp] at this
  have habs : |Real.log (N : ℝ)⁻¹| = Real.log N := by
    rw [Real.log_inv, abs_neg, abs_of_nonneg (Real.log_natCast_nonneg N)]
  refine cm_likelihood_mono N _ f _ _ _ _ hm (Real.exp_le_exp.2 ?_)
  rw [habs, aq_R hN1]
  have hE2 : Cc * (1 + m N * (Real.log N + Real.log N) + 1) = Cc * (2 + 2 * m N * Real.log N) := by ring
  linarith [h2, hE2]

/-- The chaos instance: `θ = 1`, `m = max 1 (p^{2/3})`, from `log³N/p → 0`. -/
theorem aq_chaos_inst (p : ℕ → ℝ) (hp : ∀ N, 0 < p N)
    (hlog : Tendsto (fun N : ℕ => Real.log N ^ 3 / p N) atTop (𝓝 0))
    (hpN : Tendsto (fun N : ℕ => p N / N) atTop (𝓝 0)) :
    ∃ m : ℕ → ℝ, ClusterScales 1 p (fun N : ℕ => (N : ℝ)⁻¹) m (fun N : ℕ => (N : ℝ) ^ (-(2 / 3 : ℝ))) ∧
      Tendsto (fun N : ℕ => (2 + 2 * m N * Real.log N) / p N) atTop (𝓝 0) := by
  have hpinf := aq_pinf p hp 3 (by norm_num) hlog
  have hr : (0 : ℝ) < 2 / 3 := by norm_num
  have hpr_inf : Tendsto (fun N : ℕ => p N ^ (2 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop hr).comp hpinf
  have hmtop : Tendsto (fun N : ℕ => max 1 (p N ^ (2 / 3 : ℝ))) atTop atTop :=
    tendsto_atTop_mono (fun N => le_max_right _ _) hpr_inf
  have hm1 : ∀ N : ℕ, 1 ≤ N → 1 ≤ max 1 (p N ^ (2 / 3 : ℝ)) := fun N _ => le_max_left _ _
  have hmle : ∀ N : ℕ, 1 ≤ N → max 1 (p N ^ (2 / 3 : ℝ)) ≤ 1 + p N ^ (2 / 3 : ℝ) := fun N _ =>
    max_le (by linarith [Real.rpow_nonneg (hp N).le (2 / 3 : ℝ)])
      (by linarith [Real.rpow_nonneg (hp N).le (2 / 3 : ℝ)])
  have hmN := aq_mN p (fun N : ℕ => max 1 (p N ^ (2 / 3 : ℝ))) (2 / 3) hr (by norm_num) hp hm1 hmle hpN
  have hgain : ∀ N : ℕ, 1 ≤ N → p N ≤ max 1 (p N ^ (2 / 3 : ℝ)) * Real.sqrt (max 1 (p N ^ (2 / 3 : ℝ))) ^ 1 :=
    fun N _ => by
      rw [pow_one]
      exact aq_gain1 (p N) _ (hp N) (le_max_right _ _) (le_trans zero_le_one (le_max_left _ _))
  have hcost0 : Tendsto (fun N : ℕ => (Real.log N ^ 2) ^ (1 - 1) / p N) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hpinf
  exact ⟨fun N : ℕ => max 1 (p N ^ (2 / 3 : ℝ)), aq_scales 1 p _ hp hm1 hmtop hmN hgain hcost0,
    aq_gfun p hp 3 (by norm_num) (2 / 3) (by norm_num) hlog⟩

/-- The thermal instance: `θ = 2`, `m = max 1 (√p)`, from `log²N/p → 0`. -/
theorem aq_thermal_inst (p : ℕ → ℝ) (hp : ∀ N, 0 < p N)
    (hlog : Tendsto (fun N : ℕ => Real.log N ^ 2 / p N) atTop (𝓝 0))
    (hpN : Tendsto (fun N : ℕ => p N / N) atTop (𝓝 0)) :
    ∃ m : ℕ → ℝ, ClusterScales 2 p (fun N : ℕ => (N : ℝ)⁻¹) m (fun N : ℕ => (N : ℝ) ^ (-(2 / 3 : ℝ))) ∧
      Tendsto (fun N : ℕ => (2 + 2 * m N * Real.log N) / p N) atTop (𝓝 0) := by
  have hpinf := aq_pinf p hp 2 (by norm_num) hlog
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hpr_inf : Tendsto (fun N : ℕ => p N ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop hr).comp hpinf
  have hmtop : Tendsto (fun N : ℕ => max 1 (p N ^ (1 / 2 : ℝ))) atTop atTop :=
    tendsto_atTop_mono (fun N => le_max_right _ _) hpr_inf
  have hm1 : ∀ N : ℕ, 1 ≤ N → 1 ≤ max 1 (p N ^ (1 / 2 : ℝ)) := fun N _ => le_max_left _ _
  have hmle : ∀ N : ℕ, 1 ≤ N → max 1 (p N ^ (1 / 2 : ℝ)) ≤ 1 + p N ^ (1 / 2 : ℝ) := fun N _ =>
    max_le (by linarith [Real.rpow_nonneg (hp N).le (1 / 2 : ℝ)])
      (by linarith [Real.rpow_nonneg (hp N).le (1 / 2 : ℝ)])
  have hmN := aq_mN p (fun N : ℕ => max 1 (p N ^ (1 / 2 : ℝ))) (1 / 2) hr (by norm_num) hp hm1 hmle hpN
  have hgain : ∀ N : ℕ, 1 ≤ N → p N ≤ max 1 (p N ^ (1 / 2 : ℝ)) * Real.sqrt (max 1 (p N ^ (1 / 2 : ℝ))) ^ 2 :=
    fun N _ => aq_gain2 (p N) _ (hp N) (le_max_right _ _) (le_trans zero_le_one (le_max_left _ _))
  have hcost0 : Tendsto (fun N : ℕ => (Real.log N ^ 2) ^ (2 - 1) / p N) atTop (𝓝 0) := by
    simpa using hlog
  exact ⟨fun N : ℕ => max 1 (p N ^ (1 / 2 : ℝ)), aq_scales 2 p _ hp hm1 hmtop hmN hgain hcost0,
    aq_gfun p hp 2 (by norm_num) (1 / 2) (by norm_num) hlog⟩

theorem tail_barrier_at_q_of (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (p : ℕ → ℝ)
    (hp : ∀ N, 0 < p N) (hlog : Tendsto (fun N : ℕ => Real.log N ^ 3 / p N) atTop (𝓝 0))
    (hpN : Tendsto (fun N : ℕ => p N / N) atTop (𝓝 0))
    (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f) (A : ℝ) (hA : 0 < A) :
    ∃ t : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < t N) ∧ Tendsto t atTop (𝓝 0) ∧
      ∀ κ : ℝ, 0 < κ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        LikelihoodTail N (barrierForce σ ζ (N : ℝ)⁻¹) f (t N) (A * p N) (Real.exp (-(κ * p N))) := by
  obtain ⟨m, hs, hX⟩ := aq_chaos_inst p hp hlog hpN
  exact aq_main 1 (Or.inl rfl) σ hσ hσ' ζ hζ T hf.T_pos f (launch_of_chaos hf) (tb_hpos_c hf)
    (labelBounds_chaos hf) p m hs hX A hA

theorem gaussian_barrier_at_q_of (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (p : ℕ → ℝ)
    (hp : ∀ N, 0 < p N) (hlog : Tendsto (fun N : ℕ => Real.log N ^ 2 / p N) atTop (𝓝 0))
    (hpN : Tendsto (fun N : ℕ => p N / N) atTop (𝓝 0)) (γ : ℝ) (hγ : 0 < γ)
    (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ) (hf : ThermalData γ T pad C₀ c₀ f) (A : ℝ) (hA : 0 < A) :
    ∃ t : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < t N) ∧ Tendsto t atTop (𝓝 0) ∧
      ∀ κ : ℝ, 0 < κ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        LikelihoodTail N (barrierForce σ ζ (N : ℝ)⁻¹) f (t N) (A * p N) (Real.exp (-(κ * p N))) := by
  obtain ⟨m, hs, hX⟩ := aq_thermal_inst p hp hlog hpN
  exact aq_main 2 (Or.inr rfl) σ hσ hσ' ζ hζ T hf.T_pos f (launch_of_thermal hf) (tb_hpos_t hf)
    (labelBounds_thermal hγ hf) p m hs hX A hA

end ChaosF.BarrierProofs
