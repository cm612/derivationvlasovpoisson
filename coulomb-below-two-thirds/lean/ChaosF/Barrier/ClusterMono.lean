module

public import ChaosF.MathlibImports
public import ChaosF.Barrier.Defs
public import ChaosF.Barrier.Force

/-! # Section 13, helpers for `tail_barrier_of` / `gaussian_barrier_of`: monotonicity of `LikelihoodTail` in the bound,
a power-limit tool, and the closed form of the cluster time `clusterTime c₀ B μ ε` for `μ N = N^b`, `ε N = N^{-β}`.

Namespace `ChaosF.BarrierProofs`, helpers prefixed `cm_`. -/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter Topology
open ChaosF

/-- Decreasing the bound `b` weakens `LikelihoodTail`. -/
theorem cm_likelihood_mono (N : ℕ) (K : Pos → Pos) (f : ℝ → Phase → ℝ) (t a b b' : ℝ)
    (h : LikelihoodTail N K f t a b) (hb : b' ≤ b) : LikelihoodTail N K f t a b' := by
  obtain ⟨S, hS, hsub, hmass⟩ := h
  exact ⟨S, hS, hsub, (ENNReal.ofReal_le_ofReal hb).trans hmass⟩

/-- `N^x (log N)^k → 0` for `x < 0`. -/
theorem cm_rpow_log_tendsto (x : ℝ) (hx : x < 0) (k : ℕ) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ x * Real.log N ^ k) atTop (𝓝 0) := by
  have hlo := (isLittleO_log_rpow_rpow_atTop (s := -x) (k : ℝ) (by linarith)).tendsto_div_nhds_zero
  have h := hlo.comp tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  simp only [Function.comp_def, Real.rpow_natCast]
  rw [show (N : ℝ) ^ x = ((N : ℝ) ^ (-x))⁻¹ by rw [← Real.rpow_neg hN0.le, neg_neg]]
  ring

/-- Real version of `1 ≤ ⌈B N^b⌉₊` for `B > 0`, `N ≥ 1`. -/
theorem cm_ceil_one (B b : ℝ) (N : ℕ) (hB : 0 < B) (hN : 1 ≤ N) :
    (1 : ℝ) ≤ ((⌈B * (N : ℝ) ^ b⌉₊ : ℕ) : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have : 1 ≤ ⌈B * (N : ℝ) ^ b⌉₊ := Nat.one_le_ceil_iff.2 (mul_pos hB (Real.rpow_pos_of_pos hN0 b))
  exact_mod_cast this

/-- Closed form of the cluster time for the power scales: `t_N = c₀ N^{(1-3β)/2} / √(2⌈B N^b⌉)` for `N ≥ 1`. -/
theorem cm_clusterTime_eq (c₀ B β b : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    clusterTime c₀ B (fun N : ℕ => (N : ℝ) ^ b) (coreRadius β) N
      = c₀ * (N : ℝ) ^ ((1 - 3 * β) / 2) / Real.sqrt (2 * ((⌈B * (N : ℝ) ^ b⌉₊ : ℕ) : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold clusterTime halfSize coreRadius
  dsimp only
  set m : ℝ := ((⌈B * (N : ℝ) ^ b⌉₊ : ℕ) : ℝ) with hm
  have hm0 : 0 ≤ 2 * m := by positivity
  have h1 : 2 * m / (N : ℝ) / (N : ℝ) ^ (-β) = 2 * m * (N : ℝ) ^ (β - 1) := by
    rw [Real.rpow_sub_one hN0.ne', Real.rpow_neg hN0.le]
    field_simp
  have h2 : Real.sqrt (2 * m / (N : ℝ) / (N : ℝ) ^ (-β))
      = Real.sqrt (2 * m) * (N : ℝ) ^ ((β - 1) / 2) := by
    rw [h1, Real.sqrt_mul hm0, Real.sqrt_eq_rpow ((N : ℝ) ^ (β - 1)), ← Real.rpow_mul hN0.le,
      show (β - 1) * (1 / 2) = (β - 1) / 2 by ring]
  rw [h2, show c₀ * (N : ℝ) ^ (-β) / (Real.sqrt (2 * m) * (N : ℝ) ^ ((β - 1) / 2))
      = c₀ * ((N : ℝ) ^ (-β) / (N : ℝ) ^ ((β - 1) / 2)) / Real.sqrt (2 * m) by ring]
  rw [show (N : ℝ) ^ (-β) / (N : ℝ) ^ ((β - 1) / 2) = (N : ℝ) ^ ((1 - 3 * β) / 2) by
    rw [← Real.rpow_sub hN0]; congr 1; ring]

/-- The cluster time is strictly decreasing on `[1, ∞)` (numerator strictly decreasing, denominator non-decreasing). -/
theorem cm_time_strictAnti (c₀ B β b : ℝ) (hc₀ : 0 < c₀) (hB : 0 < B) (hb : 0 ≤ b) (hβ : 1 / 2 ≤ β) :
    StrictAntiOn (fun N : ℕ => clusterTime c₀ B (fun N : ℕ => (N : ℝ) ^ b) (coreRadius β) N) (Ici 1) := by
  intro x hx y hy hxy
  have hx1 : 1 ≤ x := Set.mem_Ici.1 hx
  have hy1 : 1 ≤ y := Set.mem_Ici.1 hy
  have hxy' : (x : ℝ) < y := by exact_mod_cast hxy
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have he : (1 - 3 * β) / 2 < 0 := by linarith
  have hnum : c₀ * (y : ℝ) ^ ((1 - 3 * β) / 2) < c₀ * (x : ℝ) ^ ((1 - 3 * β) / 2) :=
    mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hx0 hxy' he) hc₀
  have hceil : ((⌈B * (x : ℝ) ^ b⌉₊ : ℕ) : ℝ) ≤ ((⌈B * (y : ℝ) ^ b⌉₊ : ℕ) : ℝ) := by
    apply Nat.cast_le.2
    apply Nat.ceil_mono
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx0.le hxy'.le hb) hB.le
  have hden : Real.sqrt (2 * ((⌈B * (x : ℝ) ^ b⌉₊ : ℕ) : ℝ))
      ≤ Real.sqrt (2 * ((⌈B * (y : ℝ) ^ b⌉₊ : ℕ) : ℝ)) :=
    Real.sqrt_le_sqrt (by linarith)
  have hxpos : 0 < Real.sqrt (2 * ((⌈B * (x : ℝ) ^ b⌉₊ : ℕ) : ℝ)) :=
    Real.sqrt_pos.2 (by linarith [cm_ceil_one B b x hB hx1])
  show clusterTime c₀ B (fun N : ℕ => (N : ℝ) ^ b) (coreRadius β) y
    < clusterTime c₀ B (fun N : ℕ => (N : ℝ) ^ b) (coreRadius β) x
  rw [cm_clusterTime_eq c₀ B β b y hy1, cm_clusterTime_eq c₀ B β b x hx1]
  have hyy : 0 ≤ c₀ * (y : ℝ) ^ ((1 - 3 * β) / 2) := by
    have : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
    positivity
  calc c₀ * (y : ℝ) ^ ((1 - 3 * β) / 2) / Real.sqrt (2 * ((⌈B * (y : ℝ) ^ b⌉₊ : ℕ) : ℝ))
      ≤ c₀ * (y : ℝ) ^ ((1 - 3 * β) / 2) / Real.sqrt (2 * ((⌈B * (x : ℝ) ^ b⌉₊ : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left hyy hxpos hden
    _ < c₀ * (x : ℝ) ^ ((1 - 3 * β) / 2) / Real.sqrt (2 * ((⌈B * (x : ℝ) ^ b⌉₊ : ℕ) : ℝ)) :=
        div_lt_div_of_pos_right hnum hxpos

/-- `TimesToZero` for the cluster time of the power scales. -/
theorem cm_time_timesToZero (c₀ B β b : ℝ) (hc₀ : 0 < c₀) (hB : 0 < B) (hb : 0 ≤ b) (hβ : 1 / 2 ≤ β) :
    TimesToZero (fun N : ℕ => clusterTime c₀ B (fun N : ℕ => (N : ℝ) ^ b) (coreRadius β) N) := by
  refine ⟨?_, cm_time_strictAnti c₀ B β b hc₀ hB hb hβ, ?_⟩
  · intro N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    show 0 < clusterTime c₀ B (fun N : ℕ => (N : ℝ) ^ b) (coreRadius β) N
    rw [cm_clusterTime_eq c₀ B β b N hN]
    exact div_pos (mul_pos hc₀ (Real.rpow_pos_of_pos hN0 _))
      (Real.sqrt_pos.2 (by linarith [cm_ceil_one B b N hB hN]))
  · have hup := (cm_rpow_log_tendsto ((1 - 3 * β) / 2) (by linarith) 0).const_mul c₀
    simp only [pow_zero, mul_one, mul_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      show 0 ≤ clusterTime c₀ B (fun N : ℕ => (N : ℝ) ^ b) (coreRadius β) N
      rw [cm_clusterTime_eq c₀ B β b N hN]
      exact div_nonneg (mul_nonneg hc₀.le (Real.rpow_nonneg hN0.le _)) (Real.sqrt_nonneg _)
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      show clusterTime c₀ B (fun N : ℕ => (N : ℝ) ^ b) (coreRadius β) N ≤ c₀ * (N : ℝ) ^ ((1 - 3 * β) / 2)
      rw [cm_clusterTime_eq c₀ B β b N hN]
      have hs1 : (1 : ℝ) ≤ Real.sqrt (2 * ((⌈B * (N : ℝ) ^ b⌉₊ : ℕ) : ℝ)) := by
        rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
        exact Real.sqrt_le_sqrt (by linarith [cm_ceil_one B b N hB hN])
      exact div_le_self (mul_nonneg hc₀.le (Real.rpow_nonneg hN0.le _)) hs1

end ChaosF.BarrierProofs
