module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# IndG real analysis for the dyadic shell sums

* `indg_shell_pow`, `indg_geom_bound`: `Σ_{k<n} (R/2^k)^a ≤ R^a (1 - 2^{-a})⁻¹`.
* `indgSet`, `indgIdx`: the least `m` with `R/2^m ≤ N^{-g}`, and its properties
  (`R/2^m ≤ N^{-g}`, `R/2^k > N^{-g}` for `k < m`, `m ≤ 1 + 2 g log N`).
* `indg_tendsto_E`: `(1 + 2 g log N) N^{-c} + K N^{-y} → 0` as `N → ∞`.
-/

open Filter Topology Set

namespace RieszChaos.ProofsB

/-- Dyadic scaling of a power. -/
theorem indg_shell_pow (R a : ℝ) (hR : 0 ≤ R) (k : ℕ) :
    (R / 2 ^ k) ^ a = R ^ a * (1 / (2 : ℝ) ^ a) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hRk : 0 ≤ R / 2 ^ k := by positivity
    have e : R / 2 ^ (k + 1) = R / 2 ^ k * (1 / 2) := by ring
    rw [e, Real.mul_rpow hRk (by norm_num), ih, Real.div_rpow zero_le_one (by norm_num) a,
      Real.one_rpow, pow_succ]
    ring

/-- Geometric bound for the dyadic power sums. -/
theorem indg_geom_bound (a : ℝ) (ha : 0 < a) (R : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    ∑ k ∈ Finset.range n, (R / 2 ^ k) ^ a ≤ R ^ a * (1 - 1 / (2 : ℝ) ^ a)⁻¹ := by
  have h2a : 1 < (2 : ℝ) ^ a := Real.one_lt_rpow (by norm_num) ha
  have hq0 : 0 ≤ 1 / (2 : ℝ) ^ a := by positivity
  have hq1 : 1 / (2 : ℝ) ^ a < 1 := (div_lt_one (by positivity)).mpr h2a
  simp only [indg_shell_pow R a hR]
  rw [← Finset.mul_sum, Finset.range_eq_Ico]
  have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hq0 hq1
  simp only [pow_zero] at hg
  have hR' : 0 ≤ R ^ a := Real.rpow_nonneg hR a
  exact mul_le_mul_of_nonneg_left (hg.trans (le_of_eq (one_div _))) hR'

/-- The index set `{m | R/2^m ≤ N^{-g}}`. -/
def indgSet (g : ℝ) (N : ℕ) (R : ℝ) : Set ℕ := {m : ℕ | R / 2 ^ m ≤ (N : ℝ) ^ (-g)}

/-- The least index `m` with `R/2^m ≤ N^{-g}`. -/
noncomputable def indgIdx (g : ℝ) (N : ℕ) (R : ℝ) : ℕ := sInf (indgSet g N R)

theorem indg_idx_mem {g R : ℝ} {N : ℕ} (hN : 1 < N) (hR : 0 < R) :
    R / 2 ^ indgIdx g N R ≤ (N : ℝ) ^ (-g) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hpos : 0 < (N : ℝ) ^ (-g) := Real.rpow_pos_of_pos hN0 _
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (R / (N : ℝ) ^ (-g)) (one_lt_two : (1 : ℝ) < 2)
  rw [div_lt_iff₀ hpos] at hm
  have hmem : m ∈ indgSet g N R := by
    unfold indgSet
    show R / 2 ^ m ≤ (N : ℝ) ^ (-g)
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact Nat.sInf_mem ⟨m, hmem⟩

theorem indg_idx_not_le {g R : ℝ} {N : ℕ} {k : ℕ} (hk : k < indgIdx g N R) :
    (N : ℝ) ^ (-g) < R / 2 ^ k := by
  have hnot : k ∉ indgSet g N R := Nat.notMem_of_lt_sInf hk
  unfold indgSet at hnot
  exact lt_of_not_ge fun h => hnot h

theorem indg_idx_le_log {g R : ℝ} {N : ℕ} (hN : 1 < N) (hR : 0 < R) (hR1 : R ≤ 1)
    (hg : 0 < g) : (indgIdx g N R : ℝ) ≤ 1 + 2 * g * Real.log N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN.le)
  by_cases h0 : indgIdx g N R = 0
  · rw [h0]
    push_cast
    nlinarith
  · obtain ⟨m, hm⟩ : ∃ m, indgIdx g N R = m + 1 := ⟨indgIdx g N R - 1, by omega⟩
    have hlt : m < indgIdx g N R := by omega
    have h := indg_idx_not_le hlt
    rw [lt_div_iff₀ (by positivity)] at h
    have hprod : (N : ℝ) ^ (-g) * (N : ℝ) ^ g = 1 := by
      rw [← Real.rpow_add hN0]; simp
    have hPpos : 0 < (N : ℝ) ^ g := Real.rpow_pos_of_pos hN0 _
    have h2 : (2 : ℝ) ^ m < (N : ℝ) ^ g := by
      have e1 : (2 : ℝ) ^ m = (2 : ℝ) ^ m * ((N : ℝ) ^ (-g) * (N : ℝ) ^ g) := by
        rw [hprod, mul_one]
      rw [e1]
      have hlt1 : (N : ℝ) ^ (-g) * (2 : ℝ) ^ m < 1 := lt_of_lt_of_le h hR1
      calc (2 : ℝ) ^ m * ((N : ℝ) ^ (-g) * (N : ℝ) ^ g)
          = ((N : ℝ) ^ (-g) * (2 : ℝ) ^ m) * (N : ℝ) ^ g := by ring
        _ < 1 * (N : ℝ) ^ g := mul_lt_mul_of_pos_right hlt1 hPpos
        _ = (N : ℝ) ^ g := one_mul _
    have hlog := Real.log_lt_log (by positivity) h2
    rw [Real.log_pow, Real.log_rpow hN0] at hlog
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [hm]
    push_cast
    nlinarith [Real.log_two_gt_d9]

/-- Tendsto of the combined error term: `(1 + 2 g log N) N^{-c} + K N^{-y} → 0`. -/
theorem indg_tendsto_E {g c K y : ℝ} (hg : 0 ≤ g) (hc : 0 < c) (hK : 0 ≤ K) (hy : 0 < y) :
    Tendsto (fun N : ℕ => (1 + 2 * g * Real.log N) * (N : ℝ) ^ (-c) +
      K * (N : ℝ) ^ (-y)) atTop (𝓝 0) := by
  -- the logarithmic term
  have hA : Tendsto (fun N : ℕ => (N : ℝ) ^ (-c) + (4 * g / c) * (N : ℝ) ^ (-(c / 2)))
      atTop (𝓝 (0 + 0)) := by
    have h1 := (tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop
    have h2 := ((tendsto_rpow_neg_atTop (half_pos hc)).comp tendsto_natCast_atTop_atTop).const_mul
      (4 * g / c)
    simp only [mul_zero] at h2
    exact h1.add h2
  have hB : Tendsto (fun N : ℕ => K * (N : ℝ) ^ (-y)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop hy).comp tendsto_natCast_atTop_atTop).const_mul K
    simpa using h
  have hsum := hA.add hB
  rw [add_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    have hL : 0 ≤ Real.log N := Real.log_nonneg hN1
    have hpow : 0 < (N : ℝ) ^ (-c) := Real.rpow_pos_of_pos hN0 _
    have hy' : 0 ≤ K * (N : ℝ) ^ (-y) := mul_nonneg hK (Real.rpow_nonneg hN0.le _)
    have : 0 ≤ (1 + 2 * g * Real.log N) * (N : ℝ) ^ (-c) := by
      apply mul_nonneg _ hpow.le
      have : 0 ≤ g * Real.log N := mul_nonneg hg hL
      linarith
    linarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    have hL : Real.log N ≤ (N : ℝ) ^ (c / 2) / (c / 2) :=
      Real.log_le_rpow_div hN0.le (half_pos hc)
    have hsplit : (N : ℝ) ^ (-(c / 2)) = (N : ℝ) ^ (c / 2) * (N : ℝ) ^ (-c) := by
      rw [← Real.rpow_add hN0]; congr 1; ring
    have hpow : 0 ≤ (N : ℝ) ^ (-c) := Real.rpow_nonneg hN0.le _
    have hK' : K * (N : ℝ) ^ (-y) ≥ 0 := mul_nonneg hK (Real.rpow_nonneg hN0.le _)
    have hlog2 : 2 * g * Real.log N * (N : ℝ) ^ (-c) ≤
        2 * g * ((N : ℝ) ^ (c / 2) / (c / 2)) * (N : ℝ) ^ (-c) := by
      apply mul_le_mul_of_nonneg_right _ hpow
      exact mul_le_mul_of_nonneg_left hL (by linarith)
    have hcalc : 2 * g * ((N : ℝ) ^ (c / 2) / (c / 2)) * (N : ℝ) ^ (-c) =
        (4 * g / c) * (N : ℝ) ^ (-(c / 2)) := by
      rw [hsplit]; field_simp; ring
    have : (1 + 2 * g * Real.log N) * (N : ℝ) ^ (-c) =
        (N : ℝ) ^ (-c) + 2 * g * Real.log N * (N : ℝ) ^ (-c) := by ring
    rw [this]
    have := hlog2.trans hcalc.le
    linarith

end RieszChaos.ProofsB
