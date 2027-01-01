module

public import VPFPChaos.Tracking.X2.TailMoment
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# X2: deterministic dyadic chaining bounds for a path on `[0,T]`

This module contains the deterministic half of the chaining estimate for a
continuous path `M` on `[0,T]` vanishing at `0`.  For the dyadic grids
`k * T / 2^m` we bound the value at every grid point by the endpoint value
`M T` plus the sum of the maximal "odd" increments of the finer levels, with
explicit summable weights `trkX2_chainWeight n`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open MeasureTheory Set Classical
open scoped BigOperators NNReal ENNReal

/-- The dyadic grid time `k * T / 2^m`. -/
noncomputable def trkX2_dyTime (T : ℝ) (m k : ℕ) : ℝ :=
  (k : ℝ) * T / (2 : ℝ) ^ m

/-- The dyadic time at `k = 0` is zero. -/
lemma trkX2_dyTime_zero (T : ℝ) (m : ℕ) : trkX2_dyTime T m 0 = 0 := by
  simp [trkX2_dyTime]

/-- The dyadic time at `m = 0`, `k = 1` is `T`. -/
lemma trkX2_dyTime_one_zero (T : ℝ) : trkX2_dyTime T 0 1 = T := by
  simp [trkX2_dyTime]

/-- The dyadic grid time is nonnegative when `T ≥ 0`. -/
lemma trkX2_dyTime_nonneg {T : ℝ} (hT : 0 ≤ T) (m k : ℕ) : 0 ≤ trkX2_dyTime T m k := by
  unfold trkX2_dyTime
  positivity

/-- The dyadic grid time lies in `[0,T]` for `k ≤ 2^m`. -/
lemma trkX2_dyTime_le {T : ℝ} (hT : 0 ≤ T) {m k : ℕ} (hk : k ≤ 2 ^ m) :
    trkX2_dyTime T m k ≤ T := by
  unfold trkX2_dyTime
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [div_le_iff₀ hpow]
  have hk' : (k : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hk
  nlinarith [mul_le_mul_of_nonneg_left hk' hT]

/-- Doubling the level doubles the grid index. -/
lemma trkX2_dyTime_double (T : ℝ) (m k : ℕ) :
    trkX2_dyTime T (m + 1) (2 * k) = trkX2_dyTime T m k := by
  unfold trkX2_dyTime
  rw [pow_succ]
  push_cast
  field_simp

/-- Odd grid points are the midpoint of the parent interval. -/
lemma trkX2_dyTime_odd (T : ℝ) (m k : ℕ) :
    trkX2_dyTime T (m + 1) (2 * k + 1) =
      trkX2_dyTime T m k + T / (2 : ℝ) ^ (m + 1) := by
  unfold trkX2_dyTime
  rw [pow_succ]
  push_cast
  field_simp

/-- The odd increment interval has length `T / 2^(m+1)`. -/
lemma trkX2_dyTime_odd_sub (T : ℝ) (m k : ℕ) :
    trkX2_dyTime T (m + 1) (2 * k + 1) - trkX2_dyTime T (m + 1) (2 * k) =
      T / (2 : ℝ) ^ (m + 1) := by
  rw [trkX2_dyTime_odd, trkX2_dyTime_double]
  ring

/-- The chaining weight of level `n`: `sqrt (n+2) * 2^(-(n+1)/2) / 15`. -/
noncomputable def trkX2_chainWeight (n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) + 2) * (2 : ℝ) ^ (-((n : ℝ) + 1) / 2) / 15

/-- The chaining weights are nonnegative. -/
lemma trkX2_chainWeight_nonneg (n : ℕ) : 0 ≤ trkX2_chainWeight n := by
  unfold trkX2_chainWeight
  positivity

/-- The comparison weight `((n+2) * (3/4)^(n+1)) / 15`. -/
noncomputable def trkX2_chainMajor (n : ℕ) : ℝ :=
  (((n : ℝ) + 2) * ((3 : ℝ) / 4) ^ (n + 1)) / 15

/-- The chaining weight is bounded by the comparison weight. -/
lemma trkX2_chainWeight_le_major (n : ℕ) : trkX2_chainWeight n ≤ trkX2_chainMajor n := by
  unfold trkX2_chainWeight trkX2_chainMajor
  have hx1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsqrt : Real.sqrt ((n : ℝ) + 2) ≤ (n : ℝ) + 2 := by
    have hx0 : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
    have hle : Real.sqrt ((n : ℝ) + 2) ≤ Real.sqrt (((n : ℝ) + 2) ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq hx0] at hle
  have hpow : (2 : ℝ) ^ (-((n : ℝ) + 1) / 2) ≤ ((3 : ℝ) / 4) ^ (n + 1) := by
    have hbase : (2 : ℝ) ^ (-(1 : ℝ) / 2) ≤ (3 : ℝ) / 4 := by
      have hsq : Real.sqrt 2 = (2 : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow]
      have hinv : (2 : ℝ) ^ (-(1 : ℝ) / 2) = (Real.sqrt 2)⁻¹ := by
        rw [hsq, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [hinv]
      have hge : (4 : ℝ) / 3 ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
      have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      have hpos2 : (0 : ℝ) < (3 : ℝ) / 4 := by norm_num
      rw [inv_le_comm₀ hpos hpos2]
      norm_num
      exact hge
    calc (2 : ℝ) ^ (-((n : ℝ) + 1) / 2)
        = (2 : ℝ) ^ ((-(1 : ℝ) / 2) * ((n : ℝ) + 1)) := by ring_nf
      _ = ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ ((n : ℝ) + 1) := by
          rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ = ((2 : ℝ) ^ (-(1 : ℝ) / 2)) ^ (n + 1) := by
          rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast]
      _ ≤ ((3 : ℝ) / 4) ^ (n + 1) := by
          exact pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hbase (n + 1)
  have h15 : (0 : ℝ) ≤ (15 : ℝ) := by norm_num
  have hsqrt0 : 0 ≤ Real.sqrt ((n : ℝ) + 2) := Real.sqrt_nonneg _
  have hpow0 : 0 ≤ (2 : ℝ) ^ (-((n : ℝ) + 1) / 2) := Real.rpow_nonneg (by norm_num) _
  have hmul1 : Real.sqrt ((n : ℝ) + 2) * (2 : ℝ) ^ (-((n : ℝ) + 1) / 2)
      ≤ ((n : ℝ) + 2) * ((3 : ℝ) / 4) ^ (n + 1) :=
    mul_le_mul hsqrt hpow (by positivity) (by positivity)
  rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 15)]
  exact hmul1

/-- The comparison weights are summable. -/
lemma trkX2_summable_chainMajor : Summable trkX2_chainMajor := by
  have hx : ‖((3 : ℝ) / 4)‖ < 1 := by norm_num
  have hlin : Summable (fun n : ℕ => ((n : ℝ) + 2) * ((3 : ℝ) / 4) ^ n) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) * ((3 : ℝ) / 4) ^ n) :=
      (hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) hx).summable
    have h2 : Summable (fun n : ℕ => (2 : ℝ) * ((3 : ℝ) / 4) ^ n) :=
      (summable_geometric_of_norm_lt_one (R := ℝ) hx).mul_left 2
    have h3 : Summable (fun n : ℕ => (n : ℝ) * ((3 : ℝ) / 4) ^ n + 2 * ((3 : ℝ) / 4) ^ n) :=
      h1.add h2
    refine h3.congr fun n => ?_
    ring
  have h4 : Summable (fun n : ℕ => ((n : ℝ) + 2) * ((3 : ℝ) / 4) ^ (n + 1)) := by
    have h := hlin.mul_left ((3 : ℝ) / 4)
    refine h.congr fun n => ?_
    rw [pow_succ]
    ring
  exact h4.div_const 15

/-- The comparison weights sum to one. -/
lemma trkX2_tsum_chainMajor : ∑' n : ℕ, trkX2_chainMajor n = 1 := by
  have hx : ‖((3 : ℝ) / 4)‖ < 1 := by norm_num
  have h1 : Summable (fun n : ℕ => (n : ℝ) * ((3 : ℝ) / 4) ^ n) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) hx).summable
  have h0 : Summable (fun n : ℕ => ((3 : ℝ) / 4) ^ n) :=
    (summable_geometric_of_norm_lt_one (R := ℝ) hx)
  have hsumlin : ∑' n : ℕ, ((n : ℝ) + 2) * ((3 : ℝ) / 4) ^ n = 20 := by
    have hsplit : ∑' n : ℕ, ((n : ℝ) + 2) * ((3 : ℝ) / 4) ^ n =
        ∑' n : ℕ, ((n : ℝ) * ((3 : ℝ) / 4) ^ n + 2 * ((3 : ℝ) / 4) ^ n) := by
      congr 1; funext n; ring
    have h2 : Summable (fun n : ℕ => 2 * ((3 : ℝ) / 4) ^ n) := h0.mul_left 2
    rw [hsplit, Summable.tsum_add h1 h2, tsum_coe_mul_geometric_of_norm_lt_one hx,
      tsum_mul_left, tsum_geometric_of_norm_lt_one hx]
    norm_num
  have hmaj : (fun n : ℕ => trkX2_chainMajor n) =
      fun n : ℕ => (((3 : ℝ) / 4) / 15) * (((n : ℝ) + 2) * ((3 : ℝ) / 4) ^ n) := by
    funext n
    unfold trkX2_chainMajor
    rw [pow_succ]
    ring
  rw [hmaj, tsum_mul_left, hsumlin]
  norm_num

/-- The sum of all chaining weights is at most one. -/
lemma trkX2_chainWeight_sum_le : ∑' n : ℕ, trkX2_chainWeight n ≤ 1 := by
  have hsum : Summable trkX2_chainWeight := by
    refine Summable.of_nonneg_of_le (fun n => trkX2_chainWeight_nonneg n)
      (fun n => trkX2_chainWeight_le_major n) trkX2_summable_chainMajor
  calc ∑' n : ℕ, trkX2_chainWeight n
      ≤ ∑' n : ℕ, trkX2_chainMajor n :=
        hsum.tsum_le_tsum (fun n => trkX2_chainWeight_le_major n) trkX2_summable_chainMajor
    _ = 1 := trkX2_tsum_chainMajor

/-- Finite sums of the chaining weights are at most one. -/
lemma trkX2_chainWeight_finset_sum_le (m : ℕ) :
    ∑ n ∈ Finset.range m, trkX2_chainWeight n ≤ 1 := by
  have hsum : Summable trkX2_chainWeight := by
    refine Summable.of_nonneg_of_le (fun n => trkX2_chainWeight_nonneg n)
      (fun n => trkX2_chainWeight_le_major n) trkX2_summable_chainMajor
  exact (Summable.sum_le_tsum (Finset.range m)
    (fun n _ => trkX2_chainWeight_nonneg n) hsum).trans trkX2_chainWeight_sum_le

/-- The odd increment of level `n` at index `i : Fin (2^n)`. -/
noncomputable def trkX2_chainInc {Ω : Type*} (M : ℝ → Ω → ℝ) (T : ℝ) (n : ℕ)
    (i : Fin (2 ^ n)) (ω : Ω) : ℝ :=
  M (trkX2_dyTime T (n + 1) (2 * (i : ℕ) + 1)) ω -
    M (trkX2_dyTime T (n + 1) (2 * (i : ℕ))) ω

/-- The maximal absolute odd increment of level `n`. -/
noncomputable def trkX2_chainB {Ω : Type*} (M : ℝ → Ω → ℝ) (T : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Finset.univ : Finset (Fin (2 ^ n))).sup' Finset.univ_nonempty
    (fun i => |trkX2_chainInc M T n i ω|)

/-- The increment is bounded by `trkX2_chainB`. -/
lemma trkX2_abs_chainInc_le_B {Ω : Type*} (M : ℝ → Ω → ℝ) (T : ℝ) (n : ℕ)
    (i : Fin (2 ^ n)) (ω : Ω) :
    |trkX2_chainInc M T n i ω| ≤ trkX2_chainB M T n ω :=
  Finset.le_sup' (fun i => |trkX2_chainInc M T n i ω|) (Finset.mem_univ i)

/-- `trkX2_chainB` is nonnegative. -/
lemma trkX2_chainB_nonneg {Ω : Type*} (M : ℝ → Ω → ℝ) (T : ℝ) (n : ℕ)
    (ω : Ω) : 0 ≤ trkX2_chainB M T n ω := by
  have h := trkX2_abs_chainInc_le_B M T n ⟨0, by
    have : 0 < 2 ^ n := Nat.pos_of_ne_zero (by positivity)
    exact this⟩ ω
  exact (abs_nonneg _).trans h

/-- `trkX2_chainB` is attained by some index. -/
lemma trkX2_exists_eq_chainB {Ω : Type*} (M : ℝ → Ω → ℝ) (T : ℝ) (n : ℕ)
    (ω : Ω) : ∃ i : Fin (2 ^ n), trkX2_chainB M T n ω = |trkX2_chainInc M T n i ω| := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup' (Finset.univ_nonempty) (fun i => |trkX2_chainInc M T n i ω|)
  exact ⟨i, hi⟩

/-- Dyadic telescoping from either endpoint of `[0,T]`. -/
lemma trkX2_chain_telescope {Ω : Type*} (M : ℝ → Ω → ℝ) (T : ℝ) {ω : Ω}
    (h0 : M 0 ω = 0) (m k : ℕ) (hk : k ≤ 2 ^ m) :
    ∃ c : ℕ, c ≤ 1 ∧
      |M (trkX2_dyTime T m k) ω - M (trkX2_dyTime T 0 c) ω|
        ≤ ∑ n ∈ Finset.range m, trkX2_chainB M T n ω := by
  induction m generalizing k with
  | zero =>
      refine ⟨k, by omega, ?_⟩
      simp [Finset.range_zero]
  | succ m ih =>
      have hj : k / 2 ≤ 2 ^ m := by
        have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
        omega
      obtain ⟨c, hc, hbound⟩ := ih (k / 2) hj
      refine ⟨c, hc, ?_⟩
      have hpar : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 := by omega
      rcases hpar with hk2 | hk2
      · rw [hk2, trkX2_dyTime_double]
        refine hbound.trans ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ m))
          (fun n _ _ => trkX2_chainB_nonneg M T n ω)
      · rw [hk2]
        have hdy : trkX2_dyTime T (m + 1) (2 * (k / 2)) = trkX2_dyTime T m (k / 2) :=
          trkX2_dyTime_double T m (k / 2)
        have hjlt : k / 2 < 2 ^ m := by
          have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
          omega
        let i : Fin (2 ^ m) := ⟨k / 2, hjlt⟩
        have hinc : trkX2_chainInc M T m i ω =
            M (trkX2_dyTime T (m + 1) (2 * (k / 2) + 1)) ω -
              M (trkX2_dyTime T m (k / 2)) ω := by
          unfold trkX2_chainInc
          rw [hdy]
        have hsplit : M (trkX2_dyTime T (m + 1) (2 * (k / 2) + 1)) ω -
              M (trkX2_dyTime T 0 c) ω =
            (M (trkX2_dyTime T (m + 1) (2 * (k / 2) + 1)) ω -
                M (trkX2_dyTime T m (k / 2)) ω) +
              (M (trkX2_dyTime T m (k / 2)) ω - M (trkX2_dyTime T 0 c) ω) := by ring
        rw [hsplit]
        calc |(M (trkX2_dyTime T (m + 1) (2 * (k / 2) + 1)) ω -
                M (trkX2_dyTime T m (k / 2)) ω) +
              (M (trkX2_dyTime T m (k / 2)) ω - M (trkX2_dyTime T 0 c) ω)|
            ≤ |M (trkX2_dyTime T (m + 1) (2 * (k / 2) + 1)) ω -
                M (trkX2_dyTime T m (k / 2)) ω| +
              |M (trkX2_dyTime T m (k / 2)) ω - M (trkX2_dyTime T 0 c) ω| :=
              abs_add_le _ _
          _ = |trkX2_chainInc M T m i ω| +
              |M (trkX2_dyTime T m (k / 2)) ω - M (trkX2_dyTime T 0 c) ω| := by
              rw [← hinc]
          _ ≤ trkX2_chainB M T m ω +
              |M (trkX2_dyTime T m (k / 2)) ω - M (trkX2_dyTime T 0 c) ω| := by
              linarith [trkX2_abs_chainInc_le_B M T m i ω]
          _ ≤ trkX2_chainB M T m ω + ∑ n ∈ Finset.range m, trkX2_chainB M T n ω :=
              add_le_add le_rfl hbound
          _ = ∑ n ∈ Finset.range (m + 1), trkX2_chainB M T n ω := by
              rw [Finset.sum_range_succ]
              ring

/-- If all finer increments are small and the endpoint is small, every grid value is small. -/
lemma trkX2_chain_value_lt {Ω : Type*} (M : ℝ → Ω → ℝ) (T : ℝ) {ω : Ω}
    (h0 : M 0 ω = 0) {u : ℝ} (hu : 0 < u) {m k : ℕ} (hk : k ≤ 2 ^ m)
    (hsmall : ∀ n, n < m → ∀ i : Fin (2 ^ n),
      |trkX2_chainInc M T n i ω| < (u / 2) * trkX2_chainWeight n)
    (hend : |M (trkX2_dyTime T 0 1) ω| < u / 2) :
    |M (trkX2_dyTime T m k) ω| < u := by
  obtain ⟨c, hc, hbound⟩ := trkX2_chain_telescope M T h0 m k hk
  have hendc : |M (trkX2_dyTime T 0 c) ω| < u / 2 := by
    have hc01 : c = 0 ∨ c = 1 := by omega
    rcases hc01 with hc0 | hc1
    · subst hc0
      rw [trkX2_dyTime_zero, h0, abs_zero]
      exact half_pos hu
    · subst hc1
      simpa [trkX2_dyTime_one_zero] using hend
  have hsum_lt : ∑ n ∈ Finset.range m, trkX2_chainB M T n ω < u / 2 := by
    by_cases hm : m = 0
    · subst hm
      simp only [Finset.range_zero, Finset.sum_empty]
      exact half_pos hu
    · have hne : (Finset.range m).Nonempty := Finset.nonempty_range_iff.mpr hm
      have hlt : ∀ n ∈ Finset.range m,
          trkX2_chainB M T n ω < (u / 2) * trkX2_chainWeight n := by
        intro n hn
        have hnm : n < m := Finset.mem_range.mp hn
        obtain ⟨i, hi⟩ := trkX2_exists_eq_chainB M T n ω
        rw [hi]
        exact hsmall n hnm i
      have hsumlt := Finset.sum_lt_sum_of_nonempty hne hlt
      have hwsum := trkX2_chainWeight_finset_sum_le m
      have hhalf : 0 ≤ u / 2 := by linarith
      calc ∑ n ∈ Finset.range m, trkX2_chainB M T n ω
          < ∑ n ∈ Finset.range m, (u / 2) * trkX2_chainWeight n := hsumlt
        _ = (u / 2) * ∑ n ∈ Finset.range m, trkX2_chainWeight n := by
            rw [Finset.mul_sum]
        _ ≤ (u / 2) * 1 := by
            exact mul_le_mul_of_nonneg_left hwsum hhalf
        _ = u / 2 := by ring
  have htri : |M (trkX2_dyTime T m k) ω| ≤
      |M (trkX2_dyTime T m k) ω - M (trkX2_dyTime T 0 c) ω| +
        |M (trkX2_dyTime T 0 c) ω| := by
    have h1 : M (trkX2_dyTime T m k) ω =
        (M (trkX2_dyTime T m k) ω - M (trkX2_dyTime T 0 c) ω) +
          M (trkX2_dyTime T 0 c) ω := by ring
    calc |M (trkX2_dyTime T m k) ω|
        = |(M (trkX2_dyTime T m k) ω - M (trkX2_dyTime T 0 c) ω) +
            M (trkX2_dyTime T 0 c) ω| := by
          conv_lhs => rw [h1]
      _ ≤ |M (trkX2_dyTime T m k) ω - M (trkX2_dyTime T 0 c) ω| +
            |M (trkX2_dyTime T 0 c) ω| := by
          exact abs_add_le _ _
  linarith

/-- Contrapositive of `trkX2_chain_value_lt`: a large grid value forces a large endpoint or
a large odd increment at some finer level. -/
lemma trkX2_chain_det_event {Ω : Type*} (M : ℝ → Ω → ℝ) (T : ℝ) {ω : Ω}
    (h0 : M 0 ω = 0) {u : ℝ} (hu : 0 < u) {m k : ℕ} (hk : k ≤ 2 ^ m)
    (hval : u ≤ |M (trkX2_dyTime T m k) ω|) :
    u / 2 ≤ |M (trkX2_dyTime T 0 1) ω| ∨
      ∃ n, n < m ∧ ∃ i : Fin (2 ^ n),
        (u / 2) * trkX2_chainWeight n ≤ |trkX2_chainInc M T n i ω| := by
  by_contra h
  push Not at h
  obtain ⟨hend, hsmall⟩ := h
  have hsmall' : ∀ n, n < m → ∀ i : Fin (2 ^ n),
      |trkX2_chainInc M T n i ω| < (u / 2) * trkX2_chainWeight n := by
    intro n hn i
    exact hsmall n hn i
  exact not_lt.mpr hval (trkX2_chain_value_lt M T h0 hu hk hsmall' hend)

end VPFPChaos.Tracking.X2
