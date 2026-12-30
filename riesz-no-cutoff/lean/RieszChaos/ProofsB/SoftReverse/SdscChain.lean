module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Order.Basic

/-! # Dyadic chaining, deterministic part (prefix `sdsc_`, item (c2))

If `X` vanishes at `0`, is continuous on `[0,T]`, and `|X t| > a` at some `t ∈ [0,T]`, then some dyadic increment
`X((k+1) T/2^j) - X(k T/2^j)`, `k < 2^j`, exceeds `w j * a`, provided `w ≥ 0` and `∑ w ≤ 1`.
Telescoping along the grid points `⌊t 2^j / T⌋ T / 2^j` gives at most one increment per level. -/

@[expose] public section

open Set Filter Topology

namespace RieszChaos.ProofsB

/-- The integer index of the level-`j` grid point below `t`. -/
noncomputable def sdsc_G (t T : ℝ) (j : ℕ) : ℕ := ⌊t * 2 ^ j / T⌋₊

/-- The index of the level-`j` predecessor (`0` at level `0`). -/
noncomputable def sdsc_Gp (t T : ℝ) (j : ℕ) : ℕ := if j = 0 then 0 else sdsc_G t T (j - 1)

lemma sdsc_G_le (t T : ℝ) (hT : 0 < T) (ht : t ≤ T) (ht0 : 0 ≤ t) (j : ℕ) :
    (sdsc_G t T j : ℝ) ≤ 2 ^ j := by
  unfold sdsc_G
  have h1 : t * 2 ^ j / T ≤ 2 ^ j := by
    rw [div_le_iff₀ hT]
    have : (0 : ℝ) ≤ 2 ^ j := by positivity
    nlinarith
  exact (Nat.floor_le (div_nonneg (mul_nonneg ht0 (by positivity)) hT.le)).trans h1

lemma sdsc_G_bracket (t T : ℝ) (hT : 0 < T) (ht0 : 0 ≤ t) (j : ℕ) :
    (sdsc_G t T j : ℝ) * (T / 2 ^ j) ≤ t ∧ t < ((sdsc_G t T j : ℝ) + 1) * (T / 2 ^ j) := by
  unfold sdsc_G
  have hx : 0 ≤ t * 2 ^ j / T := div_nonneg (mul_nonneg ht0 (by positivity)) hT.le
  have e : (t * 2 ^ j / T) * (T / 2 ^ j) = t := by
    field_simp [hT.ne']
  have hΔ : 0 < T / 2 ^ j := by positivity
  constructor
  · calc (⌊t * 2 ^ j / T⌋₊ : ℝ) * (T / 2 ^ j) ≤ (t * 2 ^ j / T) * (T / 2 ^ j) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le hx) hΔ.le
      _ = t := e
  · calc t = (t * 2 ^ j / T) * (T / 2 ^ j) := e.symm
      _ < ((⌊t * 2 ^ j / T⌋₊ : ℝ) + 1) * (T / 2 ^ j) :=
          mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hΔ

lemma sdsc_G_step (t T : ℝ) (hT : 0 < T) (ht0 : 0 ≤ t) (j : ℕ) :
    sdsc_G t T (j + 1) = 2 * sdsc_G t T j ∨ sdsc_G t T (j + 1) = 2 * sdsc_G t T j + 1 := by
  unfold sdsc_G
  have e : t * 2 ^ (j + 1) / T = 2 * (t * 2 ^ j / T) := by
    rw [pow_succ]; ring
  rw [e]
  have hx0 : 0 ≤ t * 2 ^ j / T := div_nonneg (mul_nonneg ht0 (by positivity)) hT.le
  have h1 : (⌊t * 2 ^ j / T⌋₊ : ℝ) ≤ t * 2 ^ j / T := Nat.floor_le hx0
  have h2 : t * 2 ^ j / T < (⌊t * 2 ^ j / T⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo : 2 * ⌊t * 2 ^ j / T⌋₊ ≤ ⌊2 * (t * 2 ^ j / T)⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith
  have hhi : ⌊2 * (t * 2 ^ j / T)⌋₊ < 2 * ⌊t * 2 ^ j / T⌋₊ + 2 := by
    rw [Nat.floor_lt (by linarith)]
    push_cast
    linarith
  omega

lemma sdsc_G_zero (t T : ℝ) (hT : 0 < T) (ht : t ≤ T) (ht0 : 0 ≤ t) :
    sdsc_G t T 0 = 0 ∨ sdsc_G t T 0 = 1 := by
  have h := sdsc_G_le t T hT ht ht0 0
  have h' : (sdsc_G t T 0 : ℝ) ≤ 1 := by simpa using h
  have h'' : sdsc_G t T 0 ≤ 1 := by exact_mod_cast h'
  omega

/-- **Chaining (deterministic).** -/
theorem sdsc_chain (T : ℝ) (hT : 0 < T) (X : ℝ → ℝ) (hX0 : X 0 = 0) (a : ℝ) (ha : 0 < a)
    (w : ℕ → ℝ) (hw0 : ∀ j, 0 ≤ w j) (hwS : Summable w) (hwsum : ∑' j, w j ≤ 1)
    (t : ℝ) (ht : t ∈ Icc 0 T) (hcont : ContinuousWithinAt X (Icc 0 T) t) (hgt : a < |X t|) :
    ∃ j k : ℕ, k < 2 ^ j ∧
      w j * a < |X ((k + 1 : ℝ) * (T / 2 ^ j)) - X ((k : ℝ) * (T / 2 ^ j))| := by
  by_contra hcon
  push Not at hcon
  obtain ⟨ht0, htT⟩ := ht
  -- grid points `P n` (level `n`) and their predecessors `Q n = P (n-1)`, `Q 0 = 0`
  set P : ℕ → ℝ := fun n => (sdsc_G t T n : ℝ) * (T / 2 ^ n) with hPdef
  set Q : ℕ → ℝ := fun n => (sdsc_Gp t T n : ℝ) * (2 * (T / 2 ^ n)) with hQdef
  have hQP : ∀ n, Q (n + 1) = P n := by
    intro n
    have hGp : sdsc_Gp t T (n + 1) = sdsc_G t T n := by
      simp [sdsc_Gp]
    simp only [hQdef, hPdef, hGp]
    congr 1
    rw [pow_succ]
    field_simp
  have hQ0 : Q 0 = 0 := by
    have hGp0 : sdsc_Gp t T 0 = 0 := by simp [sdsc_Gp]
    simp [hQdef, hGp0]
  -- one step of the telescoping sum
  have hstep : ∀ j, |X (Q (j + 1)) - X (Q j)| ≤ w j * a := by
    intro j
    rw [hQP j]
    have hcases : sdsc_G t T j = 2 * sdsc_Gp t T j ∨ sdsc_G t T j = 2 * sdsc_Gp t T j + 1 := by
      cases j with
      | zero =>
        have hGp0 : sdsc_Gp t T 0 = 0 := by simp [sdsc_Gp]
        rw [hGp0]
        rcases sdsc_G_zero t T hT htT ht0 with h | h <;> omega
      | succ i =>
        have hGp : sdsc_Gp t T (i + 1) = sdsc_G t T i := by simp [sdsc_Gp]
        rw [hGp]
        exact sdsc_G_step t T hT ht0 i
    rcases hcases with hc | hc
    · have hPQ : P j = Q j := by
        simp only [hPdef, hQdef]
        rw [hc]
        push_cast
        ring
      rw [hPQ, sub_self, abs_zero]
      exact mul_nonneg (hw0 j) ha.le
    · have hk : 2 * sdsc_Gp t T j < 2 ^ j := by
        have h3 : (sdsc_G t T j : ℝ) ≤ 2 ^ j := sdsc_G_le t T hT htT ht0 j
        have h4 : 2 * sdsc_Gp t T j + 1 ≤ 2 ^ j := by
          have h5 : ((2 * sdsc_Gp t T j + 1 : ℕ) : ℝ) ≤ 2 ^ j := by
            rw [← hc]
            exact_mod_cast h3
          have h6 : 2 * sdsc_Gp t T j + 1 ≤ 2 ^ j := by exact_mod_cast h5
          exact h6
        omega
      have hcon' := hcon j (2 * sdsc_Gp t T j) hk
      have e1 : ((2 * sdsc_Gp t T j : ℕ) : ℝ) + 1 = (sdsc_G t T j : ℝ) := by
        rw [hc]; push_cast; ring
      have eP : P j = (((2 * sdsc_Gp t T j : ℕ) : ℝ) + 1) * (T / 2 ^ j) := by
        simp only [hPdef]
        rw [e1]
      have eQ : Q j = ((2 * sdsc_Gp t T j : ℕ) : ℝ) * (T / 2 ^ j) := by
        simp only [hQdef]
        push_cast
        ring
      rw [eP, eQ]
      exact hcon'
  -- telescoping: `X (Q (n+1))` is the sum of the steps
  have htel : ∀ n, X (Q (n + 1)) = ∑ j ∈ Finset.range (n + 1), (X (Q (j + 1)) - X (Q j)) := by
    intro n
    have := Finset.sum_range_sub (fun j => X (Q j)) (n + 1)
    rw [this, hQ0, hX0, sub_zero]
  have hbound : ∀ n, |X (P n)| ≤ a := by
    intro n
    rw [← hQP n, htel n]
    calc |∑ j ∈ Finset.range (n + 1), (X (Q (j + 1)) - X (Q j))|
        ≤ ∑ j ∈ Finset.range (n + 1), |X (Q (j + 1)) - X (Q j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (n + 1), w j * a := Finset.sum_le_sum fun j _ => hstep j
      _ = (∑ j ∈ Finset.range (n + 1), w j) * a := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑' j, w j) * a :=
          mul_le_mul_of_nonneg_right (Summable.sum_le_tsum (Finset.range (n + 1)) (fun j _ => hw0 j) hwS) ha.le
      _ ≤ 1 * a := mul_le_mul_of_nonneg_right hwsum ha.le
      _ = a := one_mul a
  -- the grid points converge to `t` inside `[0,T]`
  have hΔ : Tendsto (fun n : ℕ => T / 2 ^ n) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul T
    rw [mul_zero] at h1
    refine h1.congr (fun n => ?_)
    rw [one_div_pow]
    ring
  have hlow : Tendsto (fun n : ℕ => t - T / 2 ^ n) atTop (𝓝 t) := by
    have := (tendsto_const_nhds (x := t)).sub hΔ
    simpa using this
  have hPt : Tendsto P atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_) (fun n => ?_)
    · have := (sdsc_G_bracket t T hT ht0 n).2
      show t - T / 2 ^ n ≤ (sdsc_G t T n : ℝ) * (T / 2 ^ n)
      linarith
    · exact (sdsc_G_bracket t T hT ht0 n).1
  have hPmem : ∀ n, P n ∈ Icc 0 T := by
    intro n
    have h1 := (sdsc_G_bracket t T hT ht0 n).1
    have h2 : (0 : ℝ) ≤ (sdsc_G t T n : ℝ) * (T / 2 ^ n) := by positivity
    exact ⟨h2, h1.trans htT⟩
  have hPW : Tendsto P atTop (𝓝[Icc 0 T] t) :=
    tendsto_nhdsWithin_iff.2 ⟨hPt, Eventually.of_forall hPmem⟩
  have hXt : Tendsto (fun n => X (P n)) atTop (𝓝 (X t)) := hcont.tendsto.comp hPW
  have hopen : IsOpen {y : ℝ | a < |y|} := isOpen_lt continuous_const continuous_abs
  obtain ⟨n, hn⟩ := (hXt.eventually (hopen.mem_nhds hgt)).exists
  have hle := hbound n
  have hn' : a < |X (P n)| := hn
  exact absurd hle (not_le.mpr hn')

end RieszChaos.ProofsB
