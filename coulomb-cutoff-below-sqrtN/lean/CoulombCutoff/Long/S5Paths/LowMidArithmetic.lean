module

public import CoulombCutoff.Long.S1Intro.Defs
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Pure arithmetic of the descending dyadic speed bins in rev3 §5.2.
This module does not require the probabilistic or characteristic estimates. -/

@[expose] public section

namespace CoulombCutoff

private theorem lowMid_etaScale_eq (β : ℝ) {N : ℕ} (hN : 0 < N) :
    etaScale β N = lScale N ^ (-(21 * (1 - β))) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold etaScale cutoffScale lScale
  have h1 : (N : ℝ) * (N : ℝ) ^ (-β) = (N : ℝ) ^ (1 + -β) := by
    rw [Real.rpow_add hN', Real.rpow_one]
  rw [h1, ← Real.rpow_mul hN'.le, ← Real.rpow_mul hN'.le]
  congr 1; ring

private theorem lowMid_one_lt_lScale {N : ℕ} (hN : 2 ≤ N) : 1 < lScale N := by
  unfold lScale
  exact Real.one_lt_rpow (by exact_mod_cast (show 1 < N by omega)) (by norm_num)

/-- Sum of the descending dyadic speed bins, with the last bin still above the
lower cutoff. Empty ranges need no separate assumption on the order of the cutoffs. -/
theorem lowMid_descending_budget {η A B a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∑ k ∈ Finset.range ⌈Real.logb 2 (b/a)⌉₊,
      (η^2 / (b / (2 : ℝ)^k)) * (A * (b / (2 : ℝ)^k)^4 + B)) ≤
      2 * A * η^2 * b^3 + 2 * B * η^2 / a := by
  let t := Real.logb 2 (b/a)
  let n := ⌈t⌉₊
  let w (k : ℕ) := b / (2 : ℝ)^k
  change (∑ k ∈ Finset.range n, (η^2 / w k) * (A * w k^4 + B)) ≤ _
  by_cases hn : n = 0
  · rw [hn]; simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  have ht : 0 ≤ t := by
    by_contra h
    exact hn (Nat.ceil_eq_zero.2 (not_le.1 h).le)
  have htop : (2 : ℝ)^n ≤ 2 * (b/a) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (Nat.ceil_lt_add_one ht).le
    rw [Real.rpow_natCast, Real.rpow_add (by norm_num), Real.rpow_one,
      show (2 : ℝ)^t = b/a from Real.rpow_logb (by norm_num) (by norm_num) (div_pos hb ha)] at h
    linarith
  have hw (k : ℕ) : 0 < w k := by dsimp [w]; positivity
  have h8 : (∑ k ∈ Finset.range n, (1 / 8 : ℝ)^k) ≤ 2 := by
    have hg := geom_sum_mul_neg (1 / 8 : ℝ) n
    norm_num at hg
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) n]
  have h2 : (∑ k ∈ Finset.range n, (2 : ℝ)^k) ≤ 2 * (b/a) := by
    have hg := geom_sum_mul (2 : ℝ) n
    norm_num at hg
    linarith
  have he (k : ℕ) : w k ^ 3 = b^3 * (1 / 8 : ℝ)^k := by
    unfold w
    rw [div_pow, ← pow_mul, Nat.mul_comm k 3, pow_mul]
    simp only [show (2 : ℝ)^3 = 8 by norm_num, div_eq_mul_inv, one_div, one_mul, inv_pow]
  have h3 : (∑ k ∈ Finset.range n, w k ^ 3) ≤ 2 * b^3 := by
    simp_rw [he]
    rw [← Finset.mul_sum]
    calc
      _ ≤ b^3 * 2 := mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = _ := by ring
  have hi (k : ℕ) : (w k)⁻¹ = b⁻¹ * (2 : ℝ)^k := by
    simp [w, div_eq_mul_inv, mul_comm]
  have hneg : (∑ k ∈ Finset.range n, (w k)⁻¹) ≤ 2/a := by
    simp_rw [hi]
    rw [← Finset.mul_sum]
    calc
      _ ≤ b⁻¹ * (2 * (b/a)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by field_simp [ha.ne', hb.ne'] <;> ring
  calc
    _ = ∑ k ∈ Finset.range n, (A * η^2 * w k^3 + B * η^2 * (w k)⁻¹) := by
      apply Finset.sum_congr rfl
      intro k _
      field_simp [(hw k).ne'] <;> ring
    _ = A * η^2 * (∑ k ∈ Finset.range n, w k^3) +
        B * η^2 * (∑ k ∈ Finset.range n, (w k)⁻¹) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ A * η^2 * (2 * b^3) + B * η^2 * (2/a) :=
      add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity))
        (mul_le_mul_of_nonneg_left hneg (by positivity))
    _ = _ := by ring

/-- Apply the descending grid sum to any speed cutoff satisfying the density exponent
inequality. The endpoint powers can then be checked independently in each range. -/
theorem lowMid_descending_scaled {β e d δ : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hexp : 42 - 3 * (21 * (1 - β)) - 3 * e ≤ -d) :
    let η := etaScale β N
    let L := lScale N
    ∑ k ∈ Finset.range ⌈Real.logb 2 (L ^ (-e) / (L ^ δ * η))⌉₊,
      (η^2 / (L ^ (-e) / (2 : ℝ)^k)) *
        ((N : ℝ) * η^2 * (L ^ (-e) / (2 : ℝ)^k)^4 + Real.log N) ≤
      2 * η * (L ^ (-d) + L ^ (-δ) * Real.log N) := by
  dsimp only
  let L := lScale N
  let η := etaScale β N
  let b := L ^ (-e)
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL := lowMid_one_lt_lScale hN
  have hL0 : 0 < L := by linarith
  have hη : 0 < η := by
    change 0 < etaScale β N
    rw [lowMid_etaScale_eq β (show 0 < N by omega)]
    exact Real.rpow_pos_of_pos hL0 _
  have had : 0 < L ^ δ := Real.rpow_pos_of_pos hL0 _
  have hb : 0 < b := Real.rpow_pos_of_pos hL0 _
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hcast : L ^ (42 : ℝ) = N := by
    unfold L lScale
    rw [← Real.rpow_mul hn.le, show (1 / 42 : ℝ) * 42 = 1 by norm_num, Real.rpow_one]
  have hscale : (N : ℝ) * η^3 * b^3 ≤ L ^ (-d) := by
    unfold η b
    rw [lowMid_etaScale_eq β (show 0 < N by omega), ← Real.rpow_mul_natCast hL0.le,
      ← Real.rpow_mul_natCast hL0.le, ← hcast, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    apply Real.rpow_le_rpow_of_exponent_le hL.le
    push_cast
    linarith
  refine (lowMid_descending_budget (η := η) (A := (N : ℝ) * η^2) (B := Real.log N)
    (mul_pos had hη) hb (by positivity) hlog).trans ?_
  have hd : 2 * Real.log N * η^2 / (L ^ δ * η) =
      2 * η * (L ^ (-δ) * Real.log N) := by
    rw [Real.rpow_neg hL0.le]
    field_simp [hη.ne', had.ne'] <;> ring
  rw [hd, mul_add]
  refine add_le_add ?_ le_rfl
  calc
    _ = (2 * η) * ((N : ℝ) * η^3 * b^3) := by ring
    _ ≤ (2 * η) * L ^ (-d) := mul_le_mul_of_nonneg_left hscale (by positivity)

end CoulombCutoff
