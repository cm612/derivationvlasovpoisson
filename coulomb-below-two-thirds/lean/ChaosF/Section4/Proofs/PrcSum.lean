module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Part F, Section 4: summation over dyadic levels (`S:prices`, P3)

Deterministic finite combinatorics.  A weight `X ≥ 0` on a finite family `𝒮` of `k`-tuples of
labels, with `X ≤ cap`, is summed over the dyadic levels `x_j = cap 2^{-j}`.  If every label lies in
at most `Λ` tuples of `𝒮`, and for each level `j < J` the tuples with `X > x_{j+1}` are met by a
label set `O_j` of size at most `B_j`, then `∑ X ≤ ∑_{j<J} x_j Λ B_j + card 𝒮 · x_J`. -/

@[expose] public section

namespace ChaosF.Proofs

open Finset

/-- The dyadic level `x_j = cap 2^{-j}`. -/
noncomputable def prcLevel (cap : ℝ) (j : ℕ) : ℝ := cap * (1 / 2 : ℝ) ^ j

lemma prc_level_nonneg {cap : ℝ} (hcap : 0 ≤ cap) (j : ℕ) : 0 ≤ prcLevel cap j := by
  unfold prcLevel
  exact mul_nonneg hcap (pow_nonneg (by norm_num) j)

/-- Pointwise domination: a value `x ≤ cap` is at most `x_J` plus the dyadic levels `x_j` of the
indices `j < J` with `x > x_{j+1}`. -/
lemma prc_dyadic_dom {cap : ℝ} (hcap : 0 ≤ cap) (x : ℝ) (hx : x ≤ cap) (J : ℕ) :
    x ≤ prcLevel cap J + ∑ j ∈ range J,
      prcLevel cap j * (if prcLevel cap (j + 1) < x then 1 else 0) := by
  induction J with
  | zero => simpa [prcLevel] using hx
  | succ J ih =>
    rw [sum_range_succ]
    have hL : 0 ≤ prcLevel cap (J + 1) := prc_level_nonneg hcap _
    have hS : 0 ≤ ∑ j ∈ range J, prcLevel cap j * (if prcLevel cap (j + 1) < x then 1 else 0) :=
      sum_nonneg fun j _ => mul_nonneg (prc_level_nonneg hcap j) (by split_ifs <;> norm_num)
    by_cases h : prcLevel cap (J + 1) < x
    · rw [if_pos h, mul_one]
      have := ih
      linarith [prc_level_nonneg hcap J, hL]
    · rw [if_neg h, mul_zero, add_zero]
      have := not_lt.1 h
      linarith

/-- **Summation over dyadic levels** (P3). -/
theorem prc_sum {k N : ℕ} (𝒮 : Finset (Fin k → Fin N)) (X : (Fin k → Fin N) → ℝ)
    (cap Λ : ℝ) (J : ℕ) (B : ℕ → ℝ)
    (hcap0 : 0 ≤ cap) (hΛ : 0 ≤ Λ)
    (hX0 : ∀ t ∈ 𝒮, 0 ≤ X t) (hX1 : ∀ t ∈ 𝒮, X t ≤ cap)
    (hdeg : ∀ i : Fin N, ((𝒮.filter fun t => ∃ l, t l = i).card : ℝ) ≤ Λ)
    (hhit : ∀ j < J, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ B j ∧
      ∀ t ∈ 𝒮, prcLevel cap (j + 1) < X t → ∃ l, t l ∈ O) :
    ∑ t ∈ 𝒮, X t ≤ ∑ j ∈ range J, prcLevel cap j * Λ * B j + (𝒮.card : ℝ) * prcLevel cap J := by
  -- the number of tuples above each level is at most `Λ B_j`
  have hcount : ∀ j < J, ((𝒮.filter fun t => prcLevel cap (j + 1) < X t).card : ℝ) ≤ Λ * B j := by
    intro j hj
    obtain ⟨O, hO, hsub⟩ := hhit j hj
    have hsub' : 𝒮.filter (fun t => prcLevel cap (j + 1) < X t) ⊆
        O.biUnion (fun i => 𝒮.filter fun t => ∃ l, t l = i) := by
      intro t ht
      rw [mem_filter] at ht
      obtain ⟨l, hl⟩ := hsub t ht.1 ht.2
      rw [mem_biUnion]
      exact ⟨t l, hl, mem_filter.2 ⟨ht.1, l, rfl⟩⟩
    have hc := (card_le_card hsub').trans card_biUnion_le
    calc ((𝒮.filter fun t => prcLevel cap (j + 1) < X t).card : ℝ)
        ≤ ((∑ i ∈ O, (𝒮.filter fun t => ∃ l, t l = i).card : ℕ) : ℝ) := by exact_mod_cast hc
      _ = ∑ i ∈ O, ((𝒮.filter fun t => ∃ l, t l = i).card : ℝ) := by rw [Nat.cast_sum]
      _ ≤ ∑ _i ∈ O, Λ := sum_le_sum fun i _ => hdeg i
      _ = (O.card : ℝ) * Λ := by simp [sum_const, nsmul_eq_mul]
      _ ≤ B j * Λ := mul_le_mul_of_nonneg_right hO hΛ
      _ = Λ * B j := mul_comm _ _
  calc ∑ t ∈ 𝒮, X t
      ≤ ∑ t ∈ 𝒮, (prcLevel cap J + ∑ j ∈ range J,
          prcLevel cap j * (if prcLevel cap (j + 1) < X t then 1 else 0)) :=
        sum_le_sum fun t ht => prc_dyadic_dom hcap0 (X t) (hX1 t ht) J
    _ = (𝒮.card : ℝ) * prcLevel cap J + ∑ j ∈ range J,
          prcLevel cap j * ((𝒮.filter fun t => prcLevel cap (j + 1) < X t).card : ℝ) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        rw [← mul_sum]
        simp [Finset.sum_boole]
    _ ≤ (𝒮.card : ℝ) * prcLevel cap J + ∑ j ∈ range J, prcLevel cap j * (Λ * B j) := by
        refine add_le_add le_rfl (sum_le_sum fun j hj => ?_)
        exact mul_le_mul_of_nonneg_left (hcount j (mem_range.1 hj)) (prc_level_nonneg hcap0 j)
    _ = ∑ j ∈ range J, prcLevel cap j * Λ * B j + (𝒮.card : ℝ) * prcLevel cap J := by
        rw [add_comm]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        ring

end ChaosF.Proofs
