module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Algebra of the pair and triple sums in the backward identity

Pure finite-sum algebra over `Fin N`: the pair-derivative contribution, written with
`a i j k` for the interaction `⟪g_{ij}, K_{ik}⟫` and `e i j` for `⟪g_{ij}, E_i⟫`, equals the
pair and triple sums of the static error with the `N = 2 + (N - 2)` splitting of the field term.
-/

@[expose] public section

open Finset

namespace RieszChaos.Proofs

/-- Cardinality of `{k ≠ i, k ≠ j}` for distinct `i, j`. -/
theorem bi_card_triple {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    ((univ : Finset (Fin N)).filter (fun k => i ≠ k ∧ j ≠ k)).card + 2 = N := by
  have hsplit : (univ : Finset (Fin N)) = (univ.filter (fun k => i ≠ k ∧ j ≠ k)) ∪ {i, j} := by
    ext k
    simp only [mem_univ, mem_union, mem_filter, mem_insert, mem_singleton, true_and, ← not_or]
    tauto
  have hdisj : Disjoint (univ.filter (fun k => i ≠ k ∧ j ≠ k)) {i, j} := by
    rw [disjoint_left]
    intro k hk hk2
    simp only [mem_filter, mem_univ, true_and] at hk
    simp only [mem_insert, mem_singleton] at hk2
    rcases hk2 with rfl | rfl
    · exact hk.1 rfl
    · exact hk.2 rfl
  have hcard := congrArg Finset.card hsplit
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hij, Finset.card_univ,
    Fintype.card_fin] at hcard
  omega

/-- **Algebraic identity (step C).** -/
theorem bi_alg {N : ℕ} (a : Fin N → Fin N → Fin N → ℝ) (e : Fin N → Fin N → ℝ) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        (if i ≠ j then ((N : ℝ)⁻¹ * ∑ k : Fin N, (if k ≠ i then a i j k else 0) - e i j)
          else 0)
      = ((N : ℝ) ^ 2)⁻¹ * ((∑ i : Fin N, ∑ j : Fin N, if i ≠ j then a i j j - 2 * e i j else 0)
        + ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (if i ≠ j ∧ i ≠ k ∧ j ≠ k then a i j k - e i j else 0)) := by
  rcases Nat.lt_or_ge N 2 with hN' | hN
  · interval_cases N <;> simp
  have hNpos : (N : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  -- the inner sum over `k ≠ i`, for `i ≠ j`, splits off `k = j`
  have hinner : ∀ i j : Fin N, i ≠ j →
      ∑ k : Fin N, (if k ≠ i then a i j k else 0)
        = a i j j + ∑ k : Fin N, (if i ≠ k ∧ j ≠ k then a i j k else 0) := by
    intro i j hij
    have h1 : ∑ k : Fin N, (if k ≠ i then a i j k else 0)
        = ∑ k : Fin N, ((if j = k then a i j k else 0)
          + (if i ≠ k ∧ j ≠ k then a i j k else 0)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hjk : j = k
      · subst hjk
        have : j ≠ i := fun h => hij h.symm
        simp [this]
      · by_cases hik : i = k
        · subst hik
          simp [hjk]
        · simp [hik, hjk, Ne.symm hik]
    rw [h1, Finset.sum_add_distrib]
    simp
  -- the pair part: rewrite the outer sum
  have hsplitN : ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        (if i ≠ j then ((N : ℝ)⁻¹ * ∑ k : Fin N, (if k ≠ i then a i j k else 0) - e i j)
          else 0))
      = (N : ℝ)⁻¹ * (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
          (if i ≠ j then a i j j + ∑ k : Fin N, (if i ≠ k ∧ j ≠ k then a i j k else 0)
            else 0)
        - (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then e i j else 0 := by
    have : ∀ i j : Fin N, (if i ≠ j then ((N : ℝ)⁻¹ * ∑ k : Fin N, (if k ≠ i then a i j k else 0)
          - e i j) else 0)
        = (N : ℝ)⁻¹ * (if i ≠ j then a i j j + ∑ k : Fin N, (if i ≠ k ∧ j ≠ k then a i j k else 0)
            else 0) - (if i ≠ j then e i j else 0) := by
      intro i j
      by_cases hij : i ≠ j
      · simp only [if_pos hij]
        rw [hinner i j hij]
      · simp [hij]
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  -- triple sum: the field term has coefficient `N - 2` over the distinct pairs
  have htriple : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      (if i ≠ j ∧ i ≠ k ∧ j ≠ k then a i j k - e i j else 0)
      = ∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then
          ∑ k : Fin N, (if i ≠ k ∧ j ≠ k then a i j k else 0) - ((N : ℝ) - 2) * e i j
          else 0) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ≠ j
    · simp only [if_pos hij]
      have hc : ∑ k : Fin N, (if i ≠ k ∧ j ≠ k then (e i j) else 0)
          = ((N : ℝ) - 2) * e i j := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard := bi_card_triple i j hij
        have : (((univ : Finset (Fin N)).filter (fun k => i ≠ k ∧ j ≠ k)).card : ℝ)
            = (N : ℝ) - 2 := by
          have : ((((univ : Finset (Fin N)).filter (fun k => i ≠ k ∧ j ≠ k)).card + 2 : ℕ) : ℝ)
              = (N : ℝ) := by exact_mod_cast hcard
          push_cast at this
          linarith
        rw [this]
      rw [← hc, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : i ≠ k ∧ j ≠ k
      · simp [h, hij]
      · simp [h]
    · simp [hij]
  rw [hsplitN, htriple]
  have pt : ∀ i j : Fin N,
      (if i ≠ j then a i j j - 2 * e i j else 0)
        + (if i ≠ j then (∑ k : Fin N, (if i ≠ k ∧ j ≠ k then a i j k else 0))
            - ((N : ℝ) - 2) * e i j else 0)
      = (if i ≠ j then a i j j + ∑ k : Fin N, (if i ≠ k ∧ j ≠ k then a i j k else 0)
          else 0) - (N : ℝ) * (if i ≠ j then e i j else 0) := by
    intro i j
    by_cases hij : i ≠ j
    · simp only [if_pos hij]; ring
    · simp [hij]
  have hR : ((N : ℝ) ^ 2)⁻¹ * ((∑ i : Fin N, ∑ j : Fin N, if i ≠ j then a i j j - 2 * e i j else 0)
        + ∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then
          ∑ k : Fin N, (if i ≠ k ∧ j ≠ k then a i j k else 0) - ((N : ℝ) - 2) * e i j
          else 0))
      = ((N : ℝ) ^ 2)⁻¹ * ((∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then a i j j + ∑ k : Fin N,
            (if i ≠ k ∧ j ≠ k then a i j k else 0) else 0))
          - (N : ℝ) * ∑ i : Fin N, ∑ j : Fin N, (if i ≠ j then e i j else 0)) := by
    congr 1
    rw [← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib]
    simp only [pt, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hR]
  have hsq : ((N : ℝ) ^ 2)⁻¹ = (N : ℝ)⁻¹ * (N : ℝ)⁻¹ := by rw [sq, mul_inv]
  rw [hsq]
  field_simp
