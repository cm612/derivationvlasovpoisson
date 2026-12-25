module
public import ChaosF.Section4.Proofs.PriceImpulseColour
public import ChaosF.Section4.Proofs.PriceColourTest

/-! # `triple_sum_test`, colour reindexing of the centred sum (helper prefix `ctrA_`) -/

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical
set_option backward.isDefEq.respectTransparency false

variable {N : ℕ}

/-- Three distinct labels: the colour weight of `(i, j, k)` is `1`. -/
theorem ctrA_count (i j k : Fin N) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    8 * ((2 : ℝ) ^ N)⁻¹ * ∑ c : Fin N → Bool, (if c j = false ∧ c i = true ∧ c k = true then (1 : ℝ) else 0) = 1 := by
  have h3 : 3 ≤ N := by
    have hi := i.isLt
    have hj := j.isLt
    have hk := k.isLt
    have a1 : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have a2 : i.val ≠ k.val := fun h => hik (Fin.ext h)
    have a3 : j.val ≠ k.val := fun h => hjk (Fin.ext h)
    omega
  have hc := price_colour_three_count N i j k hij hik hjk
  have hr : ∑ c : Fin N → Bool, (if c j = false ∧ c i = true ∧ c k = true then (1 : ℝ) else 0)
      = ∑ c : Fin N → Bool, (if c i = true ∧ c j = false ∧ c k = true then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases b1 : c i = true <;> by_cases b2 : c j = false <;> by_cases b3 : c k = true <;>
      simp [b1, b2, b3]
  rw [hr, hc]
  have hp : (2 : ℝ) ^ N = 2 ^ 3 * 2 ^ (N - 3) := by
    rw [← pow_add]; congr 1; omega
  have hpos : (0 : ℝ) < 2 ^ (N - 3) := by positivity
  rw [hp]
  field_simp
  norm_num

/-- The weight of a triple `(i, j, k)` in the colour sum. -/
theorem ctrA_term (i j k : Fin N) :
    8 * ((2 : ℝ) ^ N)⁻¹ * ∑ c : Fin N → Bool,
        (if c j = false ∧ c i = true ∧ c k = true ∧ k ≠ i then (1 : ℝ) else 0)
      = if i ≠ j ∧ k ≠ i ∧ k ≠ j then 1 else 0 := by
  by_cases hc : i ≠ j ∧ k ≠ i ∧ k ≠ j
  · obtain ⟨hij, hki, hkj⟩ := hc
    have e : ∀ c : Fin N → Bool, (if c j = false ∧ c i = true ∧ c k = true ∧ k ≠ i then (1 : ℝ) else 0)
        = (if c j = false ∧ c i = true ∧ c k = true then (1 : ℝ) else 0) := fun c => by
      simp [hki]
    simp only [e]
    rw [ctrA_count i j k hij (fun h => hki h.symm) (fun h => hkj h.symm), if_pos ⟨hij, hki, hkj⟩]
  · rw [if_neg hc]
    have z : ∀ c : Fin N → Bool, (if c j = false ∧ c i = true ∧ c k = true ∧ k ≠ i then (1 : ℝ) else 0) = 0 := by
      intro c
      apply if_neg
      rintro ⟨h1, h2, h3, h4⟩
      by_cases hij : i = j
      · subst hij
        rw [h1] at h2
        exact Bool.false_ne_true h2
      · by_cases hkj : k = j
        · subst hkj
          rw [h1] at h3
          exact Bool.false_ne_true h3
        · exact hc ⟨hij, h4, hkj⟩
    simp only [z, Finset.sum_const_zero, mul_zero]

theorem ctrA_hite (p : Prop) [Decidable p] (s : Finset (Fin N)) (f : Fin N → ℝ) :
    (if p then ∑ x ∈ s, f x else 0) = ∑ x ∈ s, if p then f x else 0 := by
  split_ifs <;> simp

/-- Moving the colour sum to the innermost position. -/
theorem ctrA_swap_c (G : Finset (Fin N)) (F : (Fin N → Bool) → Fin N → Fin N → Fin N → ℝ) :
    ∑ c : Fin N → Bool, ∑ a ∈ G, ∑ x ∈ G, ∑ k : Fin N, F c a x k
      = ∑ a ∈ G, ∑ x ∈ G, ∑ k : Fin N, ∑ c : Fin N → Bool, F c a x k := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]

/-- The centred colour sum over a list `G`, as a sum over the colourings. -/
theorem ctrA_triple (G : Finset (Fin N)) (W : Fin N → Fin N → Fin N → ℝ) :
    ∑ i ∈ G, ∑ j ∈ G.erase i, ∑ k ∈ (univ.erase i).erase j, W i j k =
      8 * ((2 : ℝ) ^ N)⁻¹ * ∑ c : Fin N → Bool, ∑ j ∈ G.filter (fun j => c j = false),
        ∑ i ∈ G.filter (fun i => c i = true), ∑ k ∈ (priceFirst c).erase i, W i j k := by
  have key : ∀ x a k : Fin N, (if a ≠ x then (if k ≠ x then (if k ≠ a then W x a k else 0) else 0) else 0)
      = ∑ c : Fin N → Bool, 8 * ((2 : ℝ) ^ N)⁻¹ * (if c a = false then
          (if c x = true then (if c k = true then (if k ≠ x then W x a k else 0) else 0) else 0) else 0) := by
    intro x a k
    have hsum : ∀ c : Fin N → Bool, (if c a = false then
        (if c x = true then (if c k = true then (if k ≠ x then W x a k else 0) else 0) else 0) else 0)
        = (if c a = false ∧ c x = true ∧ c k = true ∧ k ≠ x then (1 : ℝ) else 0) * W x a k := by
      intro c
      by_cases h1 : c a = false <;> by_cases h2 : c x = true <;> by_cases h3 : c k = true <;>
        by_cases h4 : k ≠ x <;> simp [h1, h2, h3, h4]
    simp only [hsum]
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc, ctrA_term x a k]
    by_cases hc : x ≠ a ∧ k ≠ x ∧ k ≠ a
    · rw [if_pos hc, one_mul, if_pos (fun h => hc.1 h.symm), if_pos hc.2.1, if_pos hc.2.2]
    · rw [if_neg hc, zero_mul]
      split_ifs with h1 h2 h3 <;> simp_all
  simp only [← Finset.filter_ne', Finset.sum_filter, priceFirst]
  simp only [ctrA_hite]
  rw [Finset.mul_sum]
  simp only [Finset.mul_sum]
  rw [ctrA_swap_c]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
  exact key x a k

end ChaosF.Proofs
