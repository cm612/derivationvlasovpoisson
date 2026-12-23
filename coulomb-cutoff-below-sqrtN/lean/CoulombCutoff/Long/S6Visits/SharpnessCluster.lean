module

public import CoulombCutoff.Long.S1Intro.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# Overlap counting for the cluster events (auxiliary to rev3 §6.2, `eq:lower`)

Pure combinatorics used by `trajectory_cluster_events` (B.6.7; rev3 L2176-2180): for `k`-subsets
`S` of `Fin N`, the number of `k`-subsets `S'` with `|S ∩ S'| = j` is at most `2^k N^{k-j}`, and a
sum over ordered pairs of distinct `k`-subsets of a function of `|S ∩ S'|` is bounded by
`2^k ∑_{j<k} N^{2k-j} g(j)`. These give the overlap sum of the leaf from pairwise bounds.
-/

@[expose] public section

namespace CoulombCutoff

open Finset

/-- The `k`-subsets `S'` of `Fin N` with `|S ∩ S'| = j` number at most `2^k N^{k-j}`, for a
`k`-set `S` and `j ≤ k` (auxiliary to B.6.7). -/
theorem sharp_card_inter_fiber_le {N k j : ℕ} (hjk : j ≤ k) (S : Finset (Fin N))
    (hS : S.card = k) :
    ((powersetCard k (univ : Finset (Fin N))).filter (fun S' => (S ∩ S').card = j)).card ≤
      2 ^ k * N ^ (k - j) := by
  have hsub : (powersetCard k (univ : Finset (Fin N))).filter (fun S' => (S ∩ S').card = j) ⊆
      ((powersetCard j S) ×ˢ (powersetCard (k - j) (univ \ S))).image
        (fun p => p.1 ∪ p.2) := by
    intro S' hS'
    rw [mem_filter, mem_powersetCard] at hS'
    obtain ⟨⟨_, hcard⟩, hint⟩ := hS'
    rw [mem_image]
    refine ⟨(S ∩ S', S' \ S), ?_, ?_⟩
    · rw [mem_product, mem_powersetCard, mem_powersetCard]
      refine ⟨⟨inter_subset_left, hint⟩,
        ⟨sdiff_subset_sdiff (subset_univ _) subset_rfl, ?_⟩⟩
      show (S' \ S).card = k - j
      have h1 := card_sdiff_add_card_inter S' S
      rw [inter_comm] at h1
      omega
    · ext x
      by_cases hx : x ∈ S <;> by_cases hx' : x ∈ S' <;> simp [hx, hx']
  have hcompl : (univ \ S).card = N - k := by
    rw [← compl_eq_univ_sdiff, card_compl, Fintype.card_fin, hS]
  have hch1 : (S.card).choose j ≤ 2 ^ k := by
    rw [hS]; exact (Nat.choose_le_two_pow k j)
  have hch2 : ((N - k).choose (k - j) : ℝ) ≤ (N : ℝ) ^ (k - j) := by
    have h1 := Nat.choose_le_pow_div (α := ℝ) (k - j) (N - k)
    have h2 : ((N - k : ℕ) : ℝ) ^ (k - j) ≤ (N : ℝ) ^ (k - j) :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le N k) _
    have h3 : (1 : ℝ) ≤ ((k - j).factorial : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
    calc ((N - k).choose (k - j) : ℝ)
        ≤ ((N - k : ℕ) : ℝ) ^ (k - j) / ((k - j).factorial : ℝ) := h1
      _ ≤ ((N - k : ℕ) : ℝ) ^ (k - j) := div_le_self (by positivity) h3
      _ ≤ (N : ℝ) ^ (k - j) := h2
  have hch2' : (N - k).choose (k - j) ≤ N ^ (k - j) := by
    have : (((N - k).choose (k - j) : ℕ) : ℝ) ≤ ((N ^ (k - j) : ℕ) : ℝ) := by
      push_cast; exact hch2
    exact_mod_cast this
  calc ((powersetCard k (univ : Finset (Fin N))).filter (fun S' => (S ∩ S').card = j)).card
      ≤ (((powersetCard j S) ×ˢ (powersetCard (k - j) (univ \ S))).image
          (fun p => p.1 ∪ p.2)).card := card_le_card hsub
    _ ≤ ((powersetCard j S) ×ˢ (powersetCard (k - j) (univ \ S))).card := card_image_le
    _ = S.card.choose j * (univ \ S).card.choose (k - j) := by
        rw [card_product, card_powersetCard, card_powersetCard]
    _ = S.card.choose j * (N - k).choose (k - j) := by rw [hcompl]
    _ ≤ 2 ^ k * N ^ (k - j) := by
        rw [hS] at hch1 ⊢
        exact Nat.mul_le_mul hch1 hch2'

/-- `C(N, k) ≤ N^k` in `ℝ` (auxiliary to B.6.7). -/
theorem sharp_choose_le_pow_real (N k : ℕ) : ((N.choose k : ℕ) : ℝ) ≤ (N : ℝ) ^ k := by
  have h1 := Nat.choose_le_pow_div (α := ℝ) k N
  have h3 : (1 : ℝ) ≤ (k.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact h1.trans (div_le_self (by positivity) h3)

/-- **Overlap sum over pairs** (auxiliary to B.6.7; rev3 L2176-2180): if `h S S' ≤ g(|S ∩ S'|)`
for ordered pairs of distinct `k`-subsets of `Fin N` and `g ≥ 0`, then the total
`∑_{S ≠ S'} h(S, S')` is at most `2^k ∑_{j<k} N^{2k-j} g(j)` (the `j`-th term counts the pairs
with `|S ∩ S'| = j`, of which there are `≤ 2^k N^{2k-j}`). -/
theorem sharp_overlap_sum_le {N k : ℕ} (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j)
    (h : Finset (Fin N) → Finset (Fin N) → ℝ)
    (hh : ∀ S ∈ powersetCard k (univ : Finset (Fin N)),
      ∀ S' ∈ (powersetCard k (univ : Finset (Fin N))).erase S, h S S' ≤ g (S ∩ S').card) :
    ∑ S ∈ powersetCard k (univ : Finset (Fin N)),
        ∑ S' ∈ (powersetCard k (univ : Finset (Fin N))).erase S, h S S' ≤
      2 ^ k * ∑ j ∈ range k, (N : ℝ) ^ (2 * k - j) * g j := by
  set pc := powersetCard k (univ : Finset (Fin N)) with hpc
  set B : ℝ := 2 ^ k * ∑ j ∈ range k, (N : ℝ) ^ (k - j) * g j with hB
  have hB0 : 0 ≤ B :=
    mul_nonneg (by positivity) (sum_nonneg fun j _ => mul_nonneg (by positivity) (hg j))
  have inner : ∀ S ∈ pc, ∑ S' ∈ pc.erase S, h S S' ≤ B := by
    intro S hS
    have hSk : S.card = k := (mem_powersetCard.mp hS).2
    have hmaps : ∀ S' ∈ pc.erase S, (S ∩ S').card ∈ range k := by
      intro S' hS'
      rw [mem_erase] at hS'
      have hS'pc := mem_powersetCard.mp hS'.2
      rw [mem_range]
      have hne : S ∩ S' ≠ S := by
        intro heq
        apply hS'.1
        have hsub : S ⊆ S' := by rw [← heq]; exact inter_subset_right
        exact (eq_of_subset_of_card_le hsub (by omega)).symm
      have hlt : S ∩ S' ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_left, hne⟩
      have := card_lt_card hlt
      omega
    calc ∑ S' ∈ pc.erase S, h S S' ≤ ∑ S' ∈ pc.erase S, g (S ∩ S').card :=
          sum_le_sum fun S' hS' => hh S hS S' hS'
      _ = ∑ j ∈ range k,
          ∑ S' ∈ (pc.erase S).filter (fun S' => (S ∩ S').card = j), g j := by
          rw [← sum_fiberwise_of_maps_to hmaps]
          exact sum_congr rfl fun j _ => sum_congr rfl fun S' hS' => by
            rw [(mem_filter.mp hS').2]
      _ ≤ ∑ j ∈ range k, (2 ^ k * (N : ℝ) ^ (k - j)) * g j := by
          refine sum_le_sum fun j hj => ?_
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (hg j)
          have hjk : j ≤ k := (mem_range.mp hj).le
          have hc := sharp_card_inter_fiber_le hjk S hSk
          have hsub : (pc.erase S).filter (fun S' => (S ∩ S').card = j) ⊆
              pc.filter (fun S' => (S ∩ S').card = j) := by
            intro x hx
            rw [mem_filter, mem_erase] at hx
            exact mem_filter.mpr ⟨hx.1.2, hx.2⟩
          have hc' : (((pc.erase S).filter (fun S' => (S ∩ S').card = j)).card : ℝ) ≤
              ((2 ^ k * N ^ (k - j) : ℕ) : ℝ) := by
            exact_mod_cast (card_le_card hsub).trans hc
          push_cast at hc'
          exact hc'
      _ = B := by
          rw [hB, mul_sum]
          exact sum_congr rfl fun j _ => by ring
  have hcard : (pc.card : ℝ) ≤ (N : ℝ) ^ k := by
    rw [hpc, card_powersetCard, card_univ, Fintype.card_fin]
    exact sharp_choose_le_pow_real N k
  have hmain : (N : ℝ) ^ k * B = 2 ^ k * ∑ j ∈ range k, (N : ℝ) ^ (2 * k - j) * g j := by
    rw [hB, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hjk : j < k := mem_range.mp hj
    have e : (N : ℝ) ^ (2 * k - j) = (N : ℝ) ^ k * (N : ℝ) ^ (k - j) := by
      rw [← pow_add]; congr 1; omega
    rw [e]; ring
  calc ∑ S ∈ pc, ∑ S' ∈ pc.erase S, h S S'
      ≤ ∑ S ∈ pc, B := sum_le_sum fun S hS => inner S hS
    _ = (pc.card : ℝ) * B := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) ^ k * B := mul_le_mul_of_nonneg_right hcard hB0
    _ = _ := hmain
