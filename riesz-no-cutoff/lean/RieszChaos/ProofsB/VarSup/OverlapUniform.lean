module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

namespace RieszChaos.ProofsB

open Filter Set

/-- If every choice of one point at each index is eventually bounded above,
and each individual range is bounded above, there is a common upper bound. -/
theorem varSup_overlap_uniform {X : ℕ → Type*} [∀ n, Nonempty (X n)]
    (r : (n : ℕ) → X n → ℝ) (hb : ∀ n, BddAbove (range (r n)))
    (h : ∀ x : (n : ℕ) → X n, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, r n (x n) ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n (y : X n), r n y ≤ C := by
  classical
  let R (n : ℕ) := sSup (range (r n))
  have hnear (n : ℕ) : ∃ y : X n, R n - 1 < r n y := by
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ :=
      exists_lt_of_lt_csSup (range_nonempty (r n)) (sub_lt_self (R n) zero_lt_one)
    exact ⟨y, hy⟩
  choose x hx using hnear
  obtain ⟨C, hC, hev⟩ := h x
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  obtain ⟨B, hB⟩ := ((finite_lt_nat N).image R).bddAbove
  refine ⟨max B (C + 1), (add_nonneg hC zero_le_one).trans (le_max_right _ _), ?_⟩
  intro n y
  refine (le_csSup (hb n) (mem_range_self y)).trans ?_
  by_cases hn : n < N
  · exact (hB (mem_image_of_mem R hn)).trans (le_max_left _ _)
  · have hRC : R n - 1 ≤ C := (hx n).le.trans (hN n (le_of_not_gt hn))
    exact (sub_le_iff_le_add.mp hRC).trans (le_max_right _ _)

end RieszChaos.ProofsB
