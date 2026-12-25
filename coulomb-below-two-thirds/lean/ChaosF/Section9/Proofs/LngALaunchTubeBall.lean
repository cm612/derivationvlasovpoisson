module

public import ChaosF.Section9.LongDefs

/-! # Part F, Section 9: pointwise counts from long-interval tube tests -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 Set Classical

theorem lngA_tube_at {N : ℕ} (hN : 2 ≤ N) (P : Pm) (D : Block N) (Q : Fin N → Prop) (g : ℝ)
    (ht : TubeCounts P D.φ D.t₀ (D.γ 0) D.O Q g)
    (hz : ∀ i, i ∉ D.O → ‖D.γ 0 i‖ ≤ (N : ℝ) ^ P.m)
    (u l y U : ℝ) (hu : u ∈ Icc 0 (3 * sc xT N))
    (hl : 0 ≤ l) (hl' : l ≤ 3 * sc xT N) (hy : y ≤ l * U)
    (hb : ∀ x ∈ ({l, y, U} : Set ℝ), (N : ℝ) ^ (-(P.m : ℝ)) ≤ x ∧ x ≤ (N : ℝ) ^ P.m)
    (S : Finset (Fin N)) (hS : S ⊆ live D.O Q)
    (hx : ∀ i ∈ S, ∀ j ∈ S, ‖(D.bar u i).1 - (D.bar u j).1‖ ≤ y)
    (hv : ∀ i ∈ S, ∀ j ∈ S, ‖(D.bar u i).2 - (D.bar u j).2‖ ≤ 16 * U)
    (hp : 0 ≤ P.C) (hg : 0 ≤ g) (hy0 : 0 ≤ U) :
    (S.card : ℝ) ≤ P.Lc N * (1 + g * (N * l * y ^ 2 * (U * min 1 (U ^ 3)))) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hlog : 0 ≤ logScale N := by
      unfold logScale RepulsiveChaos.logScale
      exact Real.log_nonneg (by linarith)
    have hLc : 0 ≤ P.Lc N := mul_nonneg hp (pow_nonneg hlog _)
    have hmin : 0 ≤ min 1 (U ^ 3) := le_min zero_le_one (pow_nonneg hy0 _)
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  · have hiLive := hS hi
    simp only [live, Finset.mem_filter, Finset.mem_univ, true_and] at hiLive
    let start := max 0 (u - l)
    have hstart : 0 ≤ start := le_max_left _ _
    have hstop : start + l ≤ 3 * sc xT N := by
      apply (le_sub_iff_add_le).mp
      exact max_le (by linarith) (sub_le_sub_right hu.2 _)
    have htime : u ∈ Icc start (start + l) := by
      exact ⟨max_le hu.1 (by linarith), (sub_le_iff_le_add).mp (le_max_right _ _)⟩
    have hcount := ht (D.γ 0 i) (hz i hiLive.1) start l y U hstart hstop hy hb
    have hsub : S ⊆ tubeCount D.φ D.t₀ (D.γ 0) (live D.O Q) (Icc start (start + l)) y U (D.γ 0 i) := by
      intro j hj
      unfold tubeCount
      exact Finset.mem_filter.mpr ⟨hS hj, u, htime, hx i hi j hj, hv i hi j hj⟩
    exact (by exact_mod_cast Finset.card_le_card hsub : (S.card : ℝ) ≤ _).trans hcount

end ChaosF.Proofs
