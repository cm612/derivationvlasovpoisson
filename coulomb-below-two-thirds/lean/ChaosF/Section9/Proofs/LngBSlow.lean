module

public import ChaosF.Section9.Proofs.LngALocal

/-! # The slow candidates in the occupation bound (L10132–10141) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block)
open S9 Classical

variable {N : ℕ}

/-- At a fixed time pay for the group of the nearest candidate in full.
Every other candidate is charged to a pair from distinct groups. -/
theorem lngB_slow_point (D : Block N) (S : Finset (Fin N)) {m₀ : ℕ}
    (hs : ∀ j ∈ S, (grp D j).card ≤ m₀) (u : ℝ) (i : Fin N) {ε : ℝ} (he : 0 < ε) :
    ∑ j ∈ S, ((1 + D.r u i j / ε) ^ 2)⁻¹ ≤ (m₀ : ℝ) +
      ∑ j ∈ S, ∑ k ∈ S.filter (fun k => j ∉ grp D k),
        ((1 + D.r u k j / (2 * ε)) ^ 2)⁻¹ := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨l,hl,hmin⟩ := S.exists_min_image (D.r u i) hne
  let A := S.filter (fun j => j ∈ grp D l)
  let B := S.filter (fun j => j ∉ grp D l)
  let W (j : Fin N) := ((1 + D.r u i j / ε) ^ 2)⁻¹
  let V (j k : Fin N) := ((1 + D.r u k j / (2 * ε)) ^ 2)⁻¹
  have hp (j k : Fin N) : 0 ≤ V j k := by unfold V; positivity
  have ha : ∑ j ∈ A, W j ≤ (m₀ : ℝ) := by
    have hac : A.card ≤ m₀ := le_trans (Finset.card_le_card
      (show A ⊆ grp D l from fun j hj => (Finset.mem_filter.mp hj).2)) (hs l hl)
    refine (Finset.sum_le_card_nsmul _ _ (1 : ℝ) ?_).trans ?_
    · intro j _
      have hnon : 0 ≤ D.r u i j := norm_nonneg _
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (div_nonneg hnon he.le)))
    · rw [nsmul_eq_mul, mul_one]
      exact_mod_cast hac
  have hb (j) (hj : j ∈ B) : W j ≤ ∑ k ∈ S.filter (fun k => j ∉ grp D k), V j k := by
    obtain ⟨hjS,hout⟩ := Finset.mem_filter.mp hj
    have htri : D.r u l j ≤ 2 * D.r u i j := by
      have ht := norm_sub_le_norm_sub_add_norm_sub (D.γ u l).1 (D.γ u i).1 (D.γ u j).1
      rw [norm_sub_rev (D.γ u l).1 (D.γ u i).1] at ht
      have hm := hmin j hjS
      unfold Block.r at *
      linarith
    have hd : D.r u l j / (2 * ε) ≤ D.r u i j / ε := by
      field_simp
      linarith
    have hn : 0 ≤ D.r u l j := norm_nonneg _
    refine le_trans (b := V j l) ?_ (Finset.single_le_sum (f := V j)
      (fun k _ => hp j k) (Finset.mem_filter.mpr ⟨hl,hout⟩))
    exact inv_anti₀ (by positivity : 0 < (1 + D.r u l j / (2 * ε)) ^ 2)
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hd) _)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun j => j ∈ grp D l) W]
  exact add_le_add ha ((Finset.sum_le_sum hb).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun j _ _ => Finset.sum_nonneg fun k _ => hp j k)))

end ChaosF.Proofs
