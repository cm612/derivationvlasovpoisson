module
public import ChaosF.MathlibImports

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- The cost of unselected pairs is charged just once to the oriented row
sum. A bad pair has a third vertex with saturated row weight. -/
theorem initial_unselected_cost {N : ℕ} (S : Finset (Fin N))
    (U : Finset (Fin N × Fin N)) (J c : Fin N → Fin N → ℝ)
    (hJ : ∀ i j, 0 ≤ J i j) (hc : ∀ i j, 0 ≤ c i j)
    (hsym : ∀ i j, J i j = J j i)
    (hU : ∀ e ∈ U, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 < e.2 ∧
      ∃ k, k ≠ e.1 ∧ k ≠ e.2 ∧ (1 ≤ c e.1 k ∨ 1 ≤ c e.2 k)) :
    ∑ e ∈ U, J e.1 e.2 ≤
      ∑ i ∈ S, ∑ j ∈ S.erase i, J i j * ∑ k ∈ (univ.erase i).erase j, c i k := by
  classical
  let R := fun i j => J i j * ∑ k ∈ (univ.erase i).erase j, c i k
  have hR (i j : Fin N) : 0 ≤ R i j := mul_nonneg (hJ i j) (sum_nonneg fun k _ => hc i k)
  have hb (e : Fin N × Fin N) (he : e ∈ U) : J e.1 e.2 ≤ R e.1 e.2 + R e.2 e.1 := by
    obtain ⟨_,_,_,k,hki,hkj,hk⟩ := hU e he
    rcases hk with h|h
    · have hmem : k ∈ (univ.erase e.1).erase e.2 := by simp [hki,hkj]
      have hrow := h.trans (single_le_sum (f := c e.1) (fun l _ => hc e.1 l) hmem)
      have hm := mul_le_mul_of_nonneg_left hrow (hJ e.1 e.2)
      rw [mul_one] at hm
      exact hm.trans (le_add_of_nonneg_right (hR _ _))
    · have hmem : k ∈ (univ.erase e.2).erase e.1 := by simp [hki,hkj]
      have hrow := h.trans (single_le_sum (f := c e.2) (fun l _ => hc e.2 l) hmem)
      have hm := mul_le_mul_of_nonneg_left hrow (hJ e.2 e.1)
      rw [mul_one] at hm
      have hm' : J e.1 e.2 ≤ R e.2 e.1 := by
        rw [hsym e.1 e.2]; exact hm
      exact hm'.trans (le_add_of_nonneg_left (hR e.1 e.2))
  let O := (S ×ˢ S).filter fun e => e.1 ≠ e.2
  let V := U.image Prod.swap
  have hsub : U ∪ V ⊆ O := by
    intro e he
    rcases mem_union.mp he with hu|hv
    · obtain ⟨hi,hj,hlt,_⟩ := hU e hu
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,ne_of_lt hlt⟩
    · obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
      obtain ⟨hi,hj,hlt,_⟩ := hU d hd
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,(ne_of_lt hlt).symm⟩
  have hdis : Disjoint U V := by
    rw [Finset.disjoint_left]
    intro e he hv
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
    exact (lt_asymm (hU d hd).2.2.1 (hU d.swap he).2.2.1)
  calc
    _ ≤ ∑ e ∈ U, (R e.1 e.2 + R e.2 e.1) := sum_le_sum hb
    _ = ∑ e ∈ U ∪ V, R e.1 e.2 := by
      rw [sum_add_distrib,sum_union hdis]
      congr 1
      unfold V
      rw [sum_image (fun a _ b _ hh => Prod.swap_injective hh)]
      rfl
    _ ≤ ∑ e ∈ O, R e.1 e.2 := sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hR _ _
    _ = _ := by
      unfold O
      rw [sum_filter,sum_product]
      apply sum_congr rfl
      intro i hi
      rw [show S.erase i = S.filter (fun j => i ≠ j) by ext j; simp [ne_comm,and_comm],sum_filter]
end ChaosF.Proofs
