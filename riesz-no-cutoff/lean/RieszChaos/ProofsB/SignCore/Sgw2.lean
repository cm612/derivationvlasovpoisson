module

public import RieszChaos.ProofsB.SignCore.SgwBasic

/-! # SGW G2. Monotonicity in the number of edges and in the set of points. -/

@[expose] public section
namespace RieszChaos.ProofsB

/-- G2. Monotonicity in the number of edges and in the set of points. -/
theorem sgw_mono {V : Type} [Fintype V] {ω : Sym2 V → ℝ} (h0 : ∀ e, 0 ≤ ω e) {m n : ℕ}
    (hmn : m ≤ n) {A B : Finset V} (hAB : A ⊆ B) (h1 : sgwAn ω m B ≤ 1) :
    0 ≤ sgwAn ω m B ∧ sgwAn ω m B ≤ sgwAn ω n A := by
  classical
  refine ⟨sgwAn_nonneg h0 m B, ?_⟩
  by_cases hBc : B.card ≤ 1
  · have hAc : A.card ≤ 1 := (Finset.card_le_card hAB).trans hBc
    rw [sgwAn_small hBc, sgwAn_small hAc]
  · by_cases hAc : A.card ≤ 1
    · rw [sgwAn_small hAc]; exact h1
    · rw [sgwAn_big (by omega : 2 ≤ B.card), sgwAn_big (by omega : 2 ≤ A.card)]
      refine Finset.sum_le_sum fun G _ => ?_
      split_ifs with h2 h3
      · exact le_refl _
      · exact (h3 ⟨le_trans h2.1 hmn, h2.2.1, hAB.trans h2.2.2⟩).elim
      · exact Finset.prod_nonneg fun e _ => h0 e
      · exact le_refl _

end RieszChaos.ProofsB
