module

public import RieszChaos.ProofsB.SignCore.SgeCollapse
public import RieszChaos.ProofsB.SignCore.SgeHullLower

/-! # Passing the contracted edge sum to the hull used in the sign estimate -/
@[expose] public section

open Finset

namespace RieszChaos.ProofsB

theorem sge_an_mono_weight {V : Type*} [Fintype V] [DecidableEq V]
    {ω Ω : Sym2 V → ℝ} (hω : ∀ e, 0 ≤ ω e) (hle : ∀ e, ω e ≤ Ω e)
    (m : ℕ) (A : Finset V) : sgwAn ω m A ≤ sgwAn Ω m A := by
  classical
  by_cases h : A.card ≤ 1
  · rw [sgwAn_small h, sgwAn_small h]
  · rw [sgwAn_big (by omega), sgwAn_big (by omega)]
    refine sum_le_sum fun G _ => ?_
    split_ifs
    · exact prod_le_prod₀ (fun e _ => hω e) (fun e _ => hle e)
    · exact le_rfl

/-- The hull contains the single-element family containing the whole
required set. Small required sets already have value one. -/
theorem sge_block_mono_hull {ι L : Type} [Fintype ι] [Fintype L] [DecidableEq ι] [DecidableEq L]
    {ω Ω : Sym2 (ι ⊕ L) → ℝ} (hω : ∀ e, 0 ≤ ω e) (hle : ∀ e, ω e ≤ Ω e)
    {m n : ℕ} (hmn : m ≤ n) (E : Finset ι) :
    sgwBlock ω m E ≤ sgqHull (sgwBlock Ω n) E := by
  classical
  have hΩ e := (hω e).trans (hle e)
  have hblock : sgwBlock ω m E ≤ sgwBlock Ω n E :=
    (sgwAn_mono_edges hω hmn _).trans (sge_an_mono_weight hω hle _ _)
  refine hblock.trans ?_
  by_cases hE : E.card ≤ 1
  · rw [sgq8_hull_small hE]
    unfold sgwBlock
    rw [sgwAn_small (A := E.map Function.Embedding.inl) (by simpa only [card_map] using hE)]
  have hc : SgqConn {E} := by
    intro G hG hn he
    obtain ⟨F, hF⟩ := hn
    have heq := mem_singleton.mp (hG hF)
    exact (he (Subset.antisymm hG (singleton_subset_iff.mpr (heq ▸ hF)))).elim
  rw [sgq8_hull_big (by omega : 2 ≤ E.card)]
  have hh := single_le_sum (s := univ) (f := sgq8T (sgwBlock Ω n) E)
    (fun F _ => sgq8T_nonneg (fun A => sgwAn_nonneg hΩ _ _) E F) (mem_univ {E})
  simpa [sgq8T, hc] using hh

#print axioms sge_an_mono_weight
#print axioms sge_block_mono_hull

end RieszChaos.ProofsB
