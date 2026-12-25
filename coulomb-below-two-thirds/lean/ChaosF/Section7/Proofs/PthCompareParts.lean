module

public import ChaosF.Section7.RestartDefs

@[expose] public section

namespace ChaosF.Proofs
open Set ChaosF.S6 ChaosF.S7

private theorem pth_compare_erase_sum {N : ℕ} (S : Finset (Fin N)) (i j : Fin N)
    (f : Fin N → ℝ) :
    (∑ k ∈ (Finset.univ.erase i).erase j, f k) =
      (∑ k ∈ (S.erase i).erase j, f k) + ∑ k ∈ (Sᶜ.erase i).erase j, f k := by
  have hU : ((S.erase i).erase j) ∪ ((Sᶜ.erase i).erase j) = (Finset.univ.erase i).erase j := by
    ext k
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_compl, Finset.mem_univ, and_true]
    tauto
  have hD : Disjoint ((S.erase i).erase j) ((Sᶜ.erase i).erase j) :=
    Finset.disjoint_left.mpr fun k hk hk' =>
      (Finset.mem_compl.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk')))
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))
  rw [← hU, Finset.sum_union hD]

private theorem pth_compare_integrals_nonneg {N : ℕ} (a b : ℝ) (hab : a ≤ b)
    (S : Finset (Fin N)) (f : Fin N → ℝ → ℝ) (hf : ∀ k t, 0 ≤ f k t) :
    0 ≤ charge N * ∑ k ∈ S, ∫ u in a..b, f k u := by
  apply mul_nonneg
  · rw [charge]
    positivity
  · exact Finset.sum_nonneg fun k _ => intervalIntegral.integral_nonneg hab fun t _ => hf k t

/-- Split the three path differences over the chosen labels and their complement. -/
theorem pth_compare_parts {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (S : Finset (Fin N)) (b : Bool) (i j : Fin N)
    (hab : L.I.a ≤ L.I.b) (hT : L.I.b ≤ L.T') :
    stepRem F L Z b Finset.univ i j = stepRem F L Z b S i j + stepRem F L Z b Sᶜ i j ∧
    pastDiff F L Z Finset.univ i j = pastDiff F L Z S i j + pastDiff F L Z Sᶜ i j ∧
    sufDiff F L Z U Finset.univ i j = sufDiff F L Z U S i j + sufDiff F L Z U Sᶜ i j ∧
    0 ≤ stepRem F L Z b S i j ∧ 0 ≤ pastDiff F L Z S i j ∧ 0 ≤ sufDiff F L Z U S i j := by
  unfold stepRem pastDiff sufDiff
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pth_compare_erase_sum S i j, mul_add]
  · rw [pth_compare_erase_sum S i j, mul_add]
  · rw [pth_compare_erase_sum S i j, mul_add]
  · exact pth_compare_integrals_nonneg _ _ hab _ _ fun _ _ => norm_nonneg _
  · exact pth_compare_integrals_nonneg _ _ hab _ _ fun _ _ => norm_nonneg _
  · exact pth_compare_integrals_nonneg _ _ hT _ _ fun _ _ => norm_nonneg _

end ChaosF.Proofs
