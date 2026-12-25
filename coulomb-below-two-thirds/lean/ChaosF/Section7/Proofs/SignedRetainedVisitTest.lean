module

public import ChaosF.Section7.Proofs.SignedSuffixVisitKernel
public import ChaosF.Section7.Proofs.SignedRepeatedTupleEvent

@[expose] public section
namespace ChaosF.S7
open Set S6 ChaosF.Proofs

/-- The retained visit has the fast criterion and both endpoint
constraints. The positive repeated test keeps the actual suffix and
both speed gates, while dropping only the fast criterion. -/
theorem signed_visit_row_le_actual {F : Pred} {N : ℕ} (L : Restart N) (A Λ : ℝ)
    (Z : Config N) (S : Finset (Fin N)) (hS : F.Coarse L.I.a Z A Λ S) (i j : Fin N) :
    signedVisitRow (F:=F) L A Z S i j ≤ signedSuffixVisitKernel F L A (Z i) (Z j) := by
  unfold signedVisitRow
  split_ifs with hv
  · obtain ⟨hi,hj,_,_,hh⟩ := hv
    have he : ∃ t∈Icc L.I.b L.T', ‖(F.E.φ t L.I.a (Z i)).1-(F.E.φ t L.I.a (Z j)).1‖ ≤ A*scRf N := hh
    unfold signedSuffixVisitKernel
    rw [if_pos ⟨hS.speed i hi,hS.speed j hj,he⟩]
  · unfold signedSuffixVisitKernel
    split_ifs <;> norm_num

theorem signed_suffix_mask_le_actual {F : Pred} {N : ℕ} (L : Restart N) (A : ℝ)
    (Z : Config N) (S : Finset (Fin N)) (i j : Fin N) :
    signedRetainedEdge (F:=F) L A Z S .suffix i j ≤ signedSuffixH F L (Z i) (Z j) := by
  unfold signedRetainedEdge signedReceiverMask
  split_ifs
  · exact le_rfl
  · exact signed_suffixH_nonneg _ _ _ _

end ChaosF.S7
