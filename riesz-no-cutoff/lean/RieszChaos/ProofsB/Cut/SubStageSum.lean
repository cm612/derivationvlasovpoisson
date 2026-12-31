module

public import RieszChaos.ProofsB.Cut.SubStageAdd

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory Finset

theorem cut_sub_stage_sum (D : CutTrial) (N : ℕ) {s : ℝ} (hs : s ∈ Icc 0 D.T)
    (hae : ∀ᵐ Z ∂productLaw (D.F N) s N, IsCollisionFree Z)
    (n : ℕ) (P : ℕ → ConfigObservable N) (Q : ℕ → ℝ → Phase → Phase → ℝ)
    (hP : ∀ k < n, SmoothSymmetricCorrection D.T (D.S N) (P k))
    (hQ : ∀ k < n, MicroIntegrable D.T (D.F N) (D.S N) (P k) (Q k) s) :
    SmoothSymmetricCorrection D.T (D.S N) (fun t Z => ∑ k ∈ range n, P k t Z) ∧
    MicroIntegrable D.T (D.F N) (D.S N) (fun t Z => ∑ k ∈ range n, P k t Z)
      (fun t z w => ∑ k ∈ range n, Q k t z w) s ∧
    cut_sub_stage_error D N (fun t Z => ∑ k ∈ range n, P k t Z)
      (fun t z w => ∑ k ∈ range n, Q k t z w) s ≤
      ∑ k ∈ range n, cut_sub_stage_error D N (P k) (Q k) s := by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    refine ⟨zero_smoothSymmetricCorrection _ _,?_,?_⟩
    · unfold MicroIntegrable
      have hz (Z : Config N) : particleTransportDerivative D.T (D.S N) (fun _ _ => 0) s Z = 0 := by
        unfold particleTransportDerivative
        simp
      simp only [hz,indg_pairAvg_zero,add_zero]
      exact ⟨integrable_zero _ _ _,integrable_zero _ _ _⟩
    · simp [cut_sub_stage_error,configSupNorm,configL1Norm,particleTransportDerivative,indg_pairAvg_zero]
  | succ n ih =>
    have H := ih (fun k hk => hP k (by omega)) (fun k hk => hQ k (by omega))
    simp only [Finset.sum_range_succ]
    obtain ⟨hR,hI,he⟩ := cut_sub_stage_add D N hs hae H.1 (hP n (by omega)) H.2.1 (hQ n (by omega))
    exact ⟨hR,hI,he.trans (add_le_add H.2.2 le_rfl)⟩

end RieszChaos.ProofsB
