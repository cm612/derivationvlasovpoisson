module
public import ChaosF.Section7.Proofs.SignedIncrScalarCutoff
public import ChaosF.Section7.Proofs.SignedIncrReferenceJets
public import ChaosF.Section6.Proofs.FrozenMeanSwitch
public import ChaosF.Section6.Proofs.FrozenMeanCompactJets

@[expose] public section
namespace ChaosF.S7
open Set Metric Filter S6 ChaosF.Proofs
open scoped NNReal Topology

/-- The fixed offset profile carries a uniform two-jet budget and
is bounded by the same constant everywhere. -/
theorem signed_incr_bump_budget (P : Prof) (hP : P.Ok) :
    ∃ B : ℝ, 0<B ∧ (∀ x, P.ψ x ≤ B) ∧
      ∀ x ∈ ball (0:Pos) 3, ∀ j ≤ (2:ℕ), ‖iteratedFDeriv ℝ j P.ψ x‖ ≤ B := by
  obtain ⟨B,hB,hJ⟩ := frozen_uniform_jet_on_compact P.ψ (closedBall 0 3)
    (isCompact_closedBall _ _) 2 2 le_rfl (fun x _ => (hP.ψ.smooth.of_le (by norm_num)).contDiffAt)
  refine ⟨B+1,by linarith,?_,fun x hx j hj => (hJ x (ball_subset_closedBall hx) j hj).trans (by linarith)⟩
  intro x
  by_cases hx : x ∈ closedBall (0:Pos) 3
  · have hh := hJ x hx 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero,Real.norm_of_nonneg (hP.ψ.nonneg _)] at hh
    linarith
  · have hx' : 3<‖x‖ := by simpa [mem_closedBall,dist_zero_right] using hx
    rw [hP.ψ.support x (by linarith)]
    linarith

end ChaosF.S7
