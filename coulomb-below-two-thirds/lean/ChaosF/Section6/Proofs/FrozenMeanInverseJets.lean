module
public import ChaosF.Section6.Proofs.FrozenMeanLocalInverse
public import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section
namespace ChaosF.S6
open Metric Set

/-- Derivatives of operator inversion through any fixed order are
uniformly bounded on the closed half-ball about the identity. -/
theorem frozen_operator_inverse_jet_bound {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : X →L[ℝ] X),
      ‖A-ContinuousLinearMap.id ℝ X‖ ≤ 1/2 →
      ∀ j ≤ n, ‖iteratedFDeriv ℝ j ContinuousLinearMap.inverse A‖ ≤ C := by
  classical
  let S := closedBall (ContinuousLinearMap.id ℝ X) (1/2)
  have hS : IsCompact S := isCompact_closedBall _ _
  have hc (j : ℕ) : ContinuousOn
      (fun A : X →L[ℝ] X => ‖iteratedFDeriv ℝ j ContinuousLinearMap.inverse A‖) S := by
    intro A hA
    have hnear : ‖A-ContinuousLinearMap.id ℝ X‖ ≤ 1/2 := by
      simpa only [S,mem_closedBall,dist_eq_norm] using hA
    obtain ⟨e,he,_⟩ := frozen_near_id_linear_inverse A hnear
    have hdiff : ContDiffAt ℝ ⊤ ContinuousLinearMap.inverse A := by
      rw [←he]
      exact contDiffAt_map_inverse e
    exact (hdiff.continuousAt_iteratedFDeriv (by simp : (j : WithTop ENat) ≤ ⊤)).norm.continuousWithinAt
  have hb (j : ℕ) : ∃ K : ℝ, ∀ A ∈ S, ‖iteratedFDeriv ℝ j ContinuousLinearMap.inverse A‖ ≤ K := by
    obtain ⟨K,hK⟩ := (hS.image_of_continuousOn (hc j)).bddAbove
    exact ⟨K,fun A hA => hK ⟨A,hA,rfl⟩⟩
  choose K hK using hb
  let C : ℝ := ∑ j ∈ Finset.range (n+1), max 0 (K j)
  refine ⟨C,Finset.sum_nonneg fun j _ => le_max_left _ _,?_⟩
  intro A hA j hj
  have hAS : A ∈ S := by
    simpa only [S,mem_closedBall,dist_eq_norm] using hA
  exact (hK j A hAS).trans ((le_max_right _ _).trans
    (Finset.single_le_sum (fun k _ => le_max_left 0 (K k)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))

end ChaosF.S6
