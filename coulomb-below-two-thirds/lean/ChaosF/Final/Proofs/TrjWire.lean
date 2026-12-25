module

public import ChaosF.Final.Proofs.TrjTop
public import ChaosF.Final.Proofs.TrjNear
public import ChaosF.Final.Proofs.TrjSmall
public import ChaosF.Final.Proofs.TrjFarTop

/-! # Part F, `main_trajectories`: discharge of the three force and counting inputs (prefix `trw_`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

/-- `trj_far` without the hypothesis `0 < T` (for `T ≤ 0` there is no datum). -/
theorem trw_far (T pad Cf cf a : ℝ) (ha : 0 < a) : TrjFarStmt T pad Cf cf a := by
  by_cases hT : 0 < T
  · exact trj_far T pad Cf cf a ha hT
  · exact ⟨1, one_pos, 0, 0, fun E hE hET _ _ _ => absurd (hET ▸ hE.data.T_pos) hT⟩

/-- `main_trajectories` from the removal of the stopping time, the existence of the run and the inner lists. -/
theorem trw_main (hstop : fin_stop_prop) (hrun : FrameRunExistsStatement) (hlists : FrameInnerListsStatement)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
      ∀ N : ℕ, 2 ≤ N → TrajectoryConclusion ζ β T pad C c f N := by
  have hsmall : ∀ T pad Cf cf a : ℝ, 0 < a → TrjSmallStmt ζ T pad Cf cf a :=
    fun T pad Cf cf a ha => trj_small χ hχ ζ hζ T pad Cf cf a ha hrun hlists
  refine main_trajectories_of ζ hζ β hβ T pad C₀ c₀ hT hpad hC hc hstop hsmall ?_ ?_
  · intro T pad Cf cf a ha
    exact trj_near ζ hζ T pad Cf cf a ha (fun a' ha' => hsmall T pad Cf cf a' ha') hrun
  · exact trw_far

end ChaosF.Proofs
