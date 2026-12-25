module
public import ChaosF.Section6.Proofs.FrozenMeanZeroExtend

@[expose] public section
namespace ChaosF.S7
open Set Metric MeasureTheory
open CoulombCutoff (Pos)
open scoped NNReal

/-- The zero extension preserves differentiability and every derivative
bound because the density vanishes on an open collar. -/
theorem signed_incr_collar_extension {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (c : Pos) (d : Pos → G) (n : ℕ) (B : ℝ) (hB : 0≤B)
    (hd : ContDiffOn ℝ n d (ball c 2))
    (hzero : ∀ x∈ball c 2, x∉ball c (3/2) → d x=0)
    (hjet : ∀ x∈ball c 2, ‖iteratedFDeriv ℝ n d x‖≤B) :
    ContDiff ℝ n ((ball c 2).indicator d) ∧
      ∀ x, ‖iteratedFDeriv ℝ n ((ball c 2).indicator d) x‖≤B := by
  let f := (ball c 2).indicator d
  have hins (x : Pos) (hx : x∈ball c 2) : f =ᶠ[nhds x] d := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact indicator_of_mem hy d
  have hout (x : Pos) (hx : x∉ball c 2) : f =ᶠ[nhds x] (fun _ => 0) := by
    have hx' : x ∈ (closedBall c (3/2))ᶜ := by
      intro hx'
      exact hx (mem_ball.mpr ((mem_closedBall.mp hx').trans_lt (by norm_num)))
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx'] with y hy
    by_cases h : y∈ball c 2
    · exact (indicator_of_mem h d).trans (hzero y h
        (fun hh => hy (ball_subset_closedBall hh)))
    · exact indicator_of_notMem h d
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x => ?_),fun x => ?_⟩
  · by_cases hx : x∈ball c 2
    · exact (hd.contDiffAt (isOpen_ball.mem_nhds hx)).congr_of_eventuallyEq (hins x hx)
    · exact contDiff_const.contDiffAt.congr_of_eventuallyEq (hout x hx)
  · by_cases hx : x∈ball c 2
    · rw [((hins x hx).iteratedFDeriv (𝕜:=ℝ) n).eq_of_nhds]
      exact hjet x hx
    · rw [((hout x hx).iteratedFDeriv (𝕜:=ℝ) n).eq_of_nhds]
      simpa using hB

end ChaosF.S7
