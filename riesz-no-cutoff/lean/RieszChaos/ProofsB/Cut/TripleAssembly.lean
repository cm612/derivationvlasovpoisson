module

public import RieszChaos.ProofsB.Cut.TripleRows

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter Set

set_option maxHeartbeats 550000 in
/-- Combine the six-label signed bound with the five incident cases.
No power is spent on counting or on splitting the cases. -/
theorem cut_triple_assembly (hI : cut_triple_incident) (hS : cut_triple_separate) :
    cut_E5 := by
  intro D
  unfold cut_uniform
  filter_upwards [hI D, hS D] with n hi hd
  intro η hη
  obtain ⟨C,hC,H⟩ := hi η hη
  obtain ⟨A,hA,G⟩ := hd η hη
  refine ⟨6^6 * (C+A),by positivity,?_⟩
  filter_upwards [H,G,eventually_ge_atTop (1:ℕ)] with N hN gN hn
  intro s hs β hβ hw Θ hΘ hv
  rw [mul_assoc ((6:ℝ)^6) (C+A)]
  refine cut_triple_moment D n N hn s β Θ (K := (C+A)*(N:ℝ)^η) (by positivity) ?_
  intro a b
  dsimp only
  by_cases h : cut_triple_disjoint a b
  · obtain ⟨hi',hb⟩ := gN s hs a b h β hβ hw Θ hΘ hv
    refine ⟨hi', (le_abs_self _).trans (hb.trans ?_)⟩
    rw [cut_triple_disjoint_count h]
    simp only [cut_triple_unit, if_true]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) (by positivity))
        (sq_nonneg _)) (sq_nonneg _)
  · obtain ⟨hi',hb⟩ := hN s hs a b h β hβ hw Θ hΘ hv
    rw [mul_one] at hb
    refine ⟨hi',hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA) (by positivity)) ?_)⟩
    unfold cut_triple_unit cut_tri_scale signM predictionTheta signH signB signm signRstar lengthScale
    dsimp only
    split_ifs <;> positivity

end RieszChaos.ProofsB
