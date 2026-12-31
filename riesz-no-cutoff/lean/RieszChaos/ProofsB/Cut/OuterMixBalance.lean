module
public import RieszChaos.ProofsB.Cut.NinePair
public import RieszChaos.ProofsB.Cut.NineSmallReal
public import RieszChaos.ProofsB.Cut.DefectShift
public import RieszChaos.ProofsB.Mid.MidIndependentRetainedBalance

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

noncomputable def cut_outer_force_sum {N : ℕ} (α : ℝ)
    (G : Phase → Phase → Pos →L[ℝ] ℝ) (E : Pos → Pos) (Z : Config N) : ℝ :=
  (N:ℝ)⁻¹*midPairSum (fun i j => G (Z i) (Z j) (rieszAcceleration α Z i - E (position (Z i))))

noncomputable def cut_outer_defect_sum {N : ℕ}
    (G : Phase → Phase → Pos →L[ℝ] ℝ) (E E' : Pos → Pos) (Z : Config N) : ℝ :=
  (N:ℝ)⁻¹*midPairSum (fun i j => G (Z i) (Z j) (E (position (Z i)) - E' (position (Z i))))

theorem cut_outer_force_split {N : ℕ} (α : ℝ)
    (G : Phase → Phase → Pos →L[ℝ] ℝ) (E E' : Pos → Pos) (Z : Config N) :
    cut_outer_force_sum α G E' Z = cut_outer_force_sum α G E Z + cut_outer_defect_sum G E E' Z := by
  unfold cut_outer_force_sum cut_outer_defect_sum midPairSum
  rw [← mul_add,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [← map_add,sub_add_sub_cancel]
  · simp

theorem cut_outer_mix_balance {N : ℕ} (α : ℝ)
    (G : Phase → Phase → Pos →L[ℝ] ℝ) (E E' : Pos → Pos)
    (R : Phase → Phase → Pos) (Z : Config N) :
    let K := fun i j : Phase => rieszKernel α (position i-position j)
    cut_outer_force_sum α G E' Z - midForceTriple G R Z =
      midOrderedPair G (fun i j => K i j - 2 • E (position i)) Z +
      midForceTriple G (fun i k => K i k - E (position i) - R i k) Z +
      cut_outer_defect_sum G E E' Z := by
  intro K
  rw [cut_outer_force_split α G E E',add_sub_right_comm]
  exact congrArg (fun t => t + cut_outer_defect_sum G E E' Z)
    (mid_independent_retained_balance (fun i j => G (Z i) (Z j))
      (fun i => position (Z i)) (rieszKernel α) E (fun i k => R (Z i) (Z k)))

theorem cut_outer_triple_reorder {N : ℕ} (G : Phase → Phase → Pos →L[ℝ] ℝ)
    (U : Phase → Phase → Pos) (Z : Config N) :
    midForceTriple G U Z =
      ((N:ℝ)⁻¹)^2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        if i ≠ j ∧ j ≠ k ∧ i ≠ k then G (Z i) (Z j) (U (Z i) (Z k)) else 0 := by
  unfold midForceTriple midTripleSum
  rw [inv_pow]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> first | rfl | tauto

end RieszChaos.ProofsB
