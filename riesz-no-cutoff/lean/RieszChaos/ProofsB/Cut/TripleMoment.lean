module

public import RieszChaos.ProofsB.Cut.TripleScales

@[expose] public section
namespace RieszChaos.ProofsB
open Finset MeasureTheory

set_option maxHeartbeats 500000 in
/-- The six per-choice bounds imply the exact six-line table after counting.
The disjoint row needs only the signed mean. -/
theorem cut_triple_moment (D : CutTrial) (n N : ℕ) (hN : 1 ≤ N) (s : ℝ)
    (β : ℝ → ℝ) (Θ : Phase → Phase → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (H : ∀ a b : CutTripleIndex N,
      let X := fun Z => cut_triple_piece D n N s β Θ a Z * cut_triple_piece D n N s β Θ b Z
      Integrable X (productLaw (D.F N) s N) ∧
      (∫ Z, X Z ∂productLaw (D.F N) s N) ≤ K * cut_triple_unit D.row N (cut_six_count (a,b))) :
    let X := fun Z => (cut_triple D n N s β Θ Z)^2
    Integrable X (productLaw (D.F N) s N) ∧
    (∫ Z, X Z ∂productLaw (D.F N) s N) ≤ 6^6 * K * cut_triple_scale D.row N := by
  let F := cut_triple_piece D n N s β Θ
  let μ := productLaw (D.F N) s N
  let I := CutTripleIndex N × CutTripleIndex N
  let G := fun (p : I) Z => F p.1 Z * F p.2 Z
  have hi : ∀ p ∈ (univ : Finset I), Integrable (G p) μ :=
    fun p _ => (H p.1 p.2).1
  have he : (fun Z => (cut_triple D n N s β Θ Z)^2) =
      fun Z => (((N:ℝ) * signm D.row N)⁻¹)^2 * ∑ p : I, G p Z := by
    funext Z
    rw [cut_triple_index_sum, mul_pow]
    congr 1
    change (∑ a, F a Z)^2 = _
    rw [sq, sum_mul_sum]
    exact (Fintype.sum_prod_type (fun p : I => G p Z)).symm
  dsimp only
  rw [he]
  refine ⟨(integrable_finsetSum _ hi).const_mul _,?_⟩
  rw [integral_const_mul, integral_finsetSum _ hi, ← cut_triple_scales _ hN]
  refine mul_le_mul_of_nonneg_left (cut_triple_partition _ _ ?_ ?_) (sq_nonneg _)
  · intro k _
    apply mul_nonneg hK
    unfold cut_triple_unit cut_tri_scale signM predictionTheta signH signB signm signRstar lengthScale
    dsimp only
    split_ifs <;> positivity
  · intro p
    exact (H p.1 p.2).2

end RieszChaos.ProofsB
