module

public import RieszChaos.ProofsB.Cut.TrpSymm
public import RieszChaos.ProofsB.Cut.TwoVisitSwitch

@[expose] public section
namespace RieszChaos.ProofsB

open scoped BigOperators

/-- A competing visit appears in each of the two orientations of the marked pair. -/
theorem cut_asm_oriented_sum {N : ℕ} (F : Fin N → Fin N → ℝ) :
    (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, F i j) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), (F i j + F j i) := by
  classical
  let I (i : Fin N) := Finset.univ.filter (i < ·)
  let J (i : Fin N) := Finset.univ.filter (· < i)
  have he (i : Fin N) : Finset.univ.erase i = I i ∪ J i := by
    ext j
    simp only [I,J,Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_union,Finset.mem_filter,true_and]
    exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim (fun h => h.ne') (fun h => h.ne)⟩
  have hd (i : Fin N) : Disjoint (I i) (J i) := by
    rw [Finset.disjoint_left]
    intro j hj hk
    exact (Finset.mem_filter.mp hj).2.not_gt (Finset.mem_filter.mp hk).2
  have hswap : (∑ i : Fin N, ∑ j ∈ J i, F i j) =
      ∑ i : Fin N, ∑ j ∈ I i, F j i := by
    dsimp only [I,J]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
  have hsum (i : Fin N) : (∑ j ∈ Finset.univ.erase i, F i j) =
      (∑ j ∈ I i, F i j)+(∑ j ∈ J i, F i j) := by
    rw [he,Finset.sum_union (hd i)]
  simp_rw [hsum,Finset.sum_add_distrib]
  rw [hswap]

set_option maxHeartbeats 450000 in
/-- The E5 ordered statistic is exactly the sum of the two visit factors
of each unordered pair, including its original normalization. -/
theorem cut_asm_triple_factors (D : CutTrial) (n : ℕ) {N : ℕ} (s : ℝ)
    (β : ℝ → ℝ) (Θ : Phase → Phase → ℝ) (Z : Config N) :
    cut_triple D n N s β Θ Z = ((N:ℝ)*signm D.row N)⁻¹ *
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
        ∑ e ∈ cut_twoVisitFactors i j,
          ∫ u in (20*signm D.row N)..signH D.row N, β u*cut_raw D n N s i j u Z *
            Θ (Z (cut_twoVisitMark i j e.2)) (Z e.1) := by
  let F (i j : Fin N) := ∑ k ∈ predictionIndexSet i j,
    ∫ u in (20*signm D.row N)..signH D.row N, β u*cut_raw D n N s i j u Z*Θ (Z i) (Z k)
  unfold cut_triple
  change ((N:ℝ)*signm D.row N)⁻¹ * (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, F i j) = _
  rw [cut_asm_oriented_sum F]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold cut_twoVisitFactors
  rw [Finset.sum_product]
  simp only [Fintype.sum_bool,cut_twoVisitMark,Bool.false_eq_true,ite_false,ite_true,
    Finset.sum_add_distrib]
  unfold F
  rw [cut_triple_index_symm j i]
  simp_rw [cut_triple_raw_symm D n N s j i]
  exact add_comm _ _

end RieszChaos.ProofsB
