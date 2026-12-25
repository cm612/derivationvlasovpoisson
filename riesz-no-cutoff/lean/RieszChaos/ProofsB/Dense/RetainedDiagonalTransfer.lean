module

public import RieszChaos.ProofsB.Dense.RetainedSameGroups
public import RieszChaos.ProofsB.Dense.RetainedGridIndex

/-! # The bounded omitted-core error transfers to the retained diagonal -/

@[expose] public section
namespace RieszChaos.ProofsB

/-- If the two regularized groups have small squared sums, any
full-grid error with bounded squared Frobenius cost preserves the
logarithmic diagonal estimate on the selected grid. -/
theorem dense_retained_diagonal_transfer (R : ℝ) (m : ℕ) (v w : Pos) {ξ A₁ A₂ E : ℝ}
    (hξ : ξ≤1/8) (hsep : 1≤‖v-w‖) (J K Q : Phase→Phase→ℝ)
    (hadd : ∀ a∈tbCentres R m,∀ b∈tbCentres R m,J a b=K a b+Q a b)
    (herr : matrixHSSq (fun i j=>Q (tbCen R m i) (tbCen R m j))≤E) :
    let C := tbCentres R m
    let V := denseVelocityGroup C v ξ
    let W := denseVelocityGroup C w ξ
    (∑ q∈V ×ˢ V,(K q.1 q.2)^2)≤A₁ →
    (∑ q∈W ×ˢ W,(K q.1 q.2)^2)≤A₂ →
    (∑ q ∈ ((V∪W) ×ˢ (V∪W)).filter (fun p=>denseVelocitySide v ξ p.1=denseVelocitySide v ξ p.2),
       (J q.1 q.2)^2) ≤ 2*(A₁+A₂+E) := by
  classical
  intro C V W hV hW
  let I := ((V∪W) ×ˢ (V∪W)).filter (fun p=>denseVelocitySide v ξ p.1=denseVelocitySide v ξ p.2)
  have hsub : I⊆C ×ˢ C := by
    intro p hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hbase : V∪W⊆C := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    exact Finset.mem_product.mpr ⟨hbase ha,hbase hb⟩
  have hK : (∑ q∈I,(K q.1 q.2)^2)≤A₁+A₂ :=
    (dense_retained_same_groups C v w hξ hsep (fun q=>(K q.1 q.2)^2)).le.trans
      (add_le_add hV hW)
  have hQ : (∑ q∈I,(Q q.1 q.2)^2)≤E := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _=>sq_nonneg _)).trans ?_
    rw [Finset.sum_product, dense_sum_retained_centres C]
    have h (i : Fin (Fintype.card {x // x∈C})) :
        (∑ b∈C,(Q (tbCen R m i) b)^2) = ∑ j,(Q (tbCen R m i) (tbCen R m j))^2 :=
      dense_sum_retained_centres C _
    change (∑ i,∑ b∈C,(Q (tbCen R m i) b)^2)≤E
    simpa only [← h,matrixHSSq] using herr
  calc
    ∑ q∈I,(J q.1 q.2)^2 ≤ ∑ q∈I,2*((K q.1 q.2)^2+(Q q.1 q.2)^2) := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp (hsub hq)
      rw [hadd _ ha _ hb]
      nlinarith only [sq_nonneg (K q.1 q.2-Q q.1 q.2)]
    _ ≤ 2*(A₁+A₂+E) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add hK hQ) (by norm_num)

end RieszChaos.ProofsB
