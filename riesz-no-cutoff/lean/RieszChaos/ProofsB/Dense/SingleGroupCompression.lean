module

public import RieszChaos.ProofsB.Dense.RetainedCellEnvelope

/-! # Compression of one actual retained same-velocity group -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric MeasureTheory
open scoped ENNReal

/-- Transfer the real L² budget on the union of the cells to the
squared Frobenius sum in one group with no grid-size factor. -/
theorem dense_single_group_compression (μ : Measure Phase) [IsFiniteMeasure μ]
    {m : ℕ} (hm : 0 < m) (R : ℝ) (C : Finset Phase) (hC : C⊆tbCentres R m)
    (J : Phase×Phase→ℝ) (hJ : Measurable J) {B L : ℝ} (hB : 0≤B) (hL : 0≤L)
    (hDen : ∀ a∈C,0≤tbDen μ m a ∧ tbDen μ m a≤B)
    (hA : (∫⁻ p in denseRetainedCellEnvelope C m,ENNReal.ofReal (J p^2) ∂(μ.prod μ))≤ENNReal.ofReal L) :
    ∑ q ∈ C ×ˢ C, (∫ p : Phase×Phase,bumpAt m q.1 p.1*bumpAt m q.2 p.2*J p ∂(μ.prod μ))^2 ≤
      B^2*L := by
  classical
  have hU (a : Phase) (ha : a∈C) (b : Phase) (hb : b∈C) :
      ball a (1/(2*(m:ℝ))) ×ˢ ball b (1/(2*(m:ℝ))) ⊆ denseRetainedCellEnvelope C m := by
    intro p hp
    exact mem_iUnion₂.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,hp⟩
  have hD (a : Phase) (ha : a∈C) (b : Phase) (hb : b∈C) :
      ENNReal.ofReal (tbDen μ m a*tbDen μ m b)≤ENNReal.ofReal (B^2) :=
    ENNReal.ofReal_le_ofReal (by rw [pow_two]; exact mul_le_mul (hDen a ha).2 (hDen b hb).2 (hDen b hb).1 hB)
  have h := dense_retained_grid_diagonal_compression μ hm R C hC (fun _=>true) J hJ
    (fun a ha b hb _=>hU a ha b hb) hD
  have h' := h.trans (mul_le_mul' le_rfl hA)
  rw [← ENNReal.ofReal_mul (sq_nonneg _)] at h'
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) hL)).mp
  simpa only [Finset.filter_true] using h'

end RieszChaos.ProofsB
