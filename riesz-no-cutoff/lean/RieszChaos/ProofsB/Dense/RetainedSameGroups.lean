module

public import RieszChaos.ProofsB.Dense.RetainedVelocityCells

/-! # The two-group trace contains only the two same-velocity blocks -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set

/-- At the chosen aperture, the retained union's same-side filter
contains precisely the two same-group products. -/
theorem dense_retained_same_groups (C : Finset Phase) (v w : Pos) {ξ : ℝ}
    (hξ : ξ≤1/8) (hsep : 1≤‖v-w‖)
    (F : Phase×Phase→ℝ) :
    let V := denseVelocityGroup C v ξ
    let W := denseVelocityGroup C w ξ
    (∑ q∈((V∪W) ×ˢ (V∪W)).filter (fun p=>denseVelocitySide v ξ p.1=denseVelocitySide v ξ p.2),F q) =
      (∑ q∈V ×ˢ V,F q)+(∑ q∈W ×ˢ W,F q) := by
  classical
  intro V W
  have hv (z : Phase) (hz : z∈V) : denseVelocitySide v ξ z=true := by
    have h := (Finset.mem_filter.mp hz).2
    exact if_pos (by linarith [norm_nonneg (z.2-v)])
  have hw (z : Phase) (hz : z∈W) : denseVelocitySide v ξ z=false := by
    have h := (Finset.mem_filter.mp hz).2
    apply if_neg
    intro hn
    have H := norm_add_le (v-z.2) (z.2-w)
    rw [sub_add_sub_cancel,norm_sub_rev v z.2] at H
    linarith
  have hd : Disjoint (V ×ˢ V) (W ×ˢ W) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    have h₁ := hv q.1 (Finset.mem_product.mp hq).1
    have h₂ := hw q.1 (Finset.mem_product.mp hq').1
    exact (by decide : true ≠ false) (h₁.symm.trans h₂)
  have he : (((V∪W) ×ˢ (V∪W)).filter
      (fun p=>denseVelocitySide v ξ p.1=denseVelocitySide v ξ p.2)) = (V ×ˢ V) ∪ (W ×ˢ W) := by
    ext q
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_union]
    constructor
    · rintro ⟨⟨h₁|h₁,h₂|h₂⟩,h⟩
      · exact Or.inl ⟨h₁,h₂⟩
      · rw [hv _ h₁,hw _ h₂] at h
        cases h
      · rw [hw _ h₁,hv _ h₂] at h
        cases h
      · exact Or.inr ⟨h₁,h₂⟩
    · rintro (⟨h₁,h₂⟩|⟨h₁,h₂⟩)
      · exact ⟨⟨Or.inl h₁,Or.inl h₂⟩,(hv _ h₁).trans (hv _ h₂).symm⟩
      · exact ⟨⟨Or.inr h₁,Or.inr h₂⟩,(hw _ h₁).trans (hw _ h₂).symm⟩
  rw [he,Finset.sum_union hd]

end RieszChaos.ProofsB
