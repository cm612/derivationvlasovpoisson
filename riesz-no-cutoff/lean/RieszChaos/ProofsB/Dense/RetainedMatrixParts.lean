module

public import RieszChaos.ProofsB.Dense.RetainedGridIndex

/-! # The off-diagonal and same-group sums are exactly matrix blocks -/

@[expose] public section
namespace RieszChaos.ProofsB
open Matrix

/-- Cross and diagonal blocks in the *same* retained principal matrix
give exactly the two phase-centre pair sums used by the geometric
estimates. -/
theorem dense_retained_matrix_parts (C : Finset Phase) (J : Phase→Phase→ℝ)
    (side : Phase→Bool) :
    let Y : RieszChaos.Proofs.Mat (Fintype.card {x // x∈C}) :=
      fun i j=>-J (denseRetainedCen C i) (denseRetainedCen C j)
    let Z := RieszChaos.Proofs.denseOffDiag Y (side ∘ denseRetainedCen C)
    matrixHSSq Z = ∑ q ∈ (C ×ˢ C).filter (fun p=>side p.1≠side p.2),(J q.1 q.2)^2 ∧
      matrixHSSq (Y-Z) = ∑ q ∈ (C ×ˢ C).filter (fun p=>side p.1=side p.2),(J q.1 q.2)^2 := by
  classical
  intro Y Z
  have hf (P : Phase→Phase→Prop) [∀ a b,Decidable (P a b)] :
      (∑ q ∈ (C ×ˢ C).filter (fun p=>P p.1 p.2),(J q.1 q.2)^2) =
        ∑ i, ∑ j, if P (denseRetainedCen C i) (denseRetainedCen C j) then
          (J (denseRetainedCen C i) (denseRetainedCen C j))^2 else 0 := by
    let H (a b : Phase) := if P a b then (J a b)^2 else 0
    rw [Finset.sum_filter,Finset.sum_product]
    change (∑ a∈C,∑ b∈C,H a b) = _
    rw [dense_sum_retained_centres C (fun a=>∑ b∈C,H a b)]
    exact Finset.sum_congr rfl fun i _=>dense_sum_retained_centres C (H (denseRetainedCen C i))
  constructor
  · rw [hf (fun a b=>side a≠side b)]
    unfold matrixHSSq
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : side (denseRetainedCen C i)=side (denseRetainedCen C j) <;>
      simp [Matrix.sub_apply,Y,Z,RieszChaos.Proofs.denseOffDiag,h]
  · rw [hf (fun a b=>side a=side b)]
    unfold matrixHSSq
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change ((Y-Z) i j)^2 = _
    rw [Matrix.sub_apply]
    by_cases h : side (denseRetainedCen C i)=side (denseRetainedCen C j) <;>
      simp [Matrix.sub_apply,Y,Z,RieszChaos.Proofs.denseOffDiag,h]

end RieszChaos.ProofsB
