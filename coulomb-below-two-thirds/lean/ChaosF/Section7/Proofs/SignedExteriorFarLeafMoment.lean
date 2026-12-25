module
public import ChaosF.Section7.Proofs.SignedTreeMixedLastLeaf
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
namespace ChaosF.S7
open MeasureTheory
open scoped ENNReal

/-- When the exterior label is one of the impulse endpoints, integrate
that label last along its suffix. The direction of the original impulse
can be reversed only because its clipped norm is symmetric. -/
theorem signed_exterior_far_leaf_moment {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (J H B X : α → α → ℝ≥0∞)
    (hJ : Measurable (Function.uncurry J)) (hB : Measurable (Function.uncurry B))
    (hH : Measurable (Function.uncurry H)) (hX : Measurable (Function.uncurry X))
    (hSym : ∀ x y,X x y=X y x) (j b u : ℝ≥0∞)
    (hJ₁ : ∀ x, ∫⁻ z,J x z ∂μ ≤ j) (hB₁ : ∀ x, ∫⁻ z,B x z ∂μ ≤ b)
    (hHU : ∀ x y, ∫⁻ z,H x z*X y z ∂μ ≤ u)
    (a : Bool) (r s : Fin 5) (hrs : r≠s) (hFar : r=4 ∨ s=4) :
    (∫⁻ z : Fin 5 → α,
      J (z 0) (z 1)*J (z 2) (z 3)*H (z 0) (z 4)*B (z (if a then 1 else 0)) (z 2)*X (z r) (z s)
        ∂(Measure.pi fun _ : Fin 5 => μ)) ≤ j*j*b*u := by
  let parent : Fin 3 → Fin 4 := ![0,(if a then 1 else 0),2]
  let θ : Fin 3 → α→α→ℝ≥0∞ := ![J,B,J]
  let C : Fin 3 → ℝ≥0∞ := ![j,b,j]
  have hp (i) : (parent i).val < i.val+1 := by cases a <;> fin_cases i <;> decide
  have hθ (i) : Measurable (Function.uncurry (θ i)) := by fin_cases i; exacts [hJ,hB,hJ]
  have hC (i : Fin 3) (x) : ∫⁻ y, θ i x y ∂μ ≤ C i := by fin_cases i; exacts [hJ₁ x,hB₁ x,hJ₁ x]
  let ν := Measure.pi fun _ : Fin 5 => μ
  let f := fun r s (z : Fin 5 → α) =>
    J (z 0) (z 1)*J (z 2) (z 3)*H (z 0) (z 4)*B (z (if a then 1 else 0)) (z 2)*X (z r) (z s)
  have h4 (k : Fin 5) (hk : k≠4) : (∫⁻ z,f k 4 z ∂ν) ≤ j*j*b*u := by
    have hkl : k.val < 4 := by
      have hlt := k.isLt
      by_contra hn
      exact hk (Fin.ext (by omega))
    let i : Fin 4 := ⟨k.val,hkl⟩
    have hi : i.castSucc=k := Fin.ext rfl
    have hh := signed_tree_mixed_last_leaf μ parent hp θ hθ C hC H X hH hX u hHU 0 i
    have hg : (∫⁻ z : Fin 5 → α,
        J (z 0) (z 1)*B (z (if a then 1 else 0)) (z 2)*J (z 2) (z 3)*
          (H (z 0) (z 4)*X (z k) (z 4)) ∂ν) ≤ j*b*j*u := by
      simp only [Fin.prod_univ_three,hi] at hh
      cases a <;> exact hh
    refine (le_of_eq (lintegral_congr (fun z => ?_))).trans (hg.trans_eq (by ac_rfl))
    unfold f
    ac_rfl
  change (∫⁻ z,f r s z ∂ν) ≤ _
  rcases hFar with rfl|rfl
  · exact (le_of_eq (lintegral_congr (fun z => by unfold f; rw [hSym (z 4) (z s)]))).trans (h4 s hrs.symm)
  · exact h4 r hrs

end ChaosF.S7
