module

public import ChaosF.Section7.Proofs.SignedTripleLeafMoment

@[expose] public section
namespace ChaosF.S7
open MeasureTheory
open scoped ENNReal

/-- The four placements of a repeated source in the linear three-mark
row, with the coordinates relabelled to integrate the relevant leaf
last. When the repeated source is the central vertex, first eliminate
its ordinary branch and then integrate the coupled pair. -/
theorem signed_triple_repeated_costs {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (J H X : α → α → ℝ≥0∞)
    (hJ : Measurable (Function.uncurry J)) (hH : Measurable (Function.uncurry H))
    (hX : Measurable (Function.uncurry X))
    (hHsym : ∀ a b, H a b = H b a)
    (j h a b : ℝ≥0∞)
    (hJ₁ : ∀ x, ∫⁻ z, J x z ∂μ ≤ j) (hH₁ : ∀ x, ∫⁻ z, H x z ∂μ ≤ h)
    (hJX : ∀ x y, ∫⁻ z, J x z*X y z ∂μ ≤ a)
    (hHX : ∀ x y, ∫⁻ z, H x z*X y z ∂μ ≤ b) :
    let ν := Measure.pi fun _ : Fin 3 => μ
    (∫⁻ Z, H (Z 0) (Z 1)*(J (Z 0) (Z 2)*X (Z 0) (Z 2)) ∂ν) ≤ a*h ∧
    (∫⁻ Z, J (Z 0) (Z 1)*(H (Z 0) (Z 2)*X (Z 0) (Z 2)) ∂ν) ≤ b*j ∧
    (∫⁻ Z, H (Z 0) (Z 1)*(J (Z 0) (Z 2)*X (Z 1) (Z 2)) ∂ν) ≤ a*h ∧
    (∫⁻ Z, (H (Z 1) (Z 0)*X (Z 0) (Z 1))*J (Z 1) (Z 2) ∂ν) ≤ j*b := by
  let ν := Measure.pi fun _ : Fin 3 => μ
  have hm (F : α → α → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) (i k : Fin 3) :
      Measurable (fun Z : Fin 3 → α => F (Z i) (Z k)) := by
    change Measurable (Function.uncurry F ∘ fun Z : Fin 3 → α => (Z i,Z k))
    exact hF.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k))
  have hm' (F : α → α → ℝ≥0∞) (hF : Measurable (Function.uncurry F)) (x : α) :
      Measurable (F x) := hF.comp (measurable_const.prodMk measurable_id)
  refine ⟨?_,?_,?_,?_⟩
  · exact signed_triple_leaf_moment μ _ ((hm H hH 0 1).mul ((hm J hJ 0 2).mul (hm X hX 0 2)))
      H hH (fun x _ z => J x z*X x z) (fun x _ => (hm' J hJ x).mul (hm' X hX x))
      h a (fun _ _ _ => le_rfl) (fun x _ => hJX x x) hH₁
  · exact signed_triple_leaf_moment μ _ ((hm J hJ 0 1).mul ((hm H hH 0 2).mul (hm X hX 0 2)))
      J hJ (fun x _ z => H x z*X x z) (fun x _ => (hm' H hH x).mul (hm' X hX x))
      j b (fun _ _ _ => le_rfl) (fun x _ => hHX x x) hJ₁
  · exact signed_triple_leaf_moment μ _ ((hm H hH 0 1).mul ((hm J hJ 0 2).mul (hm X hX 1 2)))
      H hH (fun x y z => J x z*X y z) (fun x y => (hm' J hJ x).mul (hm' X hX y))
      h a (fun _ _ _ => le_rfl) hJX hH₁
  · let g := fun x y => H y x*X x y
    have hg : Measurable (Function.uncurry g) := (hH.comp measurable_swap).mul hX
    exact signed_triple_leaf_moment μ _ (((hm H hH 1 0).mul (hm X hX 0 1)).mul (hm J hJ 1 2))
      g hg (fun _ y z => J y z) (fun _ y => hm' J hJ y)
      b j (fun _ _ _ => le_rfl) (fun _ y => hJ₁ y)
      (fun x => by unfold g; simp_rw [hHsym _ x]; exact hHX x x)

end ChaosF.S7
