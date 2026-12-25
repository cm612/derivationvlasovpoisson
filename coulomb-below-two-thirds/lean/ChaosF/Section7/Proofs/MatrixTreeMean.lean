module
public import ChaosF.Level1.Proofs.TreeMean
public import ChaosF.Section7.Proofs.MatrixProbeTest

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Five distinct marks, with the step matrix attached either to i
or to k and the near price at its far endpoint. Both forests are
ordered trees, so no independence of adjacent edges is asserted. -/
theorem matrix_tree_five_mean {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (A B C D : α→α→ℝ≥0∞)
    (hA : Measurable (Function.uncurry A)) (hB : Measurable (Function.uncurry B))
    (hC : Measurable (Function.uncurry C)) (hD : Measurable (Function.uncurry D))
    (a b c d : ℝ≥0∞)
    (ha : ∀ x,∫⁻ y,A x y ∂μ≤a) (hb : ∀ x,∫⁻ y,B x y ∂μ≤b)
    (hc : ∀ x,∫⁻ y,C x y ∂μ≤c) (hd : ∀ x,∫⁻ y,D x y ∂μ≤d)
    (third : Bool) :
    (∫⁻ w : Fin 5→α,A (w 0) (w 1)*B (w 0) (w 2)*
      C (w (if third then 2 else 0)) (w 3)*D (w 3) (w 4) ∂(Measure.pi fun _ : Fin 5=>μ))≤a*b*c*d := by
  let parent : Fin 4→Fin 5 := ![0,0,(if third then 2 else 0),3]
  have hp (i : Fin 4) : (parent i).val < i.val+1 := by
    cases third <;> fin_cases i <;> decide
  let θ : Fin 4→α→α→ℝ≥0∞ := ![A,B,C,D]
  let v : Fin 4→ℝ≥0∞ := ![a,b,c,d]
  have hθ (i : Fin 4) : Measurable (Function.uncurry (θ i)) := by
    fin_cases i <;> assumption
  have hm (i : Fin 4) (x : α) : ∫⁻ y,θ i x y ∂μ≤v i := by
    fin_cases i <;> first | exact ha x | exact hb x | exact hc x | exact hd x
  have H := tree_mean_bound_proof μ parent hp θ hθ v hm
  simp only [Fin.prod_univ_four,parent,θ,v,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three] at H
  exact H

/-- Three distinct marks for the unweighted-in-the-step triple budget. -/
theorem matrix_tree_three_mean {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (A B : α→α→ℝ≥0∞)
    (hA : Measurable (Function.uncurry A)) (hB : Measurable (Function.uncurry B))
    (a b : ℝ≥0∞) (ha : ∀ x,∫⁻ y,A x y ∂μ≤a) (hb : ∀ x,∫⁻ y,B x y ∂μ≤b) :
    (∫⁻ w : Fin 3→α,A (w 0) (w 1)*B (w 0) (w 2) ∂(Measure.pi fun _ : Fin 3=>μ))≤a*b := by
  let parent : Fin 2→Fin 3 := ![0,0]
  have hp (i : Fin 2) : (parent i).val < i.val+1 := by fin_cases i <;> decide
  let θ : Fin 2→α→α→ℝ≥0∞ := ![A,B]
  let v : Fin 2→ℝ≥0∞ := ![a,b]
  have hθ (i : Fin 2) : Measurable (Function.uncurry (θ i)) := by fin_cases i <;> assumption
  have hm (i : Fin 2) (x : α) : ∫⁻ y,θ i x y ∂μ≤v i := by fin_cases i <;> first | exact ha x | exact hb x
  have H := tree_mean_bound_proof μ parent hp θ hθ v hm
  simpa [Fin.prod_univ_two,parent,θ,v] using H

end ChaosF.Proofs
