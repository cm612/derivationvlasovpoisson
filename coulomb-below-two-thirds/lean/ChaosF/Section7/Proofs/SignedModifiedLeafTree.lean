module
public import ChaosF.Section7.Proofs.SignedIntegrateLeaf

@[expose] public section
namespace ChaosF.S7
open MeasureTheory
open scoped ENNReal

/-- A repeated-source leaf can depend on additional fixed marks.
Once its conditional mixed moment is bounded, the remaining edges
are integrated at the ordinary tree rates. -/
theorem signed_modified_leaf_tree {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {m : ℕ}
    (parent : Fin m → Fin (m+1)) (hp : ∀ i, (parent i).val < i.val+1)
    (θ : Fin m → α → α → ℝ≥0∞) (hθ : ∀ i, Measurable (Function.uncurry (θ i)))
    (C : Fin m → ℝ≥0∞) (hC : ∀ i x, ∫⁻ y, θ i x y ∂μ ≤ C i)
    (w : α → ℝ≥0∞) (hw : Measurable w)
    (X : (Fin (m+2) → α) → ℝ≥0∞) (hX : Measurable X)
    (Y : (Fin (m+1) → α) → α → ℝ≥0∞) (hY : ∀ z, Measurable (Y z))
    (D : ℝ≥0∞) (hD : ∀ z, ∫⁻ t, Y z t ∂μ ≤ D)
    (hXY : ∀ z t, X (Fin.insertNth (Fin.last (m+1)) t z) ≤
      (w (z 0)*(∏ i, θ i (z (parent i)) (z i.succ)))*Y z t) :
    (∫⁻ z, X z ∂(Measure.pi fun _ : Fin (m+2) => μ)) ≤
      D*((∫⁻ x, w x ∂μ)*(∏ i, C i)) := by
  let g := fun z : Fin (m+1) → α => w (z 0)*(∏ i, θ i (z (parent i)) (z i.succ))
  have hg : Measurable g :=
    (hw.comp (measurable_pi_apply _)).mul (Finset.measurable_prod _ (fun i _ => by
      change Measurable (Function.uncurry (θ i) ∘ fun z : Fin (m+1) → α => (z (parent i),z i.succ))
      exact (hθ i).comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))))
  exact (signed_integrate_weighted_leaf μ (Fin.last (m+1)) X hX g hg Y hY D
    (fun t z => hXY z t) hD).trans (by
      apply mul_le_mul_of_nonneg_left _ bot_le
      exact signed_tree_root_mean μ w hw parent hp θ hθ C hC)

end ChaosF.S7
