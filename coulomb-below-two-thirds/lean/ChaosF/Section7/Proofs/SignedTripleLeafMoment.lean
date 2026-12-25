module

public import ChaosF.Section7.Proofs.SignedIntegrateLeaf
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
namespace ChaosF.S7
open MeasureTheory
open scoped ENNReal

/-- The two-mark remainder after a repeated source has been integrated
out of a three-label tree. Its remaining edge is still integrated at
the ordinary one-mark cost. -/
theorem signed_triple_leaf_moment {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : (Fin 3 → α) → ℝ≥0∞) (hf : Measurable f)
    (g : α → α → ℝ≥0∞) (hg : Measurable (Function.uncurry g))
    (H : α → α → α → ℝ≥0∞) (hH : ∀ x y, Measurable (H x y))
    (B C : ℝ≥0∞)
    (hfactor : ∀ x y z, f ![x,y,z] ≤ g x y*H x y z)
    (hmean : ∀ x y, (∫⁻ z, H x y z ∂μ) ≤ C)
    (hrow : ∀ x, (∫⁻ y, g x y ∂μ) ≤ B) :
    (∫⁻ Z, f Z ∂(Measure.pi fun _ : Fin 3 => μ)) ≤ C*B := by
  let g' := fun Z : Fin 2 → α => g (Z 0) (Z 1)
  have hg' : Measurable g' := by
    change Measurable (Function.uncurry g ∘ fun Z : Fin 2 → α => (Z 0,Z 1))
    exact hg.comp ((measurable_pi_apply (0 : Fin 2)).prodMk (measurable_pi_apply (1 : Fin 2)))
  have he (z : α) (Z : Fin 2 → α) : Fin.insertNth (Fin.last 2) z Z = ![Z 0,Z 1,z] := by
    funext i
    have hlast := Fin.insertNth_apply_same (α:=fun _ : Fin 3 => α) (Fin.last 2) z Z
    have h₀ := Fin.insertNth_apply_succAbove (α:=fun _ : Fin 3 => α) (Fin.last 2) z Z (0:Fin 2)
    have h₁ := Fin.insertNth_apply_succAbove (α:=fun _ : Fin 3 => α) (Fin.last 2) z Z (1:Fin 2)
    fin_cases i <;> first | exact hlast | exact h₀ | exact h₁
  have hG : (∫⁻ Z, g' Z ∂(Measure.pi fun _ : Fin 2 => μ)) ≤ B := by
    have h := signed_integrate_leaf μ (Fin.last 1) g' hg' (fun _ : Fin 1 → α => 1)
      measurable_const B (fun Z => by
        have he' (z : α) : g' (Fin.insertNth (Fin.last 1) z Z) = g (Z 0) z := by
          unfold g'
          have h0 := Fin.insertNth_apply_succAbove (α:=fun _ : Fin 2 => α) (Fin.last 1) z Z (0:Fin 1)
          have h1 := Fin.insertNth_apply_same (α:=fun _ : Fin 2 => α) (Fin.last 1) z Z
          change Fin.insertNth (α:=fun _ : Fin 2 => α) (Fin.last 1) z Z (0:Fin 2)=Z 0 at h0
          change Fin.insertNth (α:=fun _ : Fin 2 => α) (Fin.last 1) z Z (1:Fin 2)=z at h1
          rw [h0,h1]
        simp_rw [he']
        simpa using hrow (Z 0))
    simpa using h
  refine (signed_integrate_weighted_leaf μ (Fin.last 2) f hf g' hg'
      (fun Z => H (Z 0) (Z 1)) (fun Z => hH (Z 0) (Z 1)) C ?_
      (fun Z => hmean (Z 0) (Z 1))).trans (by gcongr)
  intro z Z
  rw [he]
  exact hfactor (Z 0) (Z 1) z

end ChaosF.S7
