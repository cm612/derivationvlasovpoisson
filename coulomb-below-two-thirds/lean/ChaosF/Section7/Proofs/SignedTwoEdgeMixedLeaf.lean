module
public import ChaosF.Section7.Proofs.SignedModifiedLeafTree

@[expose] public section
namespace ChaosF.S7
open MeasureTheory
open scoped ENNReal

/-- A mixed leaf can be anchored at any retained mark, not just at
the root of the remaining two-edge tree. -/
theorem signed_two_edge_mixed_leaf {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (parent : Fin 2 → Fin 3) (hpar : ∀ i, (parent i).val < i.val+1)
    (f : Fin 2 → α → α → ℝ≥0∞) (hf : ∀ j, Measurable (Function.uncurry (f j)))
    (C : Fin 2 → ℝ≥0∞) (hC : ∀ j x, ∫⁻ y, f j x y ∂μ ≤ C j)
    (E X : α → α → ℝ≥0∞)
    (hE : Measurable (Function.uncurry E)) (hX : Measurable (Function.uncurry X))
    (c : ℝ≥0∞) (hMix : ∀ x y, ∫⁻ z, E x z*X y z ∂μ ≤ c) (a r : Fin 3) :
    ∫⁻ z : Fin 4 → α,
      (∏ j : Fin 2, f j (z (parent j).castSucc) (z j.succ.castSucc))*
        (E (z a.castSucc) (z 3)*X (z r.castSucc) (z 3))
      ∂(Measure.pi fun _ : Fin 4 => μ) ≤ (∏ j, C j)*c := by
  let Z := fun z : Fin 4 → α =>
    (∏ j : Fin 2, f j (z (parent j).castSucc) (z j.succ.castSucc))*
      (E (z a.castSucc) (z 3)*X (z r.castSucc) (z 3))
  let Y := fun (z : Fin 3 → α) t => E (z a) t*X (z r) t
  have hPair (g : α→α→ℝ≥0∞) (hg : Measurable (Function.uncurry g)) (i j : Fin 4) :
      Measurable (fun z : Fin 4 → α => g (z i) (z j)) := by
    change Measurable (Function.uncurry g ∘ fun z : Fin 4 → α => (z i,z j))
    exact hg.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  have hZ : Measurable Z :=
    (Finset.measurable_prod _ fun j _ => hPair (f j) (hf j) _ _).mul
      ((hPair E hE _ _).mul (hPair X hX _ _))
  have hY (z) : Measurable (Y z) :=
    (hE.comp (measurable_const.prodMk measurable_id)).mul (hX.comp (measurable_const.prodMk measurable_id))
  refine (signed_modified_leaf_tree μ parent hpar f hf C hC (fun _ => 1) measurable_const Z hZ Y hY c
    (fun z => hMix (z a) (z r)) ?_).trans_eq ?_
  · intro z t
    have hLast : (Fin.last 3 : Fin 4)=3 := rfl
    have hOld (i : Fin 3) : Fin.insertNth (α:=fun _ : Fin 4 => α) (Fin.last 3) t z i.castSucc=z i := by
      rw [←Fin.succAbove_last_apply,Fin.insertNth_apply_succAbove]
    have ht : Fin.insertNth (α:=fun _ : Fin 4 => α) (Fin.last 3) t z 3=t := by
      rw [←hLast,Fin.insertNth_apply_same]
    simp only [Z,Y,hOld,ht,one_mul,le_refl]
  · simp [lintegral_const,measure_univ,mul_comm]

end ChaosF.S7
