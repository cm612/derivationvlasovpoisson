module
public import ChaosF.Level1.Proofs.TreeMean
public import ChaosF.MathlibImports

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped ENNReal

theorem coarse_tree_product_real {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {m : ℕ} (parent : Fin m → Fin (m+1)) (hparent : ∀ i, (parent i).val < i.val+1)
    (f : Fin m → α → α → ℝ) (hf : ∀ i, Measurable (Function.uncurry (f i)))
    (B M : Fin m → ℝ) (hB : ∀ i, 0 ≤ B i) (hM : ∀ i, 0 ≤ M i)
    (hcap : ∀ i x y, 0 ≤ f i x y ∧ f i x y ≤ B i)
    (hmean : ∀ i x, ∫⁻ y, ENNReal.ofReal (f i x y) ∂μ ≤ ENNReal.ofReal (M i)) :
    (∫ Z : Fin (m+1) → α, ∏ i : Fin m, f i (Z (parent i)) (Z i.succ) ∂(Measure.pi fun _ : Fin (m+1) => μ)) ≤ ∏ i, M i := by
  classical
  let g := fun Z : Fin (m+1) → α => ∏ i : Fin m, f i (Z (parent i)) (Z i.succ)
  have hg : Measurable g := Finset.measurable_prod _ (fun i _ => by
    change Measurable (Function.uncurry (f i) ∘ fun Z : Fin (m+1) → α => (Z (parent i),Z i.succ))
    exact (hf i).comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))
  have hg0 (Z : Fin (m+1) → α) : 0 ≤ g Z := Finset.prod_nonneg fun i _ => (hcap i _ _).1
  have hgb (Z : Fin (m+1) → α) : g Z ≤ ∏ i, B i :=
    Finset.prod_le_prod₀ (fun i _ => (hcap i _ _).1) fun i _ => (hcap i _ _).2
  let ν := Measure.pi fun _ : Fin (m+1) => μ
  have hgi : Integrable g ν := Integrable.of_bound hg.aestronglyMeasurable _ (Filter.Eventually.of_forall fun Z => by
    rw [Real.norm_of_nonneg (hg0 Z)]; exact hgb Z)
  let θ := fun i x y => ENNReal.ofReal (f i x y)
  have hθ (i : Fin m) : Measurable (Function.uncurry (θ i)) := ENNReal.measurable_ofReal.comp (hf i)
  have h := tree_mean_bound_proof μ parent hparent θ hθ (fun i => ENNReal.ofReal (M i)) hmean
  have hprod (Z : Fin (m+1) → α) : (∏ i, θ i (Z (parent i)) (Z i.succ)) = ENNReal.ofReal (g Z) := by
    unfold θ g
    exact (ENNReal.ofReal_prod_of_nonneg fun i _ => (hcap i _ _).1).symm
  simp_rw [hprod] at h
  rw [←ENNReal.ofReal_prod_of_nonneg (fun i _ => hM i)] at h
  change ∫⁻ Z, ENNReal.ofReal (g Z) ∂ν ≤ _ at h
  rw [←ofReal_integral_eq_lintegral_ofReal hgi (Filter.Eventually.of_forall hg0)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg fun i _ => hM i)).mp h
end ChaosF.Proofs
