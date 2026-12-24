module

public import ChaosF.Section7.Proofs.SignedRootMean
public import ChaosF.Section6.Proofs.CoarseTupleTest

@[expose] public section
namespace ChaosF.S7
open MeasureTheory Set ChaosF.Proofs
open scoped ENNReal

/-- Finite-tree product with the placement mark restricted to a test set. -/
noncomputable def signedTreeTest {α : Type*} {m : ℕ}
    (parent : Fin m → Fin (m+1)) (f : Fin m → α → α → ℝ)
    (V : Set α) (Z : Fin (m+1) → α) : ℝ := by
  classical
  exact if Z 0 ∈ V then ∏ i, f i (Z (parent i)) (Z i.succ) else 0

theorem signed_tree_test_meas {α : Type*} [MeasurableSpace α] {m : ℕ}
    (parent : Fin m → Fin (m+1)) (f : Fin m → α → α → ℝ)
    (hf : ∀ i, Measurable (Function.uncurry (f i))) {V : Set α} (hV : MeasurableSet V) :
    Measurable (signedTreeTest parent f V) := by
  classical
  unfold signedTreeTest
  apply Measurable.ite (measurable_pi_apply 0 hV) _ measurable_const
  exact Finset.measurable_prod _ (fun i _ => by
    change Measurable (Function.uncurry (f i) ∘ fun Z : Fin (m+1) → α => (Z (parent i), Z i.succ))
    exact (hf i).comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _)))

theorem signed_tree_test_cap {α : Type*} {m : ℕ}
    (parent : Fin m → Fin (m+1)) (f : Fin m → α → α → ℝ) (B : Fin m → ℝ)
    (hB : ∀ i, 0 ≤ B i) (hcap : ∀ i x y, 0 ≤ f i x y ∧ f i x y ≤ B i)
    (V : Set α) (Z : Fin (m+1) → α) :
    0 ≤ signedTreeTest parent f V Z ∧ signedTreeTest parent f V Z ≤ ∏ i, B i := by
  unfold signedTreeTest
  split_ifs
  · exact ⟨Finset.prod_nonneg fun i _ => (hcap i _ _).1, Finset.prod_le_prod₀
      (fun i _ => (hcap i _ _).1) fun i _ => (hcap i _ _).2⟩
  · exact ⟨le_rfl,Finset.prod_nonneg fun i _ => hB i⟩

theorem signed_tree_test_mean {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {m : ℕ} (parent : Fin m → Fin (m+1))
    (hparent : ∀ i, (parent i).val < i.val+1) (f : Fin m → α → α → ℝ)
    (hf : ∀ i, Measurable (Function.uncurry (f i)))
    (B M : Fin m → ℝ) (hB : ∀ i, 0 ≤ B i) (hM : ∀ i, 0 ≤ M i)
    (hcap : ∀ i x y, 0 ≤ f i x y ∧ f i x y ≤ B i)
    (hmean : ∀ i x, ∫⁻ y, ENNReal.ofReal (f i x y) ∂μ ≤ ENNReal.ofReal (M i))
    {V : Set α} (hV : MeasurableSet V) :
    ∫ Z, signedTreeTest parent f V Z ∂(Measure.pi fun _ : Fin (m+1) => μ) ≤
      (μ V).toReal * ∏ i, M i := by
  classical
  let ν := Measure.pi fun _ : Fin (m+1) => μ
  let g := signedTreeTest parent f V
  let w := V.indicator (1 : α → ℝ≥0∞)
  let θ := fun i x y => ENNReal.ofReal (f i x y)
  have hm : Measurable g := signed_tree_test_meas parent f hf hV
  have hg := signed_tree_test_cap parent f B hB hcap V
  have hgi : Integrable g ν := Integrable.of_bound hm.aestronglyMeasurable _
    (Filter.Eventually.of_forall fun Z => by rw [Real.norm_of_nonneg (hg Z).1]; exact (hg Z).2)
  have hw : Measurable w := measurable_const.indicator hV
  have hθ (i) : Measurable (Function.uncurry (θ i)) := ENNReal.measurable_ofReal.comp (hf i)
  have hh := signed_tree_root_mean μ w hw parent hparent θ hθ
    (fun i => ENNReal.ofReal (M i)) hmean
  have hprod (Z : Fin (m+1) → α) :
      w (Z 0) * (∏ i, θ i (Z (parent i)) (Z i.succ)) = ENNReal.ofReal (g Z) := by
    by_cases hZ : Z 0 ∈ V
    · simp only [w,indicator_of_mem hZ,Pi.one_apply,one_mul,g,signedTreeTest,if_pos hZ,θ]
      exact (ENNReal.ofReal_prod_of_nonneg fun i _ => (hcap i _ _).1).symm
    · simp [w,g,signedTreeTest,hZ]
  simp_rw [hprod] at hh
  rw [show (∫⁻ z, w z ∂μ) = μ V from lintegral_indicator_one hV,
    ←ENNReal.ofReal_prod_of_nonneg (fun i _ => hM i)] at hh
  rw [←ENNReal.ofReal_toReal (measure_ne_top μ V),←ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hh
  change (∫⁻ Z, ENNReal.ofReal (g Z) ∂ν) ≤ _ at hh
  rw [←ofReal_integral_eq_lintegral_ofReal hgi (Filter.Eventually.of_forall fun Z => (hg Z).1)] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg
    (Finset.prod_nonneg fun i _ => hM i))).mp hh

end ChaosF.S7
