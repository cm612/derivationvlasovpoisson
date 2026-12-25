module
public import ChaosF.Section7.Proofs.HatMatrixWeightedJoint
public import ChaosF.Section7.Proofs.MatrixFiveMean
public import ChaosF.Section7.Proofs.MatrixFourMean

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The physical mark reconstructed from its coarse position and
offset. The law of this mark is exactly the reference law. -/
noncomputable def hatMatrixPhysical (N : ℕ) (p : Phase×Pos) : Phase :=
  (p.1.1-scRf N • p.2,p.1.2)

theorem hat_matrix_physical_meas (N : ℕ) : Measurable (hatMatrixPhysical N) := by
  unfold hatMatrixPhysical
  fun_prop

theorem hat_matrix_lift_mean {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure γ) (f : α→β) (g : α→γ)
    (hf : Measurable f) (hg : Measurable g)
    (K : β→γ→ℝ≥0∞) (hK : Measurable (Function.uncurry K))
    (B C : ℝ≥0∞) (hmap : μ.map g≤B • ν) (hrow : ∀ z,∫⁻ w,K z w ∂ν≤C) :
    Measurable (Function.uncurry (fun z w=>K (f z) (g w))) ∧
    ∀ z,∫⁻ w,K (f z) (g w) ∂μ≤B*C := by
  refine ⟨hK.comp ((hf.comp measurable_fst).prodMk (hg.comp measurable_snd)),?_⟩
  intro z
  have h : Measurable (K (f z)) := hK.comp (measurable_const.prodMk measurable_id)
  rw [←lintegral_map h hg]
  refine (lintegral_mono' hmap (le_refl (K (f z)))).trans ?_
  rw [lintegral_smul_measure,smul_eq_mul]
  exact mul_le_mul_right (hrow (f z)) B

theorem hat_matrix_lift_equal_mean {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure γ) (f : α→β) (g : α→γ)
    (hf : Measurable f) (hg : Measurable g)
    (K : β→γ→ℝ≥0∞) (hK : Measurable (Function.uncurry K))
    (C : ℝ≥0∞) (hmap : μ.map g=ν) (hrow : ∀ z,∫⁻ w,K z w ∂ν≤C) :
    Measurable (Function.uncurry (fun z w=>K (f z) (g w))) ∧
    ∀ z,∫⁻ w,K (f z) (g w) ∂μ≤C := by
  have H := hat_matrix_lift_mean μ ν f g hf hg K hK 1 C (by rw [hmap,one_smul]) hrow
  simpa only [one_mul] using H

/-- A mixed augmented-mark tree: the fine edge is on coarse marks;
the three untouched auxiliary edges use the exact reconstructed
physical marks. Thus the ordinary physical row means are retained. -/
theorem hat_matrix_five_tree_mean {N : ℕ} (μ : Measure (Phase×Pos)) [IsProbabilityMeasure μ]
    (ν : Measure Phase) (D : ℝ≥0∞)
    (hh : μ.map Prod.fst≤D • ν) (hp : μ.map (hatMatrixPhysical N)=ν)
    (A B C E : Phase→Phase→ℝ≥0∞)
    (hA : Measurable (Function.uncurry A)) (hB : Measurable (Function.uncurry B))
    (hC : Measurable (Function.uncurry C)) (hE : Measurable (Function.uncurry E))
    (a b c e : ℝ≥0∞)
    (ha : ∀ x,∫⁻ y,A x y ∂ν≤a) (hb : ∀ x,∫⁻ y,B x y ∂ν≤b)
    (hc : ∀ x,∫⁻ y,C x y ∂ν≤c) (he : ∀ x,∫⁻ y,E x y ∂ν≤e) (third : Bool) :
    let f := hatMatrixPhysical N
    (∫⁻ w : Fin 5→Phase×Pos,A (w 0).1 (w 1).1*B (f (w 0)) (f (w 2))*
      C (f (w (if third then 2 else 0))) (f (w 3))*E (f (w 3)) (f (w 4))
      ∂(Measure.pi fun _ : Fin 5=>μ))≤(D*a)*b*c*e := by
  intro f
  obtain ⟨hAm,hAr⟩ := hat_matrix_lift_mean μ ν Prod.fst Prod.fst measurable_fst measurable_fst A hA D a hh ha
  obtain ⟨hBm,hBr⟩ := hat_matrix_lift_equal_mean μ ν f f (hat_matrix_physical_meas N) (hat_matrix_physical_meas N) B hB b hp hb
  obtain ⟨hCm,hCr⟩ := hat_matrix_lift_equal_mean μ ν f f (hat_matrix_physical_meas N) (hat_matrix_physical_meas N) C hC c hp hc
  obtain ⟨hEm,hEr⟩ := hat_matrix_lift_equal_mean μ ν f f (hat_matrix_physical_meas N) (hat_matrix_physical_meas N) E hE e hp he
  exact matrix_tree_five_mean μ _ _ _ _ hAm hBm hCm hEm _ _ _ _ hAr hBr hCr hEr third

theorem hat_matrix_three_tree_mean {N : ℕ} (μ : Measure (Phase×Pos)) [IsProbabilityMeasure μ]
    (ν : Measure Phase) (D : ℝ≥0∞) (hh : μ.map Prod.fst≤D • ν)
    (hp : μ.map (hatMatrixPhysical N)=ν)
    (A B : Phase→Phase→ℝ≥0∞) (hA : Measurable (Function.uncurry A)) (hB : Measurable (Function.uncurry B))
    (a b : ℝ≥0∞) (ha : ∀ x,∫⁻ y,A x y ∂ν≤a) (hb : ∀ x,∫⁻ y,B x y ∂ν≤b) :
    let f := hatMatrixPhysical N
    (∫⁻ w : Fin 3→Phase×Pos,A (w 0).1 (w 1).1*B (f (w 0)) (f (w 2))
      ∂(Measure.pi fun _ : Fin 3=>μ))≤(D*a)*b := by
  intro f
  obtain ⟨hAm,hAr⟩ := hat_matrix_lift_mean μ ν Prod.fst Prod.fst measurable_fst measurable_fst A hA D a hh ha
  obtain ⟨hBm,hBr⟩ := hat_matrix_lift_equal_mean μ ν f f (hat_matrix_physical_meas N) (hat_matrix_physical_meas N) B hB b hp hb
  exact matrix_tree_three_mean μ _ _ hAm hBm _ _ hAr hBr

/-- The four-label partner edge stays on the physical partner, while
the encounter edge has its varied receiver at the coarse mark. -/
theorem hat_matrix_four_tree_mean {N : ℕ} (μ : Measure (Phase×Pos)) [IsProbabilityMeasure μ]
    (ν : Measure Phase) (D : ℝ≥0∞) (hh : μ.map Prod.fst≤D • ν)
    (hp : μ.map (hatMatrixPhysical N)=ν)
    (A B E : Phase→Phase→ℝ≥0∞)
    (hA : Measurable (Function.uncurry A)) (hB : Measurable (Function.uncurry B))
    (hE : Measurable (Function.uncurry E)) (a b e : ℝ≥0∞)
    (ha : ∀ x,∫⁻ y,A x y ∂ν≤a) (hb : ∀ x,∫⁻ y,B x y ∂ν≤b) (he : ∀ x,∫⁻ y,E x y ∂ν≤e) :
    let f := hatMatrixPhysical N
    (∫⁻ w : Fin 4→Phase×Pos,A (w 0).1 (w 1).1*B (w 1).1 (f (w 2))*E (f (w 0)) (f (w 3))
      ∂(Measure.pi fun _ : Fin 4=>μ))≤(D*a)*b*e := by
  intro f
  obtain ⟨hAm,hAr⟩ := hat_matrix_lift_mean μ ν Prod.fst Prod.fst measurable_fst measurable_fst A hA D a hh ha
  obtain ⟨hBm,hBr⟩ := hat_matrix_lift_equal_mean μ ν Prod.fst f measurable_fst (hat_matrix_physical_meas N) B hB b hp hb
  obtain ⟨hEm,hEr⟩ := hat_matrix_lift_equal_mean μ ν f f (hat_matrix_physical_meas N) (hat_matrix_physical_meas N) E hE e hp he
  exact matrix_tree_four_mean μ _ _ _ hAm hBm hEm _ _ _ hAr hBr hEr

end ChaosF.Proofs
