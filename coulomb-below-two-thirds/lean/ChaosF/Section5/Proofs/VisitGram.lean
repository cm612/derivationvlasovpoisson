module
public import ChaosF.Section5.Proofs.CanonLists

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Filter CoulombCutoff RepulsiveChaos
open scoped ENNReal

noncomputable def visitGram {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (N : ℕ) (W : α → α → ℝ) (z z' : α) : ℝ := N*∫ y,W z y*W z' y ∂μ

/-- The Gram kernel of a bounded symmetric nonnegative visit weight has
cap C² m and conditional row mean C² m²/N. -/
theorem visit_gram_moments {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (N : ℕ) (hN : 1≤N) (W : α → α → ℝ) (C m : ℝ) (hC : 0<C) (hm : 0<m)
    (hWm : Measurable (Function.uncurry W)) (hWs : ∀ z z',W z z'=W z' z)
    (hWb : ∀ z z',0≤W z z' ∧ W z z'≤C)
    (hWr : ∀ z,∫ z',W z z' ∂μ≤C*m/N) :
    let V := visitGram μ N W
    Measurable (Function.uncurry V) ∧ (∀ z z',0≤V z z' ∧ V z z'≤C^2*m) ∧
      ∀ z, (N:ℝ)*(∫ z',V z z' ∂μ)≤C^2*m^2 := by
  let V := visitGram μ N W
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hsec (z : α) : Measurable (W z) := hWm.comp (measurable_const.prodMk measurable_id)
  have hI (z : α) : Integrable (W z) μ := (integrable_const C).mono' (hsec z).aestronglyMeasurable
    (Eventually.of_forall fun y=>by rw [Real.norm_of_nonneg (hWb z y).1]; exact (hWb z y).2)
  have hGm : Measurable (fun p : (α×α)×α=>W p.1.1 p.2*W p.1.2 p.2) :=
    (hWm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hWm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hVm : Measurable (Function.uncurry V) := measurable_const.mul hGm.stronglyMeasurable.integral_prod_right'.measurable
  have hV (z z' : α) : 0≤V z z' ∧ V z z'≤C^2*m := by
    refine ⟨mul_nonneg hn.le (integral_nonneg fun y=>mul_nonneg (hWb z y).1 (hWb z' y).1),?_⟩
    have hInt := (hI z).mul_const C
    have h := integral_mono_of_nonneg
      (Eventually.of_forall fun y=>mul_nonneg (hWb z y).1 (hWb z' y).1) hInt
      (Eventually.of_forall fun y=>mul_le_mul_of_nonneg_left (hWb z' y).2 (hWb z y).1)
    rw [integral_mul_const] at h
    have hh := (mul_le_mul_of_nonneg_right (hWr z) hC.le)
    exact (mul_le_mul_of_nonneg_left (h.trans hh) hn.le).trans_eq (by field_simp)
  refine ⟨hVm,hV,?_⟩
  intro z
  have hF : Integrable (fun p : α×α=>W z p.2*W p.1 p.2) (μ.prod μ) := by
    have hm' : Measurable (fun p : α×α=>W z p.2*W p.1 p.2) :=
      ((hsec z).comp measurable_snd).mul hWm
    refine (integrable_const (C*C)).mono' hm'.aestronglyMeasurable (Eventually.of_forall fun y=>?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hWb z y.2).1 (hWb y.1 y.2).1)]
    exact mul_le_mul (hWb z y.2).2 (hWb y.1 y.2).2 (hWb y.1 y.2).1 hC.le
  have hswap : (∫ z',V z z' ∂μ)=N*∫ y,W z y*(∫ z',W z' y ∂μ) ∂μ := by
    unfold V visitGram
    rw [integral_const_mul,integral_integral_swap hF]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with y
    rw [integral_const_mul]
  rw [hswap]
  have hU : Integrable (fun y=>W z y*(C*m/N)) μ := (hI z).mul_const _
  have h := integral_mono_of_nonneg (Eventually.of_forall fun y=>mul_nonneg (hWb z y).1 (integral_nonneg fun z'=>(hWb z' y).1)) hU
    (Eventually.of_forall fun y=>mul_le_mul_of_nonneg_left (by simp_rw [hWs _ y]; exact hWr y) (hWb z y).1)
  rw [integral_mul_const] at h
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right
    (hWr z) (by positivity))) hn.le) hn.le).trans_eq (by field_simp)

end ChaosF.Proofs
