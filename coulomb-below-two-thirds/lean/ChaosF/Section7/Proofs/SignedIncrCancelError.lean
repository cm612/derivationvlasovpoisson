module

public import ChaosF.Section7.Proofs.SignedIncrNormalizedCancel

@[expose] public section
namespace ChaosF.S7
open MeasureTheory ChaosF.Proofs
open scoped RealInnerProductSpace

/-- The trace pairing used for the derivative of the fine force. -/
noncomputable def signedIncrTrace (A B : Pos →L[ℝ] Pos) : ℝ :=
  ∑ m : Fin 3, inner ℝ (A (EuclideanSpace.single m 1)) (B (EuclideanSpace.single m 1))

theorem signed_incr_trace_integrable (D : Pos → Pos) (hI : Integrable (fun x => ‖fderiv ℝ D x‖))
    (A : Pos → (Pos →L[ℝ] Pos)) (hAm : Measurable A) (B : ℝ) (hB : 0≤B)
    (hA : ∀ x, ‖A x‖≤B) :
    Integrable (fun x => signedIncrTrace (fderiv ℝ D x) (A x)) := by
  have hm (m : Fin 3) : Measurable (fun x => inner ℝ (fderiv ℝ D x (EuclideanSpace.single m 1))
      (A x (EuclideanSpace.single m 1))) :=
    ((continuous_eval_const _).measurable.comp (measurable_fderiv ℝ D)).inner
      ((continuous_eval_const _).measurable.comp hAm)
  have hfm : Measurable (fun x => signedIncrTrace (fderiv ℝ D x) (A x)) := by
    unfold signedIncrTrace
    exact Finset.measurable_sum _ (fun m _ => hm m)
  refine (hI.const_mul (3*B)).mono' hfm.aestronglyMeasurable (Filter.Eventually.of_forall (fun x => ?_))
  rw [Real.norm_eq_abs]
  exact (trace_bound (fderiv ℝ D x) (A x)).trans
    ((mul_le_mul_of_nonneg_left (hA x) (by positivity)).trans_eq (by ring))

/-- A pointwise amplitude error can be estimated without
differentiating the error. The Taylor cancellation only uses the
normalized two-jet of the smooth main amplitude. -/
theorem signed_incr_cancel_with_error {ρ K : ℝ} (hρ : 0<ρ)
    (D : Pos → Pos) (hDc : Continuous D)
    (hsupp : ∀ x, ρ<‖x‖ → D x=0) (hodd : ∀ x, D (-x)=-D x)
    (hD : ∀ x, x≠0 → DifferentiableAt ℝ D x)
    (hI : Integrable (fun x => ‖fderiv ℝ D x‖))
    (T E : Pos → (Pos →L[ℝ] Pos)) (hT : ContDiff ℝ 2 T) (hEm : Measurable E)
    (hT₂ : ∀ x, ‖iteratedFDeriv ℝ 2 T x‖≤K)
    (A : Pos →L[ℝ] Pos) (c : Pos) (B δ : ℝ) (hB : 0≤B) (hδ : 0≤δ)
    (hT₀ : ∀ x, ‖T x‖≤B) (hE : ∀ x, ‖E x‖≤δ) :
    |∫ y, signedIncrTrace (fderiv ℝ D y) (T (A y+c)+E y)| ≤
      (2*(K*‖A‖^2)*ρ^2+3*δ)*(∫ y, ‖fderiv ℝ D y‖) := by
  let f := fun y => signedIncrTrace (fderiv ℝ D y) (T (A y+c))
  let g := fun y => signedIncrTrace (fderiv ℝ D y) (E y)
  have hf : Integrable f := signed_incr_trace_integrable D hI _ 
    (hT.continuous.measurable.comp (A.continuous.add continuous_const).measurable) B hB
    (fun x => hT₀ (A x+c))
  have hg : Integrable g := signed_incr_trace_integrable D hI E hEm δ hδ hE
  have hmain : |∫ y,f y| ≤ 2*(K*‖A‖^2)*ρ^2*(∫ y,‖fderiv ℝ D y‖) :=
    signed_incr_normalized_cancel hρ D hDc hsupp hodd hD hI T hT hT₂ A c
  have herr : |∫ y,g y| ≤ 3*δ*(∫ y,‖fderiv ℝ D y‖) := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [←integral_const_mul]
    apply integral_mono hg.abs (hI.const_mul _)
    intro y
    exact (trace_bound (fderiv ℝ D y) (E y)).trans
      ((mul_le_mul_of_nonneg_left (hE y) (by positivity)).trans_eq (by ring))
  have he : (fun y => signedIncrTrace (fderiv ℝ D y) (T (A y+c)+E y)) = fun y => f y+g y := by
    funext y
    dsimp [f,g,signedIncrTrace]
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← inner_add_right]
    rfl
  rw [he,integral_add hf hg]
  exact (abs_add_le _ _).trans ((add_le_add hmain herr).trans_eq (by ring))

end ChaosF.S7
