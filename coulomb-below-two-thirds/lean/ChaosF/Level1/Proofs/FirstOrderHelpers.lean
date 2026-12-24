module

public import ChaosF.Level1.Proofs.IbpPos

@[expose] public section

/-! Helpers for `first_order_cancellation`: vector integration by parts and the trace bound. -/

open MeasureTheory Set

namespace ChaosF.Proofs

/-- `∫ ∂_u D = 0` for `D` continuous, vanishing outside a ball, differentiable off `0`, with integrable derivative. -/
theorem integral_fderiv_vec_zero {ρ : ℝ} (hρ : 0 < ρ) (D : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hDc : Continuous D) (hsupp : ∀ x, ρ < ‖x‖ → D x = 0)
    (hd : ∀ x, x ≠ 0 → DifferentiableAt ℝ D x)
    (hint : Integrable (fun x => ‖fderiv ℝ D x‖)) (u : EuclideanSpace ℝ (Fin 3)) :
    ∫ x, fderiv ℝ D x u = 0 := by
  have hFu : Integrable (fun x => fderiv ℝ D x u) := by
    refine Integrable.mono' (hint.mul_const ‖u‖) ?_ (ae_of_all _ fun x => ?_)
    · exact (continuous_eval_const u).comp_aestronglyMeasurable (measurable_fderiv ℝ D).aestronglyMeasurable
    · exact (fderiv ℝ D x).le_opNorm u
  set I := ∫ x, fderiv ℝ D x u with hI
  have hw : ∀ w : EuclideanSpace ℝ (Fin 3), inner ℝ w I = 0 := by
    intro w
    have h1 : inner ℝ w I = ∫ x, inner ℝ w (fderiv ℝ D x u) := (integral_inner hFu w).symm
    rw [h1]
    have := ibp_pos hρ (fun x => inner ℝ w (D x)) (fun x => (innerSL ℝ w).comp (fderiv ℝ D x))
      (continuous_const.inner hDc)
      (fun x hx => by simp [hsupp x hx])
      (fun x hx => by
        have h := (innerSL ℝ w).hasFDerivAt.comp x (hd x hx).hasFDerivAt
        exact h) u (by
        have := (innerSL ℝ w).integrable_comp hFu
        simpa [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using this)
    simpa [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using this
  have := hw I
  exact inner_self_eq_zero.mp this

/-- `|Σ_m ⟨A e_m, B e_m⟩| ≤ 3 ‖A‖ ‖B‖` on `ℝ³`. -/
theorem trace_bound (A B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    |∑ m : Fin 3, inner ℝ (A (EuclideanSpace.single m 1)) (B (EuclideanSpace.single m 1))| ≤ 3 * ‖A‖ * ‖B‖ := by
  have hterm : ∀ m : Fin 3, |inner ℝ (A (EuclideanSpace.single m 1)) (B (EuclideanSpace.single m 1))| ≤ ‖A‖ * ‖B‖ := by
    intro m
    have hn : ‖(EuclideanSpace.single m (1:ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 m
    have h1 : ‖A (EuclideanSpace.single m 1)‖ ≤ ‖A‖ := by
      have := A.le_opNorm (EuclideanSpace.single m (1:ℝ))
      rwa [hn, mul_one] at this
    have h2 : ‖B (EuclideanSpace.single m 1)‖ ≤ ‖B‖ := by
      have := B.le_opNorm (EuclideanSpace.single m (1:ℝ))
      rwa [hn, mul_one] at this
    calc |inner ℝ (A (EuclideanSpace.single m 1)) (B (EuclideanSpace.single m 1))|
        ≤ ‖A (EuclideanSpace.single m 1)‖ * ‖B (EuclideanSpace.single m 1)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖A‖ * ‖B‖ := mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
  calc |∑ m : Fin 3, inner ℝ (A (EuclideanSpace.single m 1)) (B (EuclideanSpace.single m 1))|
      ≤ ∑ m : Fin 3, |inner ℝ (A (EuclideanSpace.single m 1)) (B (EuclideanSpace.single m 1))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m : Fin 3, ‖A‖ * ‖B‖ := Finset.sum_le_sum fun m _ => hterm m
    _ = 3 * ‖A‖ * ‖B‖ := by simp [Finset.sum_const]; ring

end ChaosF.Proofs
