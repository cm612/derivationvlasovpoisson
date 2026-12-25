module

public import ChaosF.Level1.Proofs.FirstOrderCancellation

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory ChaosF.Proofs
open scoped RealInnerProductSpace

/-- Express the directional-force pairing as the trace against its
rank-one amplitude. The endpoint displacement is the covector slot. -/
theorem signed_incr_rank_one (A : Pos →L[ℝ] Pos) (q v : Pos) :
    inner ℝ (A q) v = ∑ m : Fin 3,
      inner ℝ (A (EuclideanSpace.single m 1))
        (((innerSL ℝ q).smulRight v) (EuclideanSpace.single m 1)) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hq : (∑ m, inner ℝ (b m) q • b m) = q := b.sum_repr' q
  calc
    _ = inner ℝ (A (∑ m, inner ℝ (b m) q • b m)) v := by rw [hq]
    _ = ∑ m, inner ℝ (b m) q * inner ℝ (A (b m)) v := by
      rw [map_sum, sum_inner]
      simp only [map_smul, real_inner_smul_left]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m _
      rw [ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,real_inner_smul_right]
      simp only [b,EuclideanSpace.basisFun_apply]
      rw [real_inner_comm q (EuclideanSpace.single m 1)]

/-- Cancellation of the conditional linearized increment once the
transported rank-one amplitude has its two-jet bound. -/
theorem signed_incr_rank_one_cancel {ρ K : ℝ} (hρ : 0 < ρ)
    (D : Pos → Pos) (hDc : Continuous D)
    (hsupp : ∀ x, ρ < ‖x‖ → D x = 0) (hodd : ∀ x, D (-x) = -D x)
    (hd : ∀ x, x ≠ 0 → DifferentiableAt ℝ D x)
    (hi : Integrable (fun x => ‖fderiv ℝ D x‖))
    (q v : Pos → Pos)
    (hT : ContDiffOn ℝ 2 (fun x => (innerSL ℝ (q x)).smulRight (v x))
      (Metric.closedBall 0 ρ))
    (hT₂ : ∀ x ∈ Metric.closedBall (0:Pos) ρ,
      ‖iteratedFDerivWithin ℝ 2 (fun y => (innerSL ℝ (q y)).smulRight (v y))
        (Metric.closedBall 0 ρ) x‖ ≤ K) :
    |∫ x, inner ℝ (fderiv ℝ D x (q x)) (v x)| ≤ 2*K*ρ^2*∫ x, ‖fderiv ℝ D x‖ := by
  have he : (∫ x, inner ℝ (fderiv ℝ D x (q x)) (v x)) =
      ∫ x, ∑ m : Fin 3, inner ℝ (fderiv ℝ D x (EuclideanSpace.single m 1))
        (((innerSL ℝ (q x)).smulRight (v x)) (EuclideanSpace.single m 1)) := by
    exact integral_congr_ae (Filter.Eventually.of_forall (fun x => signed_incr_rank_one _ _ _))
  rw [he]
  simpa only [Real.norm_eq_abs] using
    first_order_cancellation_proof hρ D hDc hsupp hodd hd hi
      (fun x => (innerSL ℝ (q x)).smulRight (v x)) hT hT₂

end ChaosF.S7
