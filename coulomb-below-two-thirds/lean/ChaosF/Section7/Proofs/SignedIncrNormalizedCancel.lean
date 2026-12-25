module

public import ChaosF.Section7.Proofs.SignedIncrFineVariation
public import ChaosF.Section7.Proofs.SignedIncrRankOne
public import ChaosF.Section5.Proofs.TangentFlowC3

@[expose] public section
namespace ChaosF.S7
open Set Metric MeasureTheory S6 ChaosF.Proofs
open scoped RealInnerProductSpace

/-- The transported amplitude only needs two normalized derivatives.
The conversion to physical positions costs the square of the affine
scale and preserves exact cancellation of the first two Taylor terms. -/
theorem signed_incr_normalized_cancel {ρ K : ℝ} (hρ : 0<ρ)
    (D : Pos → Pos) (hDc : Continuous D)
    (hsupp : ∀ x, ρ<‖x‖ → D x=0) (hodd : ∀ x, D (-x)=-D x)
    (hD : ∀ x, x≠0 → DifferentiableAt ℝ D x)
    (hI : Integrable (fun x => ‖fderiv ℝ D x‖))
    (T : Pos → (Pos →L[ℝ] Pos)) (hT : ContDiff ℝ 2 T)
    (hT₂ : ∀ x, ‖iteratedFDeriv ℝ 2 T x‖≤K)
    (A : Pos →L[ℝ] Pos) (c : Pos) :
    |∫ y, ∑ m : Fin 3,
      inner ℝ (fderiv ℝ D y (EuclideanSpace.single m 1)) (T (A y+c) (EuclideanSpace.single m 1))| ≤
      2*(K*‖A‖^2)*ρ^2*(∫ y, ‖fderiv ℝ D y‖) := by
  let f := fun y => T (A y+c)
  have hf : ContDiff ℝ 2 f := hT.comp (A.contDiff.add contDiff_const)
  have hpos : UniqueDiffOn ℝ (closedBall (0:Pos) ρ) :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by
      rw [interior_closedBall _ hρ.ne']
      exact ⟨0,mem_ball_self hρ⟩)
  have hjet (y : Pos) (hy : y∈closedBall (0:Pos) ρ) :
      ‖iteratedFDerivWithin ℝ 2 f (closedBall 0 ρ) y‖≤K*‖A‖^2 := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hpos hf.contDiffAt hy]
    exact (norm_iteratedFDeriv_affine_le T A c 2 hT y).trans
      (mul_le_mul_of_nonneg_right (hT₂ _) (by positivity))
  simpa only [Real.norm_eq_abs, f] using
    first_order_cancellation_proof hρ D hDc hsupp hodd hD hI f hf.contDiffOn hjet

end ChaosF.S7
