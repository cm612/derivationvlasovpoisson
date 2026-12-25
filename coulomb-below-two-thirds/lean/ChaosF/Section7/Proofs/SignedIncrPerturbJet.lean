module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.S7

/-- The derivative of a difference of two composite maps pairs the
kernel derivative difference with the base jet, and the shifted
kernel derivative with the displacement jet. -/
theorem signed_incr_composite_difference_deriv {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (K : Y → Z) (A U : X → Y) (x : X)
    (hA : DifferentiableAt ℝ A x) (hU : DifferentiableAt ℝ U x)
    (hK : DifferentiableAt ℝ K (A x)) (hKU : DifferentiableAt ℝ K (A x+U x)) :
    let J := fderiv ℝ K (A x+U x)
    let J₀ := fderiv ℝ K (A x)
    fderiv ℝ (fun y => K (A y+U y)-K (A y)) x =
      (J-J₀).comp (fderiv ℝ A x)+J.comp (fderiv ℝ U x) := by
  dsimp only
  have h₁ := hKU.hasFDerivAt.comp x (hA.hasFDerivAt.add hU.hasFDerivAt)
  have h₂ := hK.hasFDerivAt.comp x hA.hasFDerivAt
  change fderiv ℝ (K ∘ (A+U) - K ∘ A) x = _
  rw [(h₁.sub h₂).fderiv]
  ext y
  simp [map_add] <;> abel

/-- Row-weight bounds on the kernel and the displacement jets propagate
to the first derivative with no assumption on a third-party endpoint. -/
theorem signed_incr_composite_difference_deriv_norm {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (K : Y → Z) (A U : X → Y) (x : X)
    (hA : DifferentiableAt ℝ A x) (hU : DifferentiableAt ℝ U x)
    (hK : DifferentiableAt ℝ K (A x)) (hKU : DifferentiableAt ℝ K (A x+U x))
    (a b c d : ℝ) (ha : ‖fderiv ℝ A x‖≤a) (hb : ‖fderiv ℝ U x‖≤b)
    (hc : ‖fderiv ℝ K (A x+U x)-fderiv ℝ K (A x)‖≤c)
    (hd : ‖fderiv ℝ K (A x+U x)‖≤d) :
    ‖fderiv ℝ (fun y => K (A y+U y)-K (A y)) x‖ ≤ c*a+d*b := by
  rw [signed_incr_composite_difference_deriv K A U x hA hU hK hKU]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hc ha (norm_nonneg _) ((norm_nonneg _).trans hc))
  · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hd hb (norm_nonneg _) ((norm_nonneg _).trans hd))

end ChaosF.S7
