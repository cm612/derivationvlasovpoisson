module
public import RieszChaos.ProofsB.InfoData.PerturbScoreLipschitz

@[expose] public section
namespace RieszChaos.ProofsB
open Set CoulombCutoff
open scoped ContDiff RealInnerProductSpace

/-- A bounded initial log-gradient and Hessian yield both frozen
bounded-Lipschitz score requirements after transport. -/
theorem w1_variant_score_bound {T : ℝ} {g : Phase→ℝ} {f : ℝ→Phase→ℝ}
    {ψ : ℝ→Phase→Phase} (hg : Differentiable ℝ g) (hpos0 : ∀ z,0<g z)
    (htrans : ∀ t∈fixedTimeInterval T,∀ z,f t z=g (ψ t z))
    {B A D : ℝ} (hB : 0≤B) (hA : 0≤A) (hD : 0≤D)
    (hgb : ∀ z,‖fderiv ℝ (fun x=>Real.log (g x)) z‖≤B)
    (hgLip : ∀ z w,‖fderiv ℝ (fun x=>Real.log (g x)) z-
      fderiv ℝ (fun x=>Real.log (g x)) w‖≤A*‖z-w‖)
    (hψ : ∀ t∈fixedTimeInterval T,ContDiff ℝ 2 (ψ t))
    (hψb : ∀ t∈fixedTimeInterval T,∀ z,
      ‖fderiv ℝ (ψ t) z‖≤D ∧ ‖iteratedFDeriv ℝ 2 (ψ t) z‖≤D) :
    FixedBoundedLipschitzOn T (velocityScore f) := by
  refine ⟨⟨B*D,by positivity,?_⟩,⟨A*D^2+B*D,by positivity,
    w1_transported_score_lipschitz hg hpos0 htrans hB hA hD hgb hgLip hψ hψb⟩⟩
  intro t ht z
  let u := fun z=>Real.log (g z)
  have hu : Differentiable ℝ u := hg.log (fun z=>(hpos0 z).ne')
  have hp : Differentiable ℝ (ψ t) := (hψ t ht).differentiable (by norm_num)
  have he : (fun v=>Real.log (f t v))=u ∘ ψ t := by
    funext v
    rw [htrans t ht v]; rfl
  have hd : HasFDerivAt (fun q=>Real.log (f t q))
      ((fderiv ℝ u (ψ t z)).comp (fderiv ℝ (ψ t) z)) z := by
    rw [he]
    exact (hu (ψ t z)).hasFDerivAt.comp z (hp z).hasFDerivAt
  have hh := w1_velocity_score_dual (by rw [htrans t ht z]; exact hpos0 _) hd
  rw [←innerSL_apply_norm (𝕜:=ℝ),hh]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos)).trans ?_
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hgb _) (hψb t ht z).1 (norm_nonneg _) hB)

end RieszChaos.ProofsB
