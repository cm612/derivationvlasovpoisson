module

public import RieszChaos.ProofsB.Cut.OuterAnnulusPoint
public import RieszChaos.Proofs.RegKernelVelocity

@[expose] public section

namespace RieszChaos.ProofsB

open Set RieszChaos.Proofs

private theorem cut_outer_annulus_derivative_aux {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (S : V × V → V) (K E : V → V) (hS : Differentiable ℝ S)
    (hk : Differentiable ℝ K) (he : Differentiable ℝ E) (x y w : V × V) :
    let d := x.1-y.1
    fderiv ℝ (fun z : (V × V) × (V × V) =>
      inner ℝ (S z.1 - S z.2) (K (z.1.1-z.2.1)) -
      inner ℝ (S z.1) (E z.1.1) - inner ℝ (S z.2) (E z.2.1)) (x,y) (w,0) =
      (inner ℝ (fderiv ℝ S x w) (K d) + inner ℝ (S x - S y) (fderiv ℝ K d w.1)) -
      (inner ℝ (fderiv ℝ S x w) (E x.1) + inner ℝ (S x) (fderiv ℝ E x.1 w.1)) := by
  intro d
  let X := ContinuousLinearMap.fst ℝ (V × V) (V × V)
  let Y := ContinuousLinearMap.snd ℝ (V × V) (V × V)
  let p := ContinuousLinearMap.fst ℝ V V
  let U := p.comp X
  let V₀ := p.comp Y
  have hSX : HasFDerivAt (S ∘ X) ((fderiv ℝ S x).comp X) (x,y) :=
    (hS x).hasFDerivAt.comp (x,y) X.hasFDerivAt
  have hSY : HasFDerivAt (S ∘ Y) ((fderiv ℝ S y).comp Y) (x,y) :=
    (hS y).hasFDerivAt.comp (x,y) Y.hasFDerivAt
  have hK : HasFDerivAt (K ∘ (U-V₀)) ((fderiv ℝ K d).comp (U-V₀)) (x,y) :=
    (hk d).hasFDerivAt.comp (x,y) (U-V₀).hasFDerivAt
  have hEX : HasFDerivAt (E ∘ U) ((fderiv ℝ E x.1).comp U) (x,y) :=
    (he x.1).hasFDerivAt.comp (x,y) U.hasFDerivAt
  have hEY : HasFDerivAt (E ∘ V₀) ((fderiv ℝ E y.1).comp V₀) (x,y) :=
    (he y.1).hasFDerivAt.comp (x,y) V₀.hasFDerivAt
  have H := (((hSX.sub hSY).inner ℝ hK).sub (hSX.inner ℝ hEX)).sub (hSY.inner ℝ hEY)
  change (fderiv ℝ
    ((fun z => inner ℝ (((S ∘ X) - (S ∘ Y)) z) ((K ∘ (U-V₀)) z)) -
      (fun z => inner ℝ ((S ∘ X) z) ((E ∘ U) z)) -
      (fun z => inner ℝ ((S ∘ Y) z) ((E ∘ V₀) z))) (x,y)) (w,0) = _
  rw [H.fderiv]
  simp [X, Y, U, V₀, p, d, fderivInnerCLM_apply]
  ring

/-- The first-variable derivative depends on the score, the local
annulus force, and exactly the first centring-field jet. -/
theorem cut_outer_annulus_derivative {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile α T f)
    {χ : ℝ → ℝ} {a r t : ℝ} (ha : 0 < a) (har : a ≤ r) (ht : t ∈ profileTimeInterval T)
    (hk : Differentiable ℝ (cut_annulus α χ a r))
    (he : Differentiable ℝ (cut_annulus_field α χ a r f t)) (x y w : Phase) :
    let S := velocityScore f t
    let K := cut_annulus α χ a r
    let E := cut_annulus_field α χ a r f t
    let d := x.1-y.1
    fderiv ℝ (Function.uncurry (bKernel (cut_annulus_pair α χ a r f) t)) (x,y) (w,0) =
      (inner ℝ (fderiv ℝ S x w) (K d) + inner ℝ (S x - S y) (fderiv ℝ K d w.1)) -
      (inner ℝ (fderiv ℝ S x w) (E x.1) + inner ℝ (S x) (fderiv ℝ E x.1 w.1)) := by
  intro S K E d
  have hS : Differentiable ℝ S := fun z =>
    (rk_velocityScore_hasFDerivAt (hf.toC2.contDiff_two t ht) (hf.positive t ht) z).differentiableAt
  have hfun : Function.uncurry (bKernel (cut_annulus_pair α χ a r f) t) =
      fun z : Phase × Phase => inner ℝ (S z.1 - S z.2) (K (z.1.1-z.2.1)) -
        inner ℝ (S z.1) (E z.1.1) - inner ℝ (S z.2) (E z.2.1) := by
    funext z
    exact cut_outer_annulus_expand ha har t z.1 z.2
  rw [hfun]
  exact cut_outer_annulus_derivative_aux S K E hS hk he x y w

end RieszChaos.ProofsB
