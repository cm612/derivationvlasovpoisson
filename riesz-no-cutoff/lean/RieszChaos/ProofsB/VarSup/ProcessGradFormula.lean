module

public import RieszChaos.ProofsB.ShlL2Kernel
public import RieszChaos.Proofs.RegKernelVelocity

@[expose] public section

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

private theorem varSup_grad_formula_aux {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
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

/-- The first-variable derivative of the symmetrised shell kernel has two
score-force product terms and two centring-field product terms. -/
theorem varSup_grad_formula {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile α T f)
    {χ : ℝ → ℝ} {r t : ℝ} (ht : t ∈ profileTimeInterval T)
    (hk : Differentiable ℝ (shellRieszKernel α χ r))
    (he : Differentiable ℝ (shellRieszField α χ r f t)) (x y w : Phase) :
    let S := velocityScore f t
    let K := shellRieszKernel α χ r
    let E := shellRieszField α χ r f t
    let d := x.1-y.1
    fderiv ℝ (Function.uncurry (shellSymmetrisedKernel α χ r f t)) (x,y) (w,0) =
      (inner ℝ (fderiv ℝ S x w) (K d) + inner ℝ (S x - S y) (fderiv ℝ K d w.1)) -
      (inner ℝ (fderiv ℝ S x w) (E x.1) + inner ℝ (S x) (fderiv ℝ E x.1 w.1)) := by
  intro S K E d
  have hS (z : Phase) : DifferentiableAt ℝ S z := by
    have h := rk_velocityScore_hasFDerivAt (hf.toC2.contDiff_two t ht) (hf.positive t ht) z
    exact h.differentiableAt
  have hfun : Function.uncurry (shellSymmetrisedKernel α χ r f t) =
      fun z : Phase × Phase => inner ℝ (S z.1 - S z.2) (K (z.1.1-z.2.1)) -
        inner ℝ (S z.1) (E z.1.1) - inner ℝ (S z.2) (E z.2.1) := by
    funext z
    exact shl_shell_symm_eq α χ r f t z.1 z.2
  rw [hfun]
  exact varSup_grad_formula_aux S K E hS hk he x y w

end RieszChaos.ProofsB
