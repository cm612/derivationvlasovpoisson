module

public import RieszChaos.ProofsB.Cut.OuterAnnulusDerivative
public import RieszChaos.ProofsB.Cut.OuterMixScoreBounds
public import RieszChaos.ProofsB.VarSup.ProcessGradNumeric

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory RieszChaos.Proofs
open scoped InnerProductSpace

/-- Full annulus with a separate velocity multiplier and sampling density. -/
noncomputable def cut_outer_annulus_symbol (α : ℝ) (χ : ℝ → ℝ) (a r : ℝ)
    (f : ℝ → Phase → ℝ) (S : ℝ → Phase → Pos) (t : ℝ) (z w : Phase) :=
  ⟪S t z, cut_annulus α χ a r (position z-position w) -
    cut_annulus_field α χ a r f t (position z)⟫_ℝ

theorem cut_outer_annulus_symbol_expand {α a r : ℝ} {χ : ℝ → ℝ}
    (f : ℝ → Phase → ℝ) (S : ℝ → Phase → Pos) (ha : 0 < a) (har : a ≤ r)
    (t : ℝ) (z w : Phase) :
    bKernel (cut_outer_annulus_symbol α χ a r f S) t z w =
      ⟪S t z-S t w,cut_annulus α χ a r (position z-position w)⟫_ℝ -
      ⟪S t z,cut_annulus_field α χ a r f t (position z)⟫_ℝ -
      ⟪S t w,cut_annulus_field α χ a r f t (position w)⟫_ℝ := by
  unfold bKernel symmetrisedKernel transposedKernel cut_outer_annulus_symbol
  rw [← neg_sub (position z) (position w),cut_outer_annulus_antisymm ha har]
  simp only [inner_sub_right,inner_sub_left,inner_neg_right]
  ring

set_option maxHeartbeats 550000 in
theorem cut_outer_annulus_symbol_derivative {α a r t : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} {A : ℝ → Phase → Pos}
    (ha : 0 < a) (har : a ≤ r) (hA : Differentiable ℝ (A t))
    (hk : Differentiable ℝ (cut_annulus α χ a r))
    (he : Differentiable ℝ (cut_annulus_field α χ a r f t)) (x y w : Phase) :
    let S := A t
    let K := cut_annulus α χ a r
    let E := cut_annulus_field α χ a r f t
    let d := x.1-y.1
    fderiv ℝ (Function.uncurry (bKernel (cut_outer_annulus_symbol α χ a r f A) t)) (x,y) (w,0) =
      (inner ℝ (fderiv ℝ S x w) (K d) + inner ℝ (S x-S y) (fderiv ℝ K d w.1)) -
      (inner ℝ (fderiv ℝ S x w) (E x.1) + inner ℝ (S x) (fderiv ℝ E x.1 w.1)) := by
  intro S K E d
  have hfun : Function.uncurry (bKernel (cut_outer_annulus_symbol α χ a r f A) t) =
      fun z : Phase × Phase => inner ℝ (S z.1-S z.2) (K (z.1.1-z.2.1)) -
        inner ℝ (S z.1) (E z.1.1) - inner ℝ (S z.2) (E z.2.1) :=
    funext fun z => cut_outer_annulus_symbol_expand f A ha har t z.1 z.2
  rw [hfun]
  exact cut_outer_annulus_derivative_aux S K E hA hk he x y w

end RieszChaos.ProofsB
