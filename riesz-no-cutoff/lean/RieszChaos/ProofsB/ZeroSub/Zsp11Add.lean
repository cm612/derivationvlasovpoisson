module

public import RieszChaos.ProofsB.ZeroSub.Zsp11Int2
public import RieszChaos.Proofs.BeApply

/-!
# zsp_11: additivity of `beErr` in the kernel `Q`

For `C¹` kernels `A`, `B`: `beG (A + B) = beG A + beG B`, and `beErr (A + B) = beErr A + beErr B`
under the integrability of the integral pieces.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

theorem zsp11_beG_add {A B : Phase → Phase → ℝ}
    (hA : ContDiff ℝ 1 (fun p : Phase × Phase => A p.1 p.2))
    (hB : ContDiff ℝ 1 (fun p : Phase × Phase => B p.1 p.2)) (z z' : Phase) :
    beG (fun p q => A p q + B p q) z z' = beG A z z' + beG B z z' := by
  have hdA : Differentiable ℝ (fun v : Pos => A (z.1, v) z') := by
    have hP := hA.differentiable (by norm_num)
    exact hP.comp (((differentiable_const z.1).prodMk differentiable_id).prodMk
      (differentiable_const z'))
  have hdB : Differentiable ℝ (fun v : Pos => B (z.1, v) z') := by
    have hP := hB.differentiable (by norm_num)
    exact hP.comp (((differentiable_const z.1).prodMk differentiable_id).prodMk
      (differentiable_const z'))
  unfold beG gradient
  dsimp only
  rw [fderiv_fun_add (hdA z.2) (hdB z.2), map_add]

theorem zsp11_ite_add {P : Prop} [Decidable P] (x y : ℝ) :
    (if P then x + y else 0) = (if P then x else 0) + (if P then y else 0) := by
  by_cases h : P <;> simp [h]

end RieszChaos.ProofsB
