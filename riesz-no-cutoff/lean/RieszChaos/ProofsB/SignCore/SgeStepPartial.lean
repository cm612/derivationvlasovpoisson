module

public import RieszChaos.ProofsB.SignCore.SgqDefs
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # From directional derivative tuples to successive scalar partials -/
@[expose] public section

open Set Filter
open scoped Topology

namespace RieszChaos.ProofsB

variable {E Y I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Successive constant-direction derivatives, with the first entry
acting on all derivatives from the rest of the list. -/
theorem sge_fold_partial {U : Set E} (hU : IsOpen U) {f : E → Y}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (dir : I → E) (ds : List I) :
    EqOn (ds.foldr (fun d g x => fderiv ℝ g x (dir d)) f)
      (fun x => iteratedFDeriv ℝ ds.length f x (fun i => dir (ds.get i))) U := by
  induction ds with
  | nil =>
      intro x _
      simp
  | cons d ds ih =>
      intro x hx
      have hEq : (ds.foldr (fun d g x => fderiv ℝ g x (dir d)) f) =ᶠ[𝓝 x]
          (fun y => iteratedFDeriv ℝ ds.length f y (fun i => dir (ds.get i))) :=
        (show ∀ᶠ y in 𝓝 x, y ∈ U from hU.mem_nhds hx).mono ih
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ ds.length f) x :=
        (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv (by simp)
      simp only [List.foldr_cons]
      rw [hEq.fderiv_eq]
      symm
      let v : Fin (ds.length + 1) → E := fun i => dir ((d :: ds).get i)
      change iteratedFDeriv ℝ (ds.length + 1) f x v = _
      rw [hdiff.iteratedFDeriv_succ_apply_left']
      have hv : Fin.tail v = fun i => dir (ds.get i) := by
        funext i
        rfl
      rw [hv]
      rfl

/-- The scalar partials in the accounting interface use the same ordered
direction tuple on its open set. -/
theorem sge_fold_sgqPd {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {U : Set ((ι × κ) → ℝ)} (hU : IsOpen U)
    {f : ((ι × κ) → ℝ) → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (ds : List (ι × κ)) :
    EqOn (ds.foldr sgqPd f)
      (fun x => iteratedFDeriv ℝ ds.length f x (fun i => Pi.single (ds.get i) (1 : ℝ))) U :=
  sge_fold_partial hU hf (fun d => Pi.single d (1 : ℝ)) ds

#print axioms sge_fold_partial
#print axioms sge_fold_sgqPd

end RieszChaos.ProofsB
