module

public import VPFPChaos.Tracking.Core.Interface
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-!
# Jets of a smooth function of the phase variable

Generic facts used by the backward calculus.  For a `C^∞` function `f : V → ℝ` on a finite
dimensional real normed space `V`:

* `trkCL_fderiv_iteratedFDeriv_apply`: the derivative in `y` of the scalar `y ↦ (∂^k f)(y) w` with
  fixed vectors `w` is the `(k+1)`-st derivative with one more argument.
* `trkCL_clm_continuousOn_of_basis`: a map into continuous linear maps `V →L M` is continuous on a
  set as soon as its values on a basis are.

Main declarations: `trkCL_fderiv_iteratedFDeriv_apply`, `trkCL_clm_continuousOn_of_basis`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open Set Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Derivative in the base point of the scalar `y ↦ (∂^k f)(y) w` with fixed vectors `w`. -/
theorem trkCL_fderiv_iteratedFDeriv_apply {f : V → ℝ} (k : ℕ)
    (hf : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) f)
    (w : Fin k → V) (y v : V) :
    fderiv ℝ (fun y => iteratedFDeriv ℝ k f y w) y v
      = iteratedFDeriv ℝ (k + 1) f y (Fin.cons v w) := by
  have hf' := hf
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) y :=
    (hf'.differentiable_iteratedFDeriv (m := k) (by exact_mod_cast Nat.lt_succ_self k)) y
  rw [hd.iteratedFDeriv_succ_apply_left']
  simp

/-- A map into continuous linear maps from a finite-dimensional space is continuous on `S` when
its values on a basis are continuous on `S`. -/
theorem trkCL_clm_continuousOn_of_basis {X M : Type*} [TopologicalSpace X]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {ι : Type*} [Fintype ι]
    [FiniteDimensional ℝ V] (b : Module.Basis ι ℝ V) {S : Set X} (g : X → (V →L[ℝ] M))
    (hg : ∀ i, ContinuousOn (fun x => g x (b i)) S) : ContinuousOn g S := by
  have hrep : ∀ x, g x = ∑ i, (b.coord i).toContinuousLinearMap.smulRight (g x (b i)) := by
    intro x
    apply ContinuousLinearMap.ext
    intro v
    change g x v = (ContinuousLinearMap.apply ℝ M v) (∑ i, (b.coord i).toContinuousLinearMap.smulRight (g x (b i)))
    rw [map_sum]
    simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    simp only [map_smul]
  have hc : ∀ i, ContinuousOn (fun x => (b.coord i).toContinuousLinearMap.smulRight (g x (b i))) S := by
    intro i
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ V M (b.coord i).toContinuousLinearMap).continuous).comp_continuousOn (hg i)
  have key : g = fun x => ∑ i, (b.coord i).toContinuousLinearMap.smulRight (g x (b i)) :=
    funext hrep
  rw [key]
  exact continuousOn_finsetSum _ fun i _ => hc i

end VPFPChaos.Tracking.Core
