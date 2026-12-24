module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Generic continuity lemmas for operator-valued maps (JOB 1c support)

* `rk_clm_continuousOn_of_apply`: a map into `E →L F` with `E` finite-dimensional is
  continuous in operator norm as soon as every evaluation `x ↦ H x v` is continuous.
* `rk_uniform_limit_clm_continuousOn`: a uniform limit (operator norm) of continuous
  operator-valued maps is continuous.
-/

@[expose] public section

open Filter Topology Set

namespace RieszChaos.Proofs

/-- A map `H : X → (E →L[ℝ] F)` from a topological space into operator-valued maps, with a
finite-dimensional domain `E`, is continuous on `s` in operator norm as soon as every
evaluation `x ↦ H x v` is continuous on `s`. -/
theorem rk_clm_continuousOn_of_apply {X : Type*} [TopologicalSpace X] {s : Set X}
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (H : X → (E →L[ℝ] F))
    (hH : ∀ v : E, ContinuousOn (fun x => H x v) s) : ContinuousOn H s := by
  let b := Module.finBasis ℝ E
  let c : Fin (Module.finrank ℝ E) → (E →L[ℝ] ℝ) := fun j => LinearMap.toContinuousLinearMap (b.coord j)
  have hrep : ∀ x, H x = ∑ j, (c j).smulRight (H x (b j)) := by
    intro x
    ext v
    simp [ContinuousLinearMap.smulRight_apply]
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    rfl
  have hfun : H = fun x => ∑ j, (c j).smulRight (H x (b j)) :=
    funext hrep
  rw [hfun]
  refine continuousOn_finsetSum _ fun j _ => ?_
  have hcont : ∀ c : E →L[ℝ] ℝ, Continuous fun y : F => c.smulRight y := fun c => by
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E F c).continuous
  exact (hcont _).comp_continuousOn (hH (b j))

/-- Uniform (operator-norm) limits of continuous operator-valued maps are continuous. -/
theorem rk_clm_continuousOn_of_tendstoUniformlyOn {X : Type*} [TopologicalSpace X]
    {s : Set X} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} {l : Filter ι} [l.NeBot]
    (G : ι → X → (E →L[ℝ] F)) (H : X → (E →L[ℝ] F))
    (hG : ∀ i, ContinuousOn (G i) s)
    (hlim : TendstoUniformlyOn G H l s) : ContinuousOn H s :=
  hlim.continuousOn (Filter.Eventually.of_forall hG).frequently

end RieszChaos.Proofs

end
