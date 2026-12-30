module

public import RieszChaos.ProofsB.EcSPkernelJoint
public import RieszChaos.ProofsB.EcSPhysGrad
public import RieszChaos.ProofsB.EcSPhysDeriv
public import RieszChaos.ProofsB.EcTChain

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

section General

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Joint continuity of the full derivative of a `C¹` map on `[0,T0] × X`. -/
lemma ect_fderivWithin_joint_cont {F : ℝ × X → Y} {T0 : ℝ} (hT0 : 0 < T0)
    (hF : ContDiffOn ℝ 1 F (Icc 0 T0 ×ˢ univ)) :
    ContinuousOn (fun q : ℝ × X => fderivWithin ℝ F (Icc 0 T0 ×ˢ univ) q)
      (Icc 0 T0 ×ˢ univ) :=
  hF.continuousOn_fderivWithin ((uniqueDiffOn_Icc hT0).prod uniqueDiffOn_univ) le_rfl

/-- Time derivative of a `C¹` map along a slice `r ↦ F (r, x)`. -/
lemma ect_time_deriv_eq {F : ℝ × X → Y} {T0 : ℝ} (hT0 : 0 < T0)
    (hF : ContDiffOn ℝ 1 F (Icc 0 T0 ×ˢ univ)) {s : ℝ} (hs : s ∈ Icc 0 T0) (x : X) :
    fderivWithin ℝ (fun r : ℝ => F (r, x)) (Icc 0 T0) s 1 =
      fderivWithin ℝ F (Icc 0 T0 ×ˢ univ) (s, x) (1, 0) := by
  have hF' : HasFDerivWithinAt F (fderivWithin ℝ F (Icc 0 T0 ×ˢ univ) (s, x))
      (Icc 0 T0 ×ˢ univ) (s, x) :=
    ((hF.differentiableOn one_ne_zero) (s, x) ⟨hs, mem_univ x⟩).hasFDerivWithinAt
  have hg : HasDerivWithinAt (fun r : ℝ => (r, x)) ((1 : ℝ), (0 : X)) (Icc 0 T0) s :=
    (hasDerivWithinAt_id s _).prodMk (hasDerivWithinAt_const s _ x)
  have hmaps : MapsTo (fun r : ℝ => (r, x)) (Icc 0 T0) (Icc 0 T0 ×ˢ univ) :=
    fun r hr => ⟨hr, mem_univ _⟩
  have hcomp := hF'.comp_hasDerivWithinAt s hg hmaps
  have hU : UniqueDiffWithinAt ℝ (Icc 0 T0) s := (uniqueDiffOn_Icc hT0) s hs
  exact hcomp.derivWithin hU

/-- Space derivative of a `C¹` map along a slice `w ↦ F (s, w)`. -/
lemma ect_space_deriv_eq {F : ℝ × X → Y} {T0 : ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc 0 T0 ×ˢ univ)) {s : ℝ} (hs : s ∈ Icc 0 T0) (x c : X) :
    fderiv ℝ (fun w : X => F (s, w)) x c =
      fderivWithin ℝ F (Icc 0 T0 ×ˢ univ) (s, x) (0, c) := by
  have hF' : HasFDerivWithinAt F (fderivWithin ℝ F (Icc 0 T0 ×ˢ univ) (s, x))
      (Icc 0 T0 ×ˢ univ) (s, x) :=
    ((hF.differentiableOn one_ne_zero) (s, x) ⟨hs, mem_univ x⟩).hasFDerivWithinAt
  let G : X →L[ℝ] (ℝ × X) := (0 : X →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ X)
  have hg : HasFDerivAt (fun w : X => ((s, w) : ℝ × X)) G x :=
    (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
  have hmaps : MapsTo (fun w : X => ((s, w) : ℝ × X)) univ (Icc 0 T0 ×ˢ univ) :=
    fun w _ => ⟨hs, mem_univ _⟩
  have hcomp := hF'.comp x hg.hasFDerivWithinAt hmaps
  have hfd := hcomp.fderivWithin (uniqueDiffWithinAt_univ)
  rw [fderivWithin_univ] at hfd
  have hfun : (F ∘ fun w : X => ((s, w) : ℝ × X)) = fun w : X => F (s, w) := rfl
  rw [← hfun, hfd]
  simp [G]

end General

end RieszChaos.ProofsB
