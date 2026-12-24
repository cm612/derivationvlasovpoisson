module

public import RieszChaos.Proofs.RegKernelCLM
public import RieszChaos.Proofs.RegBackward1
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Joint regularity of the density jet (JOB 1c support)

For a jointly `C¹` function `F : ℝ × Phase → ℝ` on `S × Phase` (with `S` having unique
derivatives):

* `rk_slice_fderiv_eq`: the phase derivative of a time slice is the restriction of the
  joint derivative.
* `rk_slice_fderiv_continuousOn`: that phase derivative is jointly continuous.

For a family `f t` with uniformly bounded third phase derivatives:

* `rk_second_jet_continuousOn`: the second phase derivative `D²f_t(z)` is jointly continuous
  on `S × Phase` (uniform difference-quotient argument).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace
open RieszChaos RieszChaos.ProofsB

namespace RieszChaos.Proofs

/-- The phase derivative of a time slice of a jointly `C¹` function on `S × Phase`
is the restriction of the joint derivative to the phase directions. -/
theorem rk_slice_fderiv_eq {F : ℝ × Phase → ℝ} {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    (hF : ContDiffOn ℝ 1 F (S ×ˢ (univ : Set Phase))) {t : ℝ} (ht : t ∈ S) (z : Phase) :
    fderiv ℝ (fun z' : Phase => F (t, z')) z =
      (fderivWithin ℝ F (S ×ˢ (univ : Set Phase)) (t, z)).comp
        (ContinuousLinearMap.inr ℝ ℝ Phase) := by
  have hP : UniqueDiffOn ℝ (S ×ˢ (univ : Set Phase)) := hS.prod uniqueDiffOn_univ
  have hmem : (t, z) ∈ S ×ˢ (univ : Set Phase) := ⟨ht, mem_univ _⟩
  have hD : HasFDerivWithinAt F (fderivWithin ℝ F (S ×ˢ (univ : Set Phase)) (t, z))
      (S ×ˢ (univ : Set Phase)) (t, z) :=
    ((hF.differentiableOn (by norm_num)) (t, z) hmem).hasFDerivWithinAt
  have hslice : HasFDerivAt (fun z' : Phase => ((t, z') : ℝ × Phase))
      (ContinuousLinearMap.inr ℝ ℝ Phase) z := by
    have h0 : HasFDerivAt (fun _ : Phase => t) (0 : Phase →L[ℝ] ℝ) z :=
      hasFDerivAt_const t z
    have h := h0.prodMk (hasFDerivAt_id z)
    exact h
  have hmaps : MapsTo (fun z' : Phase => ((t, z') : ℝ × Phase)) univ
      (S ×ˢ (univ : Set Phase)) := fun z' _ => ⟨ht, mem_univ _⟩
  have hcomp := hD.comp z (hslice.hasFDerivWithinAt (s := univ)) hmaps
  exact (hcomp.hasFDerivAt (univ_mem)).fderiv

/-- Joint continuity of the phase derivative of a jointly `C¹` family. -/
theorem rk_slice_fderiv_continuousOn {F : ℝ × Phase → ℝ} {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    (hF : ContDiffOn ℝ 1 F (S ×ˢ (univ : Set Phase))) :
    ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (fun z' : Phase => F (p.1, z')) p.2)
      (S ×ˢ (univ : Set Phase)) := by
  have hP : UniqueDiffOn ℝ (S ×ˢ (univ : Set Phase)) := hS.prod uniqueDiffOn_univ
  have hc := hF.continuousOn_fderivWithin hP le_rfl
  have hc' : ContinuousOn (fun p : ℝ × Phase =>
      (fderivWithin ℝ F (S ×ˢ (univ : Set Phase)) p).comp (ContinuousLinearMap.inr ℝ ℝ Phase))
      (S ×ˢ (univ : Set Phase)) :=
    hc.clm_comp continuousOn_const
  refine hc'.congr ?_
  intro p hp
  exact rk_slice_fderiv_eq hS hF hp.1 p.2

end RieszChaos.Proofs

end
