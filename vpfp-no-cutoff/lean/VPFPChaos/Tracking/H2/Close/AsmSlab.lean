module

public import VPFPChaos.Tracking.H2.Close.AsmDefs
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# H2 closing, infrastructure: joint continuity of the velocity gradient on the closed slab

For a function `U` which is `C²` on the closed slab `Icc 0 t ×ˢ univ` (with `0 < t`), the
velocity gradient `(s,z) ↦ ∇_v U(s,(z.1,·))(z.2)` is jointly continuous on the slab. The proof
identifies the slice derivative with `fderivWithin` of `U` on the slab, composed with the
velocity embedding, and uses the continuity of `fderivWithin` of a `C²` function on a set with
unique differentials.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory Set Filter Classical
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface

/-- The closed slab `[0,t] × Phase`. -/
abbrev trkH2s_Sl (t : ℝ) : Set (ℝ × Phase) := Icc (0 : ℝ) t ×ˢ (univ : Set Phase)

/-- The velocity embedding `v ↦ (0, (0, v))`. -/
noncomputable def trkH2s_Lv : Pos →L[ℝ] (ℝ × Phase) :=
  (ContinuousLinearMap.inr ℝ ℝ Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos)

/-- The position embedding `x ↦ (0, (x, 0))`. -/
noncomputable def trkH2s_Lx : Pos →L[ℝ] (ℝ × Phase) :=
  (ContinuousLinearMap.inr ℝ ℝ Phase).comp (ContinuousLinearMap.inl ℝ Pos Pos)

/-- The slab is a set with unique differentials when `0 < t`. -/
lemma trkH2s_uniqueDiff {t : ℝ} (ht : 0 < t) : UniqueDiffOn ℝ (trkH2s_Sl t) := by
  unfold trkH2s_Sl
  exact UniqueDiffOn.prod (uniqueDiffOn_Icc ht) uniqueDiffOn_univ

/-- The affine embedding `v ↦ (s, (x, v))` has derivative `trkH2s_Lv`. -/
lemma trkH2s_hasFDerivAt_embV (s : ℝ) (x : Pos) (v : Pos) :
    HasFDerivAt (fun v' : Pos => ((s, (x, v')) : ℝ × Phase)) trkH2s_Lv v := by
  have h1 : HasFDerivAt (fun v' : Pos => (x, v')) (ContinuousLinearMap.inr ℝ Pos Pos) v :=
    (hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)
  have h2 := (hasFDerivAt_const s v).prodMk h1
  convert h2 using 1
  refine ContinuousLinearMap.ext fun w => ?_
  simp [trkH2s_Lv]

/-- Chain rule for the velocity slice: its derivative is the slab derivative composed with the
velocity embedding. -/
lemma trkH2s_fderiv_slice_v {U : ℝ × Phase → ℝ} {t : ℝ} (ht : 0 < t)
    (hU : ContDiffOn ℝ 2 U (trkH2s_Sl t)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (w : Phase) :
    fderiv ℝ (fun v' : Pos => U (s, (w.1, v'))) w.2
      = (fderivWithin ℝ U (trkH2s_Sl t) (s, w)).comp trkH2s_Lv := by
  have hmaps : MapsTo (fun v' : Pos => ((s, (w.1, v')) : ℝ × Phase)) univ (trkH2s_Sl t) :=
    fun v' _ => ⟨hs, mem_univ _⟩
  have hdU : DifferentiableWithinAt ℝ U (trkH2s_Sl t) (s, (w.1, w.2)) :=
    (hU.differentiableOn (by norm_num)) _ ⟨hs, mem_univ _⟩
  have hdι : DifferentiableWithinAt ℝ (fun v' : Pos => ((s, (w.1, v')) : ℝ × Phase)) univ w.2 :=
    (trkH2s_hasFDerivAt_embV s w.1 w.2).differentiableAt.differentiableWithinAt
  have hcomp := fderivWithin_comp (f := fun v' : Pos => ((s, (w.1, v')) : ℝ × Phase))
    (g := U) (s := univ) (t := trkH2s_Sl t) (x := w.2) hdU hdι hmaps uniqueDiffWithinAt_univ
  have hfun : (fun v' : Pos => U (s, (w.1, v'))) = U ∘ (fun v' : Pos => ((s, (w.1, v')) : ℝ × Phase)) :=
    rfl
  have hw : ((s, (w.1, w.2)) : ℝ × Phase) = (s, w) := rfl
  have hL : fderivWithin ℝ (fun v' : Pos => ((s, (w.1, v')) : ℝ × Phase)) univ w.2
      = trkH2s_Lv :=
    ((trkH2s_hasFDerivAt_embV s w.1 w.2).hasFDerivWithinAt).fderivWithin uniqueDiffWithinAt_univ
  rw [hfun, ← fderivWithin_univ, hcomp, hL, hw]

/-- The velocity gradient of the slice is the toDual-image of the slab derivative. -/
lemma trkH2s_gradient_slice_v {U : ℝ × Phase → ℝ} {t : ℝ} (_ht : 0 < t)
    (hU : ContDiffOn ℝ 2 U (trkH2s_Sl t)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) (w : Phase) :
    gradient (fun v' : Pos => U (s, (w.1, v'))) w.2
      = (InnerProductSpace.toDual ℝ Pos).symm ((fderivWithin ℝ U (trkH2s_Sl t) (s, w)).comp trkH2s_Lv) := by
  unfold gradient
  rw [trkH2s_fderiv_slice_v _ht hU hs w]

/-- Joint continuity of the velocity gradient of `U` on the closed slab. -/
lemma trkH2s_gradient_continuousOn {U : ℝ × Phase → ℝ} {t : ℝ} (ht : 0 < t)
    (hU : ContDiffOn ℝ 2 U (trkH2s_Sl t)) :
    ContinuousOn (fun p : ℝ × Phase => gradient (fun v' : Pos => U (p.1, (p.2.1, v'))) p.2.2)
      (trkH2s_Sl t) := by
  have hfd : ContinuousOn (fderivWithin ℝ U (trkH2s_Sl t)) (trkH2s_Sl t) :=
    hU.continuousOn_fderivWithin (trkH2s_uniqueDiff ht) (by norm_num)
  have hcomp : ContinuousOn (fun p : ℝ × Phase =>
      (InnerProductSpace.toDual ℝ Pos).symm ((fderivWithin ℝ U (trkH2s_Sl t) p).comp trkH2s_Lv))
      (trkH2s_Sl t) := by
    refine ((InnerProductSpace.toDual ℝ Pos).symm.continuous.comp_continuousOn
      (hfd.clm_comp continuousOn_const))
  refine hcomp.congr ?_
  intro p hp
  exact trkH2s_gradient_slice_v ht hU hp.1 p.2

/-- The velocity gradient `Gfun` of a backward test is jointly continuous on the closed slab. -/
lemma trkH2s_Gfun_continuousOn {ν t : ℝ} {E : ℝ → Pos → Pos} {u : ℝ → Phase → ℝ}
    {Gfun : ℝ → Phase → Pos} (ht : 0 < t) (hB : trkH2_Backward ν t E u Gfun) :
    ContinuousOn (fun p : ℝ × Phase => Gfun p.1 p.2) (trkH2s_Sl t) := by
  have hU : ContDiffOn ℝ 2 (fun p : ℝ × Phase => u p.1 p.2) (trkH2s_Sl t) := hB.contDiffOn
  have h := trkH2s_gradient_continuousOn (U := fun p : ℝ × Phase => u p.1 p.2) ht hU
  refine h.congr ?_
  intro p _
  simp only [hB.grad_eq]

end VPFPChaos.Tracking.H2.Close
