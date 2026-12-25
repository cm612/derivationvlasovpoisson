module

public import RieszChaos.ProofsB.BackwardFlowBounds
public import RieszChaos.Loss.PathLossFieldDefs
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

noncomputable section


/-! ## Derivative helpers on the time-phase cylinder `[0,T+1] × Phase` -/

/-- The product cylinder `[0,T+1] × Phase` has the unique differentiability
property. -/
lemma m12_uniqueDiffOn_cylinder {T : ℝ} (hT : 0 < T) :
    UniqueDiffOn ℝ ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) := by
  have h0 : (0 : ℝ) < T + 1 := by linarith
  exact (uniqueDiffOn_Icc h0).prod uniqueDiffOn_univ

/-- Time-slice derivative of a `C¹` function on the cylinder. -/
lemma m12_slice_time_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℝ × Phase → E} {S : Set ℝ} {s : ℝ} {z : Phase}
    (hH : ContDiffOn ℝ 1 H (S ×ˢ (Set.univ : Set Phase)))
    (hs : s ∈ S) :
    HasDerivWithinAt (fun r : ℝ => H (r, z))
      (fderivWithin ℝ H (S ×ˢ (Set.univ : Set Phase)) (s, z) (1, (0 : Phase))) S s := by
  have hmem : (s, z) ∈ S ×ˢ (Set.univ : Set Phase) := ⟨hs, Set.mem_univ z⟩
  have hFd : HasFDerivWithinAt H
      (fderivWithin ℝ H (S ×ˢ (Set.univ : Set Phase)) (s, z))
      (S ×ˢ (Set.univ : Set Phase)) (s, z) :=
    (hH.contDiffWithinAt hmem).differentiableWithinAt (by norm_num) |>.hasFDerivWithinAt
  have hγ : HasDerivWithinAt (fun r : ℝ => (r, z)) ((1 : ℝ), (0 : Phase)) S s :=
    (hasDerivAt_id' s).hasDerivWithinAt.prodMk (hasDerivWithinAt_const (c := z) (s := S) (x := s))
  have hmaps : MapsTo (fun r : ℝ => (r, z)) S (S ×ˢ (Set.univ : Set Phase)) :=
    fun r hr => ⟨hr, Set.mem_univ z⟩
  have hcomp := hFd.comp_hasDerivWithinAt s hγ hmaps
  simpa [Function.comp_def] using hcomp

/-- Phase-slice derivative of a `C¹` function on the cylinder. -/
lemma m12_slice_phase_hasDerivWithinAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℝ × Phase → E} {S : Set ℝ} {s : ℝ} {z v : Phase}
    (hH : ContDiffOn ℝ 1 H (S ×ˢ (Set.univ : Set Phase)))
    (hs : s ∈ S) :
    HasDerivWithinAt (fun r : ℝ => H (s, z + r • v))
      (fderivWithin ℝ H (S ×ˢ (Set.univ : Set Phase)) (s, z) ((0 : ℝ), v))
      (Set.univ : Set ℝ) 0 := by
  have hmem : (s, z) ∈ S ×ˢ (Set.univ : Set Phase) := ⟨hs, Set.mem_univ z⟩
  have hFd : HasFDerivWithinAt H
      (fderivWithin ℝ H (S ×ˢ (Set.univ : Set Phase)) (s, z))
      (S ×ˢ (Set.univ : Set Phase)) (s, z) :=
    (hH.contDiffWithinAt hmem).differentiableWithinAt (by norm_num) |>.hasFDerivWithinAt
  have hγ : HasDerivWithinAt (fun r : ℝ => (s, z + r • v)) ((0 : ℝ), v)
      (Set.univ : Set ℝ) 0 := by
    have h1 : HasDerivWithinAt (fun _ : ℝ => s) (0 : ℝ) univ 0 :=
      hasDerivWithinAt_const (c := s) (s := univ) (x := 0)
    have h2 : HasDerivWithinAt (fun r : ℝ => z + r • v) v univ 0 := by
      have h : HasDerivAt (fun r : ℝ => z + r • v) v 0 := by
        have h0 := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
        simpa using h0
      exact h.hasDerivWithinAt
    exact h1.prodMk h2
  have hmaps : MapsTo (fun r : ℝ => (s, z + r • v)) (Set.univ : Set ℝ)
      (S ×ˢ (Set.univ : Set Phase)) :=
    fun r _ => ⟨hs, Set.mem_univ _⟩
  have hcomp := hFd.comp_hasDerivWithinAt_of_eq 0 hγ hmaps (by simp)
  simpa [Function.comp_def] using hcomp

/-- Linearity of `fderivWithin` on the product: splitting off the time
component. -/
lemma m12_fderivWithin_prod_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : ℝ × Phase → E} {S : Set ℝ} {s : ℝ} {z : Phase}
    (dt : ℝ) (dv : Phase) :
    fderivWithin ℝ H (S ×ˢ (Set.univ : Set Phase)) (s, z) (dt, dv)
      = dt • fderivWithin ℝ H (S ×ˢ (Set.univ : Set Phase)) (s, z) (1, (0 : Phase))
        + fderivWithin ℝ H (S ×ˢ (Set.univ : Set Phase)) (s, z) ((0 : ℝ), dv) := by
  have hv : ((dt, dv) : ℝ × Phase)
      = dt • ((1 : ℝ), (0 : Phase)) + ((0 : ℝ), dv) := by
    ext <;> simp
  rw [hv, map_add, map_smul]

/-- Identifying the partial derivatives of the jointly `C¹` evaluation map
`(t,z) ↦ a t z`: the time-slot derivative is `D`, the phase-slot derivative
is `fderiv (a s) z`. -/
lemma m12_fderivWithin_joint_eval_apply {T : ℝ} {a : ℝ → Phase → ℝ} {D : ℝ}
    {s : ℝ} (hT : 0 < T) (hs : s ∈ profileTimeInterval T) {z : Phase}
    (hA : ContDiffOn ℝ 1 (fun p : ℝ × Phase => a p.1 p.2)
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)))
    (htime : HasDerivWithinAt (fun r : ℝ => a r z) (D : ℝ) (profileTimeInterval T) s)
    (hslice : ContDiff ℝ 1 (a s))
    (dt : ℝ) (dv : Phase) :
    fderivWithin ℝ (fun p : ℝ × Phase => a p.1 p.2)
        ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (s, z) (dt, dv)
      = dt * D + fderiv ℝ (a s) z dv := by
  set S : Set ℝ := profileTimeInterval T with hSdef
  have hUdS : UniqueDiffWithinAt ℝ S s :=
    (uniqueDiffOn_Icc (show (0 : ℝ) < T + 1 by linarith [hT])).uniqueDiffWithinAt hs
  have h1 : fderivWithin ℝ (fun p : ℝ × Phase => a p.1 p.2)
        (S ×ˢ (Set.univ : Set Phase)) (s, z) (1, (0 : Phase)) = D := by
    have hslice_time := m12_slice_time_hasDerivWithinAt (H := fun p : ℝ × Phase => a p.1 p.2)
      (S := S) (s := s) (z := z) hA hs
    exact hUdS.eq_deriv S hslice_time htime
  have h2 : fderivWithin ℝ (fun p : ℝ × Phase => a p.1 p.2)
        (S ×ˢ (Set.univ : Set Phase)) (s, z) ((0 : ℝ), dv)
      = fderiv ℝ (a s) z dv := by
    have hslice_phase := m12_slice_phase_hasDerivWithinAt (H := fun p : ℝ × Phase => a p.1 p.2)
      (S := S) (s := s) (z := z) (v := dv) hA hs
    have hder : HasFDerivAt (a s) (fderiv ℝ (a s) z) z :=
      (hslice.differentiable (by norm_num)).differentiableAt.hasFDerivAt
    have hcurve : HasDerivAt (fun r : ℝ => z + r • dv) dv 0 := by
      have h := ((hasDerivAt_id' (0 : ℝ)).smul_const dv).const_add z
      simpa using h
    have htarget : HasDerivAt (fun r : ℝ => a s (z + r • dv)) (fderiv ℝ (a s) z dv) 0 := by
      have hc := hder.comp_hasDerivAt_of_eq 0 hcurve (by simp)
      simpa [Function.comp_def] using hc
    have htarget' : HasDerivWithinAt (fun r : ℝ => a s (z + r • dv))
        (fderiv ℝ (a s) z dv) (Set.univ : Set ℝ) 0 := htarget.hasDerivWithinAt
    exact (uniqueDiffWithinAt_univ).eq_deriv univ hslice_phase htarget'
  have hsplit := m12_fderivWithin_prod_split (H := fun p : ℝ × Phase => a p.1 p.2)
    (S := S) (s := s) (z := z) dt dv
  rw [hsplit, h1, h2, smul_eq_mul]



/-- Time derivative of the backward characteristic `t ↦ Φ 0 t z` inside the
profile interval: it equals `- D_z Φ_{0,s}(z) · vlasovField_s(z)`. -/
lemma m12_backwardCharacteristic_hasDerivWithinAt {T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (z : Phase) :
    HasDerivWithinAt (fun r : ℝ => Φ 0 r z)
      (- fderiv ℝ (fun w : Phase => Φ 0 s w) z (vlasovField 2 f s z))
      (profileTimeInterval T) s := by
  have hFb : ContDiffOn ℝ 1 (fun p : ℝ × Phase => Φ 0 p.1 p.2)
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) :=
    hframe.characteristics.contDiffOn_backward
  have h0S : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
  have hUdS : UniqueDiffWithinAt ℝ (profileTimeInterval T) s :=
    (uniqueDiffOn_Icc (show (0 : ℝ) < T + 1 by linarith [hbase.hT])).uniqueDiffWithinAt hs
  have hFd : HasFDerivWithinAt (fun p : ℝ × Phase => Φ 0 p.1 p.2)
      (fderivWithin ℝ (fun p : ℝ × Phase => Φ 0 p.1 p.2)
        ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (s, z))
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (s, z) :=
    (hFb.contDiffWithinAt ⟨hs, Set.mem_univ z⟩).differentiableWithinAt (by norm_num)
      |>.hasFDerivWithinAt
  have hslice_time := m12_slice_time_hasDerivWithinAt
    (H := fun p : ℝ × Phase => Φ 0 p.1 p.2) (S := profileTimeInterval T)
    (s := s) (z := z) hFb hs
  have hPhi : ContDiff ℝ 1 (fun w : Phase => Φ 0 s w) := bp_flow_back_contDiff hframe hs
  have hphase : fderivWithin ℝ (fun p : ℝ × Phase => Φ 0 p.1 p.2)
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (s, z)
      ((0 : ℝ), vlasovField 2 f s z)
      = fderiv ℝ (fun w : Phase => Φ 0 s w) z (vlasovField 2 f s z) := by
    have hslice_phase := m12_slice_phase_hasDerivWithinAt
      (H := fun p : ℝ × Phase => Φ 0 p.1 p.2) (S := profileTimeInterval T)
      (s := s) (z := z) (v := vlasovField 2 f s z) hFb hs
    have hder : HasFDerivAt (fun w : Phase => Φ 0 s w)
        (fderiv ℝ (fun w : Phase => Φ 0 s w) z) z :=
      (hPhi.differentiable (by norm_num)).differentiableAt.hasFDerivAt
    have hcurve : HasDerivAt (fun r : ℝ => z + r • vlasovField 2 f s z)
        (vlasovField 2 f s z) 0 := by
      have h0 := ((hasDerivAt_id' (0 : ℝ)).smul_const (vlasovField 2 f s z)).const_add z
      simpa using h0
    have htarget : HasDerivAt
        (fun r : ℝ => (fun w : Phase => Φ 0 s w) (z + r • vlasovField 2 f s z))
        (fderiv ℝ (fun w : Phase => Φ 0 s w) z (vlasovField 2 f s z)) 0 := by
      have hc := hder.comp_hasDerivAt_of_eq 0 hcurve (by simp)
      simpa [Function.comp_def] using hc
    exact (uniqueDiffWithinAt_univ).eq_deriv univ hslice_phase htarget.hasDerivWithinAt
  have hβ : HasDerivWithinAt (fun r : ℝ => (r, Φ r s z))
      ((1 : ℝ), vlasovField 2 f s z) (profileTimeInterval T) s := by
    have h1 : HasDerivWithinAt (fun r : ℝ => r) (1 : ℝ) (profileTimeInterval T) s :=
      (hasDerivAt_id' s).hasDerivWithinAt
    have h2 : HasDerivWithinAt (fun r : ℝ => Φ r s z) (vlasovField 2 f s z)
        (profileTimeInterval T) s := by
      have hd := hframe.characteristics.deriv s hs s hs z
      simpa [hframe.characteristics.identity s hs z] using hd
    exact h1.prodMk h2
  have hmaps : MapsTo (fun r : ℝ => (r, Φ r s z)) (profileTimeInterval T)
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) :=
    fun r hr => ⟨hr, Set.mem_univ _⟩
  have hcomp := hFd.comp_hasDerivWithinAt_of_eq s hβ hmaps (by simp [hframe.characteristics.identity s hs z])
  have hcomp' : HasDerivWithinAt (fun r : ℝ => Φ 0 r (Φ r s z))
      (fderivWithin ℝ (fun p : ℝ × Phase => Φ 0 p.1 p.2)
        ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (s, z)
        ((1 : ℝ), vlasovField 2 f s z)) (profileTimeInterval T) s := by
    simpa [Function.comp_def] using hcomp
  have hconst : HasDerivWithinAt (fun r : ℝ => Φ 0 r (Φ r s z)) (0 : Phase)
      (profileTimeInterval T) s := by
    exact (hasDerivWithinAt_const (c := Φ 0 s z) (s := profileTimeInterval T) (x := s)).congr_of_mem
      (fun r hr => hframe.characteristics.composition 0 h0S r hr s hs z) hs
  have hzero : fderivWithin ℝ (fun p : ℝ × Phase => Φ 0 p.1 p.2)
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (s, z)
      ((1 : ℝ), vlasovField 2 f s z) = 0 :=
    hUdS.eq_deriv (profileTimeInterval T) hcomp' hconst
  have hsplit := m12_fderivWithin_prod_split
    (H := fun p : ℝ × Phase => Φ 0 p.1 p.2) (S := profileTimeInterval T)
    (s := s) (z := z) (1 : ℝ) (vlasovField 2 f s z)
  rw [hzero, hphase, one_smul] at hsplit
  have hv : fderivWithin ℝ (fun p : ℝ × Phase => Φ 0 p.1 p.2)
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (s, z) (1, (0 : Phase))
      = - fderiv ℝ (fun w : Phase => Φ 0 s w) z (vlasovField 2 f s z) :=
    eq_neg_of_add_eq_zero_left hsplit.symm
  have htime' : HasDerivWithinAt (fun r : ℝ => Φ 0 r z)
      (fderivWithin ℝ (fun p : ℝ × Phase => Φ 0 p.1 p.2)
        ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (s, z) (1, (0 : Phase)))
      (profileTimeInterval T) s := by
    simpa using hslice_time
  rwa [hv] at htime'



/-- Joint derivative of `(t,z) ↦ a t (Φ 0 t z)` at `(s,z)` in the direction
`(1, xdot)`, using the time derivative of `Φ 0 · z`. -/
lemma m12_joint_composed_fderiv_apply {T : ℝ} {f : ℝ → Phase → ℝ}
    {a : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {D : ℝ}
    {s : ℝ} (hT : 0 < T) (hs : s ∈ profileTimeInterval T) {z : Phase}
    (hA : ContDiffOn ℝ 1 (fun p : ℝ × Phase => a p.1 p.2)
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)))
    (hFb : ContDiffOn ℝ 1 (fun p : ℝ × Phase => Φ 0 p.1 p.2)
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)))
    (hslice : ContDiff ℝ 1 (a s))
    (hPhi : ContDiff ℝ 1 (fun w : Phase => Φ 0 s w))
    (htime : HasDerivWithinAt (fun r : ℝ => a r (Φ 0 s z)) D (profileTimeInterval T) s)
    (hcharTime : HasDerivWithinAt (fun r : ℝ => Φ 0 r z)
      (- fderiv ℝ (fun w : Phase => Φ 0 s w) z (vlasovField 2 f s z))
      (profileTimeInterval T) s)
    (xdot : Phase) :
    fderivWithin ℝ (fun p : ℝ × Phase => a p.1 (Φ 0 p.1 p.2))
        ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (s, z) ((1 : ℝ), xdot)
      = D + fderiv ℝ (a s) (Φ 0 s z)
          (fderiv ℝ (fun w : Phase => Φ 0 s w) z (xdot - vlasovField 2 f s z)) := by
  have hUdC : UniqueDiffWithinAt ℝ
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (s, z) :=
    (m12_uniqueDiffOn_cylinder hT) _ ⟨hs, Set.mem_univ z⟩
  have hUdS : UniqueDiffWithinAt ℝ (profileTimeInterval T) s :=
    (uniqueDiffOn_Icc (show (0 : ℝ) < T + 1 by linarith [hT])).uniqueDiffWithinAt hs
  have hAdiff : DifferentiableWithinAt ℝ (fun p : ℝ × Phase => a p.1 p.2)
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (s, Φ 0 s z) :=
    (hA.contDiffWithinAt ⟨hs, Set.mem_univ _⟩).differentiableWithinAt (by norm_num)
  have hFbdiff : DifferentiableWithinAt ℝ (fun p : ℝ × Phase => Φ 0 p.1 p.2)
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (s, z) :=
    (hFb.contDiffWithinAt ⟨hs, Set.mem_univ z⟩).differentiableWithinAt (by norm_num)
  have hBdiff : DifferentiableWithinAt ℝ (fun p : ℝ × Phase => (p.1, Φ 0 p.1 p.2))
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (s, z) :=
    ((hasFDerivWithinAt_fst (𝕜 := ℝ)).differentiableWithinAt).prodMk hFbdiff
  have hmapsB : MapsTo (fun p : ℝ × Phase => (p.1, Φ 0 p.1 p.2))
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase))
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) :=
    fun p hp => ⟨hp.1, Set.mem_univ _⟩
  -- chain rule `G = A ∘ B`
  have hcomp := fderivWithin_comp (𝕜 := ℝ)
    (g := fun p : ℝ × Phase => a p.1 p.2)
    (f := fun p : ℝ × Phase => (p.1, Φ 0 p.1 p.2))
    (t := (profileTimeInterval T) ×ˢ (Set.univ : Set Phase))
    (s := (profileTimeInterval T) ×ˢ (Set.univ : Set Phase))
    (x := (s, z)) hAdiff hBdiff hmapsB hUdC
  -- derivative of B
  have hFbFd : HasFDerivWithinAt (fun p : ℝ × Phase => Φ 0 p.1 p.2)
      (fderivWithin ℝ (fun p : ℝ × Phase => Φ 0 p.1 p.2)
        ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (s, z))
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (s, z) :=
    hFbdiff.hasFDerivWithinAt
  have hBfd := (hasFDerivWithinAt_fst (𝕜 := ℝ)).prodMk hFbFd
  have hBfderiv : fderivWithin ℝ (fun p : ℝ × Phase => (p.1, Φ 0 p.1 p.2))
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (s, z)
      = (ContinuousLinearMap.fst ℝ ℝ Phase).prod
          (fderivWithin ℝ (fun p : ℝ × Phase => Φ 0 p.1 p.2)
            ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (s, z)) :=
    hBfd.fderivWithin hUdC
  -- time derivative of `Φ 0 · z`
  have hslice_t := m12_slice_time_hasDerivWithinAt
    (H := fun p : ℝ × Phase => Φ 0 p.1 p.2) (S := profileTimeInterval T)
    (s := s) (z := z) hFb hs
  have hFb_time : fderivWithin ℝ (fun p : ℝ × Phase => Φ 0 p.1 p.2)
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (s, z) (1, (0 : Phase))
      = - fderiv ℝ (fun w : Phase => Φ 0 s w) z (vlasovField 2 f s z) :=
    hUdS.eq_deriv (profileTimeInterval T) hslice_t hcharTime
  -- phase derivative of `Φ 0 s`
  have hFb_phase : fderivWithin ℝ (fun p : ℝ × Phase => Φ 0 p.1 p.2)
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (s, z) ((0 : ℝ), xdot)
      = fderiv ℝ (fun w : Phase => Φ 0 s w) z xdot := by
    have hslice_p := m12_slice_phase_hasDerivWithinAt
      (H := fun p : ℝ × Phase => Φ 0 p.1 p.2) (S := profileTimeInterval T)
      (s := s) (z := z) (v := xdot) hFb hs
    have hder : HasFDerivAt (fun w : Phase => Φ 0 s w)
        (fderiv ℝ (fun w : Phase => Φ 0 s w) z) z :=
      (hPhi.differentiable (by norm_num)).differentiableAt.hasFDerivAt
    have hcurve : HasDerivAt (fun r : ℝ => z + r • xdot) xdot 0 := by
      have h0 := ((hasDerivAt_id' (0 : ℝ)).smul_const xdot).const_add z
      simpa using h0
    have htarget : HasDerivAt (fun r : ℝ => (fun w : Phase => Φ 0 s w) (z + r • xdot))
        (fderiv ℝ (fun w : Phase => Φ 0 s w) z xdot) 0 := by
      have hc := hder.comp_hasDerivAt_of_eq 0 hcurve (by simp)
      simpa [Function.comp_def] using hc
    exact (uniqueDiffWithinAt_univ).eq_deriv univ hslice_p htarget.hasDerivWithinAt
  have hFb_val : fderivWithin ℝ (fun p : ℝ × Phase => Φ 0 p.1 p.2)
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (s, z) ((1 : ℝ), xdot)
      = fderiv ℝ (fun w : Phase => Φ 0 s w) z (xdot - vlasovField 2 f s z) := by
    have hsplit := m12_fderivWithin_prod_split
      (H := fun p : ℝ × Phase => Φ 0 p.1 p.2) (S := profileTimeInterval T)
      (s := s) (z := z) (1 : ℝ) xdot
    rw [hsplit, hFb_time, hFb_phase, one_smul, map_sub, sub_eq_add_neg, add_comm]
  -- derivative of A in the time slot
  have hA_val : fderivWithin ℝ (fun p : ℝ × Phase => a p.1 p.2)
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (s, Φ 0 s z)
      ((1 : ℝ), fderiv ℝ (fun w : Phase => Φ 0 s w) z (xdot - vlasovField 2 f s z))
      = D + fderiv ℝ (a s) (Φ 0 s z)
          (fderiv ℝ (fun w : Phase => Φ 0 s w) z (xdot - vlasovField 2 f s z)) := by
    rw [m12_fderivWithin_joint_eval_apply (hT := hT) (hs := hs) (a := a) (D := D)
      (z := Φ 0 s z) hA htime hslice (dt := 1) (dv := _)]
    ring
  -- assemble
  have hGval : fderivWithin ℝ (fun p : ℝ × Phase => a p.1 (Φ 0 p.1 p.2))
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (s, z) ((1 : ℝ), xdot)
      = fderivWithin ℝ (fun p : ℝ × Phase => a p.1 p.2)
          ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (s, Φ 0 s z)
          (fderivWithin ℝ (fun p : ℝ × Phase => (p.1, Φ 0 p.1 p.2))
            ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (s, z) ((1 : ℝ), xdot)) := by
    have h := congrArg (fun L => L ((1 : ℝ), xdot)) hcomp
    simpa [Function.comp_def] using h
  rw [hGval]
  have hBval : fderivWithin ℝ (fun p : ℝ × Phase => (p.1, Φ 0 p.1 p.2))
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (s, z) ((1 : ℝ), xdot)
      = ((1 : ℝ), fderivWithin ℝ (fun p : ℝ × Phase => Φ 0 p.1 p.2)
          ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (s, z) ((1 : ℝ), xdot)) := by
    rw [hBfderiv]
    rfl
  rw [hBval, hFb_val]
  exact hA_val


/-- **Transport identity.** On collision-free configurations, the
`derivWithin` defining `pathLossTransportDerivative` of the empirical-field
observable equals the explicit finite sum obtained from the backward-test
equation and the `N`-particle Newton acceleration. -/
theorem pathLossTransportDerivative_eq_formula {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame 2 T f Φ)
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {a : ℝ → Phase → ℝ} (ha : IsBackwardTest 2 T f Φ a)
    {A : ℝ} (hA : IsCbOneBound (a s) A)
    {Z : Config N} (hZ : IsCollisionFree Z) :
    pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s Z
      = (N : ℝ) ^ (-(1 / 2 : ℝ)) *
          ∑ i : Fin N,
            ((∫ z' : Phase,
                transposedKernel (pulledBackKernel 2 f Φ s) (Φ 0 s (Z i)) z' * a s z'
                  ∂(vlasovMeasure f 0))
              + fderiv ℝ (fun u : Phase => a s (Φ 0 s u)) (Z i)
                  ((0 : Pos), rieszAcceleration 2 Z i - rieszField 2 f s (position (Z i)))) := by
  have hT0 : (0 : ℝ) < T := hbase.hT
  have hT1 : (0 : ℝ) < T + 1 := by linarith
  have hsS : s ∈ profileTimeInterval T := ⟨hs.1, le_trans hs.2 (by linarith)⟩
  have hUdS : UniqueDiffWithinAt ℝ (profileTimeInterval T) s :=
    (uniqueDiffOn_Icc hT1).uniqueDiffWithinAt hsS
  have hAcd : ContDiffOn ℝ 1 (fun p : ℝ × Phase => a p.1 p.2)
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) := ha.contDiffOn
  have hFb : ContDiffOn ℝ 1 (fun p : ℝ × Phase => Φ 0 p.1 p.2)
      ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) :=
    hframe.characteristics.contDiffOn_backward
  have hslice : ContDiff ℝ 1 (a s) := hA.2.1
  have hPhi : ContDiff ℝ 1 (fun w : Phase => Φ 0 s w) := bp_flow_back_contDiff hframe hsS
  have hterm : ∀ i : Fin N,
      HasDerivWithinAt (fun t : ℝ => a t (Φ 0 t ((S (t - s) Z) i)))
        ((∫ z' : Phase,
            transposedKernel (pulledBackKernel 2 f Φ s) (Φ 0 s (Z i)) z' * a s z'
              ∂(vlasovMeasure f 0))
          + fderiv ℝ (fun u : Phase => a s (Φ 0 s u)) (Z i)
              ((0 : Pos), rieszAcceleration 2 Z i - rieszField 2 f s (position (Z i))))
        (profileTimeInterval T) s := by
    intro i
    have h0 : HasDerivAt (fun r : ℝ => S r Z) (rieszParticleField 2 Z) 0 := by
      have hd := hS.deriv 0 Z hZ
      rw [hS.zero Z] at hd
      exact hd
    have hsub : HasDerivAt (fun t : ℝ => t - s) (1 : ℝ) s := by
      simpa using (hasDerivAt_id s).sub_const s
    have hFlow := h0.scomp_of_eq s hsub (by simp : (0 : ℝ) = s - s)
    have hFlow_i : HasDerivAt (fun t : ℝ => (S (t - s) Z) i)
        ((rieszParticleField 2 Z) i) s := by
      have hp := (hasDerivAt_pi.mp hFlow) i
      simpa using hp
    have hcurve : HasDerivWithinAt (fun t : ℝ => (t, (S (t - s) Z) i))
        ((1 : ℝ), (rieszParticleField 2 Z) i) (profileTimeInterval T) s :=
      (hasDerivAt_id' s).hasDerivWithinAt.prodMk hFlow_i.hasDerivWithinAt
    have hB : ContDiffOn ℝ 1 (fun p : ℝ × Phase => (p.1, Φ 0 p.1 p.2))
        ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) :=
      contDiffOn_fst.prodMk hFb
    have hG : ContDiffOn ℝ 1 (fun p : ℝ × Phase => a p.1 (Φ 0 p.1 p.2))
        ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) := by
      have hc := hAcd.comp hB (fun p hp => ⟨hp.1, Set.mem_univ _⟩)
      simpa [Function.comp_def] using hc
    have hGfd : HasFDerivWithinAt (fun p : ℝ × Phase => a p.1 (Φ 0 p.1 p.2))
        (fderivWithin ℝ (fun p : ℝ × Phase => a p.1 (Φ 0 p.1 p.2))
          ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (s, Z i))
        ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (s, Z i) :=
      (hG.contDiffWithinAt ⟨hsS, Set.mem_univ _⟩).differentiableWithinAt (by norm_num)
        |>.hasFDerivWithinAt
    have hmaps : MapsTo (fun t : ℝ => (t, (S (t - s) Z) i)) (profileTimeInterval T)
        ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) :=
      fun r hr => ⟨hr, Set.mem_univ _⟩
    have hcomp := hGfd.comp_hasDerivWithinAt_of_eq s hcurve hmaps (by simp [hS.zero Z])
    have hval : fderivWithin ℝ (fun p : ℝ × Phase => a p.1 (Φ 0 p.1 p.2))
        ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (s, Z i)
        ((1 : ℝ), (rieszParticleField 2 Z) i)
        = (∫ z' : Phase,
            transposedKernel (pulledBackKernel 2 f Φ s) (Φ 0 s (Z i)) z' * a s z'
              ∂(vlasovMeasure f 0))
          + fderiv ℝ (fun u : Phase => a s (Φ 0 s u)) (Z i)
              ((0 : Pos), rieszAcceleration 2 Z i - rieszField 2 f s (position (Z i))) := by
      have hcharTime := m12_backwardCharacteristic_hasDerivWithinAt hbase hframe hsS (Z i)
      have htime : HasDerivWithinAt (fun r : ℝ => a r (Φ 0 s (Z i)))
          (∫ z' : Phase,
            transposedKernel (pulledBackKernel 2 f Φ s) (Φ 0 s (Z i)) z' * a s z'
              ∂(vlasovMeasure f 0))
          (profileTimeInterval T) s :=
        ha.equation s hsS (Φ 0 s (Z i))
      have hj := m12_joint_composed_fderiv_apply (f := f) (a := a) (Φ := Φ)
        (D := ∫ z' : Phase,
            transposedKernel (pulledBackKernel 2 f Φ s) (Φ 0 s (Z i)) z' * a s z'
              ∂(vlasovMeasure f 0))
        hT0 hsS (z := Z i) hAcd hFb hslice hPhi htime hcharTime ((rieszParticleField 2 Z) i)
      rw [hj]
      -- rewrite the phase derivative of `a s ∘ Φ 0 s`
      have hcomp_a : fderiv ℝ (fun u : Phase => a s (Φ 0 s u)) (Z i)
            ((rieszParticleField 2 Z) i - vlasovField 2 f s (Z i))
          = fderiv ℝ (a s) (Φ 0 s (Z i))
              (fderiv ℝ (fun w : Phase => Φ 0 s w) (Z i)
                ((rieszParticleField 2 Z) i - vlasovField 2 f s (Z i))) := by
        have hg : DifferentiableAt ℝ (a s) (Φ 0 s (Z i)) :=
          (hslice.differentiable (by norm_num)).differentiableAt
        have hf : DifferentiableAt ℝ (fun w : Phase => Φ 0 s w) (Z i) :=
          (hPhi.differentiable (by norm_num)).differentiableAt
        have hc := fderiv_comp (x := Z i) hg hf
        have h := congrArg (fun L => L ((rieszParticleField 2 Z) i - vlasovField 2 f s (Z i))) hc
        simpa [Function.comp_def] using h
      have hv : (rieszParticleField 2 Z) i - vlasovField 2 f s (Z i)
          = ((0 : Pos), rieszAcceleration 2 Z i - rieszField 2 f s (position (Z i))) := by
        ext <;> simp [rieszParticleField, vlasovField, configVelocity, velocity, position]
      rw [← hcomp_a, hv]
    have hfin : HasDerivWithinAt
        ((fun p : ℝ × Phase => a p.1 (Φ 0 p.1 p.2)) ∘
          (fun t : ℝ => (t, (S (t - s) Z) i)))
        (fderivWithin ℝ (fun p : ℝ × Phase => a p.1 (Φ 0 p.1 p.2))
          ((profileTimeInterval T) ×ˢ (Set.univ : Set Phase)) (s, Z i)
          ((1 : ℝ), (rieszParticleField 2 Z) i))
        (profileTimeInterval T) s := hcomp
    rw [hval] at hfin
    simpa [Function.comp_def] using hfin
  have hsum : HasDerivWithinAt
      (fun t : ℝ => ∑ i : Fin N, a t (Φ 0 t ((S (t - s) Z) i)))
      (∑ i : Fin N,
        ((∫ z' : Phase,
            transposedKernel (pulledBackKernel 2 f Φ s) (Φ 0 s (Z i)) z' * a s z'
              ∂(vlasovMeasure f 0))
          + fderiv ℝ (fun u : Phase => a s (Φ 0 s u)) (Z i)
              ((0 : Pos), rieszAcceleration 2 Z i - rieszField 2 f s (position (Z i)))))
      (profileTimeInterval T) s :=
    HasDerivWithinAt.fun_sum (fun i _ => hterm i)
  have hscaled : HasDerivWithinAt
      (fun t : ℝ => pathLossFieldObservable Φ a t (S (t - s) Z))
      ((N : ℝ) ^ (-(1 / 2 : ℝ)) *
        ∑ i : Fin N,
          ((∫ z' : Phase,
              transposedKernel (pulledBackKernel 2 f Φ s) (Φ 0 s (Z i)) z' * a s z'
                ∂(vlasovMeasure f 0))
            + fderiv ℝ (fun u : Phase => a s (Φ 0 s u)) (Z i)
                ((0 : Pos), rieszAcceleration 2 Z i - rieszField 2 f s (position (Z i)))))
      (profileTimeInterval T) s := by
    have h := hsum.const_mul ((N : ℝ) ^ (-(1 / 2 : ℝ)))
    simpa [pulledBackEmpiricalField, empiricalField, vlasovPullback, backwardCharacteristic,
      pathLossFieldObservable, Finset.mul_sum, mul_assoc, mul_comm, mul_left_comm] using h
  rw [pathLossTransportDerivative, hscaled.derivWithin hUdS]



/-- The explicit finite-sum formula for `pathLossTransportDerivative` on
collision-free configurations. -/
noncomputable def transportDerivativeFormula {N : ℕ} (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (a : ℝ → Phase → ℝ) (s : ℝ) (Z : Config N) : ℝ :=
  (N : ℝ) ^ (-(1 / 2 : ℝ)) *
    ∑ i : Fin N,
      ((∫ z' : Phase,
          transposedKernel (pulledBackKernel 2 f Φ s) (Φ 0 s (Z i)) z' * a s z'
            ∂(vlasovMeasure f 0))
        + fderiv ℝ (fun u : Phase => a s (Φ 0 s u)) (Z i)
            ((0 : Pos), rieszAcceleration 2 Z i - rieszField 2 f s (position (Z i))))

lemma pathLossTransportDerivative_eq_transportDerivativeFormula {T : ℝ}
    {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame 2 T f Φ)
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {a : ℝ → Phase → ℝ} (ha : IsBackwardTest 2 T f Φ a)
    {A : ℝ} (hA : IsCbOneBound (a s) A)
    {Z : Config N} (hZ : IsCollisionFree Z) :
    pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s Z
      = transportDerivativeFormula f Φ a s Z := by
  rw [transportDerivativeFormula]
  exact pathLossTransportDerivative_eq_formula hbase hframe hS hs ha hA hZ

/-- The collision set is null for every time-`s` product law. -/
lemma productLaw_collisionSet_eq_zero {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {s : ℝ} (hs : s ∈ profileTimeInterval T) (N : ℕ) :
    productLaw f s N (collisionSet N) = 0 := by
  rw [productLaw_eq_withDensity (hbase.measurable_of_mem hs)]
  exact withDensity_absolutelyContinuous (volume : Measure (Config N)) _
    (volume_collisionSet_eq_zero N)

/-- The collision set is null for every Gaussian or mixture reference law. -/
lemma referenceLaw_collisionSet_eq_zero {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {W : Phase → ℝ} {M : ℝ}
    (hW : IsReferenceMixtureDensity W M) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {N : ℕ} (hN : 2 ≤ N) (ref : PathLossReference) :
    referenceLaw f W N ref s (collisionSet N) = 0 := by
  have hfmeas : Measurable (f s) := hbase.measurable_of_mem hs
  have hfnn : ∀ z : Phase, 0 ≤ f s z := fun z => le_of_lt (hbase.positive s hs z)
  have hcoef : (0 : ℝ) ≤ 1 - (N : ℝ)⁻¹ := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hN)
    have hle : (N : ℝ)⁻¹ ≤ 1 := by
      have h := one_div_le_one_div_of_le (a := (1 : ℝ)) (b := (N : ℝ))
        zero_lt_one (by simpa using hN1)
      simpa using h
    linarith
  have hqmeas : Measurable (referenceOneParticleDensity f W N ref s) := by
    cases ref with
    | gaussian => exact hfmeas
    | mixture =>
        show Measurable (fun z : Phase => (1 - (N : ℝ)⁻¹) * f s z + (N : ℝ)⁻¹ * W z)
        exact (measurable_const.mul hfmeas).add
          (measurable_const.mul hW.continuous.measurable)
  have hqnn : ∀ z : Phase, 0 ≤ referenceOneParticleDensity f W N ref s z := by
    intro z
    cases ref with
    | gaussian => exact hfnn z
    | mixture =>
        show 0 ≤ (1 - (N : ℝ)⁻¹) * f s z + (N : ℝ)⁻¹ * W z
        exact add_nonneg (mul_nonneg hcoef (hfnn z))
          (mul_nonneg (by positivity) (hW.nonneg z))
  rw [referenceLaw_eq_withDensity_productDensity (N := N) (ref := ref) (s := s) hqmeas hqnn]
  exact withDensity_absolutelyContinuous (volume : Measure (Config N)) _
    (volume_collisionSet_eq_zero N)

/-- Almost-everywhere equality of the transport derivative with its explicit
formula under the product law `G_s`. -/
lemma ae_eq_transportDerivativeFormula {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame 2 T f Φ)
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {a : ℝ → Phase → ℝ} (ha : IsBackwardTest 2 T f Φ a)
    {A : ℝ} (hA : IsCbOneBound (a s) A) :
    (fun Z : Config N => pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s Z)
      =ᵐ[productLaw f s N] (fun Z : Config N => transportDerivativeFormula f Φ a s Z) := by
  have hsS : s ∈ profileTimeInterval T := ⟨hs.1, le_trans hs.2 (by linarith [hbase.hT])⟩
  have hnull : productLaw f s N (collisionSet N) = 0 :=
    productLaw_collisionSet_eq_zero hbase hsS N
  filter_upwards [compl_mem_ae_iff.2 hnull] with Z hZ
  exact pathLossTransportDerivative_eq_transportDerivativeFormula hbase hframe hS hs ha hA
    ((isCollisionFree_iff_not_mem_collisionSet Z).mpr hZ)

/-- Congruence of `configLpNorm` under almost-everywhere equality. -/
lemma configLpNorm_congr_ae {N : ℕ} {μ : Measure (Config N)} {p : ℝ}
    {g g' : Config N → ℝ} (h : g =ᵐ[μ] g') :
    configLpNorm μ p g = configLpNorm μ p g' := by
  unfold configLpNorm
  congr 1
  exact integral_congr_ae (h.mono fun Z hZ => by simp [hZ])

/-- Integrability of `|g|^p` is invariant under almost-everywhere equality. -/
lemma integrable_abs_rpow_congr_ae {N : ℕ} {μ : Measure (Config N)} {p : ℝ}
    {g g' : Config N → ℝ} (h : g =ᵐ[μ] g') :
    Integrable (fun Z => |g Z| ^ p) μ ↔ Integrable (fun Z => |g' Z| ^ p) μ := by
  have h' : (fun Z => |g Z| ^ p) =ᵐ[μ] (fun Z => |g' Z| ^ p) :=
    h.mono fun Z hZ => by simp [hZ]
  exact ⟨fun hf => hf.congr h', fun hf => hf.congr h'.symm⟩

/-- **Assembly for Target 1.** The frozen statement `pathLoss_eq_field` follows
from the same `L^p` bound for the explicit formula `transportDerivativeFormula`. -/
theorem pathLoss_eq_field_of_formula_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame 2 T f Φ)
    (hbound : ∀ p : ℝ, 4 / 3 < p → p < 3 / 2 →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (N : ℕ), 1 ≤ N →
        ∀ (S : ℝ → Config N → Config N), IsRieszParticleFlow 2 S →
        ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∀ (a : ℝ → Phase → ℝ), IsBackwardTest 2 T f Φ a →
          ∀ (A : ℝ), IsCbOneBound (a s) A →
          (Integrable (fun Z : Config N =>
              |transportDerivativeFormula f Φ a s Z| ^ p) (productLaw f s N)) ∧
          configLpNorm (productLaw f s N) p
              (fun Z : Config N => transportDerivativeFormula f Φ a s Z)
            ≤ C * (N : ℝ) ^ (2 / p - 3 / 2) * A) :
    (∀ p : ℝ, 4 / 3 < p → p < 3 / 2 →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (N : ℕ), 1 ≤ N →
        ∀ (S : ℝ → Config N → Config N), IsRieszParticleFlow 2 S →
        ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∀ (a : ℝ → Phase → ℝ), IsBackwardTest 2 T f Φ a →
          ∀ (A : ℝ), IsCbOneBound (a s) A →
          (Integrable (fun Z : Config N =>
              |pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s Z| ^ p)
            (productLaw f s N)) ∧
          configLpNorm (productLaw f s N) p
              (fun Z : Config N =>
                pathLossTransportDerivative T S (pathLossFieldObservable Φ a) s Z)
            ≤ C * (N : ℝ) ^ (2 / p - 3 / 2) * A) := by
  intro p hp1 hp2
  obtain ⟨C, hC0, hC⟩ := hbound p hp1 hp2
  refine ⟨C, hC0, fun N hN S hS s hs a ha A hA => ?_⟩
  obtain ⟨hint, hnorm⟩ := hC N hN S hS s hs a ha A hA
  have hae := ae_eq_transportDerivativeFormula hbase hframe hS hs ha hA
  refine ⟨?_, ?_⟩
  · exact (integrable_abs_rpow_congr_ae hae).mpr hint
  · rw [configLpNorm_congr_ae hae]
    exact hnorm



/-- The explicit formula truncated to the minimum-separation event
`{min_{i≠j} |x_i - x_j| ≥ N⁻³}` of TeX 2414–2418. -/
noncomputable def truncatedTransportFormula {N : ℕ} (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (a : ℝ → Phase → ℝ) (s : ℝ) (Z : Config N) : ℝ := by
  classical
  exact if minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) Z then
    transportDerivativeFormula f Φ a s Z
  else 0

/-- Pointwise equality between the collision-truncated empirical field
derivative and the truncated explicit formula, valid for every configuration
(the separation event implies collision-freeness). -/
lemma pathLossTruncatedTransportField_eq_truncatedTransportFormula {T : ℝ}
    {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame 2 T f Φ)
    {N : ℕ} (hN : 2 ≤ N) {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    {a : ℝ → Phase → ℝ} (ha : IsBackwardTest 2 T f Φ a)
    {m : ℕ} {A : ℝ} (hA : IsCbOneBound (a s) A) (Z : Config N) :
    pathLossTruncatedTransportField T S Φ a m s Z
      = truncatedTransportFormula (N := N) f Φ a s Z := by
  unfold pathLossTruncatedTransportField truncatedTransportFormula
  by_cases hsep : minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) Z
  · simp only [hsep, ite_true]
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hrpos : (0 : ℝ) < (N : ℝ) ^ (-(3 : ℝ)) := Real.rpow_pos_of_pos hNpos _
    have hZ : IsCollisionFree Z := by
      intro i j hij heq
      have hsep' := hsep i j hij
      rw [heq, sub_self, norm_zero] at hsep'
      exact (not_le_of_gt hrpos) hsep'
    exact pathLossTransportDerivative_eq_transportDerivativeFormula hbase hframe hS hs ha hA hZ
  · simp only [hsep, ite_false]

/-- **Assembly for Target 2.** The frozen statement
`pathLoss_eq_field_truncated_p32` follows from the same estimate for the
truncated explicit formula `truncatedTransportFormula`. -/
theorem pathLoss_eq_field_truncated_p32_of_formula_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame 2 T f Φ)
    (hbound : ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ref : PathLossReference) (W : Phase → ℝ),
        (ref = .mixture → IsReferenceMixtureDensity W M) →
        ∀ (N : ℕ), 2 ≤ N →
        ∀ (S : ℝ → Config N → Config N), IsRieszParticleFlow 2 S →
        ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∀ a : ℝ → Phase → ℝ, IsBackwardTest 2 T f Φ a →
          ∀ m : ℕ, 1 ≤ m → IsCbOneBound (a s) ((m : ℝ) ^ 4) →
            (Integrable (fun Z : Config N =>
                |truncatedTransportFormula (N := N) f Φ a s Z| ^ (3 / 2 : ℝ))
              (referenceLaw f W N ref s)) ∧
            configLpNorm (referenceLaw f W N ref s) (3 / 2 : ℝ)
                (fun Z : Config N => truncatedTransportFormula (N := N) f Φ a s Z)
              ≤ C * (m : ℝ) ^ 4 * (N : ℝ) ^ (-(1 / 6 : ℝ)) *
                  (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) :
    (∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ref : PathLossReference) (W : Phase → ℝ),
        (ref = .mixture → IsReferenceMixtureDensity W M) →
        ∀ (N : ℕ), 2 ≤ N →
        ∀ (S : ℝ → Config N → Config N), IsRieszParticleFlow 2 S →
        ∀ s ∈ Set.Icc (0 : ℝ) T,
        ∀ a : ℝ → Phase → ℝ, IsBackwardTest 2 T f Φ a →
          ∀ m : ℕ, 1 ≤ m →
          IsCbOneBound (a s) ((m : ℝ) ^ 4) →
            (Integrable (fun Z : Config N =>
                |pathLossTruncatedTransportField T S Φ a m s Z| ^ (3 / 2 : ℝ))
              (referenceLaw f W N ref s)) ∧
            configLpNorm (referenceLaw f W N ref s) (3 / 2 : ℝ)
                (fun Z : Config N =>
                  pathLossTruncatedTransportField T S Φ a m s Z)
              ≤ C * (m : ℝ) ^ 4 * (N : ℝ) ^ (-(1 / 6 : ℝ)) *
                  (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)) := by
  intro M hM
  obtain ⟨C, hC0, hC⟩ := hbound M hM
  refine ⟨C, hC0, fun ref W hW N hN S hS s hs a ha m hm hA => ?_⟩
  obtain ⟨hint, hnorm⟩ := hC ref W hW N hN S hS s hs a ha m hm hA
  have hpt : (fun Z : Config N => pathLossTruncatedTransportField T S Φ a m s Z)
      = fun Z : Config N => truncatedTransportFormula (N := N) f Φ a s Z := by
    funext Z
    exact pathLossTruncatedTransportField_eq_truncatedTransportFormula
      hbase hframe hN hS hs ha hA Z
  constructor
  · have hptpow : (fun Z : Config N =>
        |pathLossTruncatedTransportField T S Φ a m s Z| ^ (3 / 2 : ℝ))
        = fun Z : Config N =>
        |truncatedTransportFormula (N := N) f Φ a s Z| ^ (3 / 2 : ℝ) := by
      funext Z
      rw [congrFun hpt Z]
    rw [hptpow]
    exact hint
  · rw [show (fun Z : Config N => pathLossTruncatedTransportField T S Φ a m s Z)
        = fun Z : Config N => truncatedTransportFormula (N := N) f Φ a s Z from hpt]
    exact hnorm


end

end RieszChaos.ProofsB
