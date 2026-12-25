module

public import RieszChaos.Loss.GaussianPathLossInputs
public import RieszChaos.Loss.PathLossBackwardDefs
public import RieszChaos.Proofs.RegBackward2
public import RieszChaos.Proofs.KernelAdjoint

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- Base-point derivative of the adjoint propagator action for the lighter
`LinearisedPropagatorData` package (no `BaseProfile` or constant-action fields). -/
lemma m3_hasDerivWithinAt_Ufam_adjoint
    (hbase : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    (φLp : Lp ℝ 2 (vlasovMeasure f 0))
    {t0 s0 : ℝ} (ht0 : t0 ∈ profileTimeInterval T)
    (hs0 : s0 ∈ profileTimeInterval T) :
    HasDerivWithinAt
      (fun r : ℝ => ((D.Ufam t0 r)†) φLp)
      (((D.Tfam s0)†) (((D.Ufam t0 s0)†) φLp))
      (profileTimeInterval T) s0 := by
  have hab : (0 : ℝ) ≤ T + 1 := by linarith [hbase.hT]
  let Tt : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)) :=
    fun r => D.Tfam (Set.projIcc 0 (T + 1) hab r)
  have hV := rb_isLinearisedPropagator_pr
    (a := (0 : ℝ)) (b := T + 1) hab
    (K := pulledBackKernel 2 f D.Φ) (T := D.Tfam)
    D.propagator.represents (by simpa [profileTimeInterval] using D.T_continuous)
  have hidEq := IsLinearisedPropagator.unique (a := (0 : ℝ)) (b := T + 1)
    (K := pulledBackKernel 2 f D.Φ) (T := D.Tfam)
    D.propagator hV (by simpa [profileTimeInterval] using D.T_continuous)
  have hid : ∀ r ∈ profileTimeInterval T, ∀ u ∈ profileTimeInterval T,
      D.Ufam r u = pr_U Tt r u := by
    intro r hr u hu
    exact hidEq u hu r hr
  have hTt_cont : Continuous Tt := by
    have hproj : Continuous fun x : ℝ => (Set.projIcc 0 (T + 1) hab x : ℝ) :=
      continuous_subtypeVal.comp continuous_projIcc
    exact D.T_continuous.comp_continuous hproj (fun x =>
      (Set.projIcc 0 (T + 1) hab x).2)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T + 1)).exists_bound_of_continuousOn
    (by simpa [profileTimeInterval] using D.T_continuous)
  have hTb : ∀ r : ℝ, ‖Tt r‖ ≤ C := fun r =>
    hC _ (Set.projIcc 0 (T + 1) hab r).2
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hTb 0)
  obtain ⟨K0, hK0⟩ := rb_pr_U_norm_le (T := Tt) (L := T + 1)
    hTt_cont hTb hC0
  have hUb : ∀ r ∈ profileTimeInterval T, ∀ u ∈ profileTimeInterval T,
      ‖D.Ufam r u‖ ≤ K0 := by
    intro r hr u hu
    rw [hid r hr u hu]
    apply hK0
    have hrI : r ∈ Set.Icc (0 : ℝ) (T + 1) := hr
    have huI : u ∈ Set.Icc (0 : ℝ) (T + 1) := hu
    exact abs_sub_le_iff.2
      ⟨by linarith [huI.1, hrI.2], by linarith [hrI.1, huI.2]⟩
  have hTs : Tt s0 = D.Tfam s0 := by
    show D.Tfam ((Set.projIcc 0 (T + 1) hab s0 : Set.Icc (0 : ℝ) (T + 1)) : ℝ) =
      D.Tfam s0
    rw [Set.projIcc_of_mem hab hs0]
  have hd1 : HasDerivAt (fun r : ℝ => pr_U Tt r t0)
      (-(D.Tfam s0 * D.Ufam s0 t0)) s0 := by
    have h := pr_W_hasDerivAt hTt_cont hTb t0 s0
    change HasDerivAt (fun r : ℝ => pr_U Tt r t0)
      (-(Tt s0 * pr_U Tt s0 t0)) s0 at h
    rw [hTs, ← hid s0 hs0 t0 ht0] at h
    exact h
  have hGd : HasDerivWithinAt (fun r : ℝ => D.Ufam r t0)
      (-(D.Tfam s0 * D.Ufam s0 t0)) (profileTimeInterval T) s0 :=
    hd1.hasDerivWithinAt.congr (fun r hr => hid r hr t0 ht0) (hid s0 hs0 t0 ht0)
  have hGH : D.Ufam s0 t0 * D.Ufam t0 s0 = 1 := by
    have hc := D.propagator.composition s0 hs0 t0 ht0 s0 hs0
    rw [D.propagator.identity s0 hs0] at hc
    simpa [ContinuousLinearMap.mul_def] using hc
  have hHG : ∀ r ∈ profileTimeInterval T,
      D.Ufam t0 r * D.Ufam r t0 = 1 := by
    intro r hr
    have hc := D.propagator.composition t0 ht0 r hr t0 ht0
    rw [D.propagator.identity t0 ht0] at hc
    simpa [ContinuousLinearMap.mul_def] using hc
  have hHb : ∀ r ∈ profileTimeInterval T, ‖D.Ufam t0 r‖ ≤ K0 :=
    fun r hr => hUb t0 ht0 r hr
  have hHd_raw := rb_inv_hasDerivWithinAt
    (I := profileTimeInterval T) (G := fun r : ℝ => D.Ufam r t0)
    (H := fun r : ℝ => D.Ufam t0 r) (g := -(D.Tfam s0 * D.Ufam s0 t0))
    hGd hGH hHG hHb
  have hderiv_alg : -(D.Ufam t0 s0 *
        (-(D.Tfam s0 * D.Ufam s0 t0)) * D.Ufam t0 s0) =
      D.Ufam t0 s0 * D.Tfam s0 := by
    apply ContinuousLinearMap.ext
    intro x
    have hx : D.Ufam s0 t0 (D.Ufam t0 s0 x) = x := by
      have h := congrArg (fun f : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ]
          Lp ℝ 2 (vlasovMeasure f 0) => f x) hGH
      simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using h
    simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hx]
  have hHd : HasDerivWithinAt (fun r : ℝ => D.Ufam t0 r)
      (D.Ufam t0 s0 * D.Tfam s0) (profileTimeInterval T) s0 := by
    rw [← hderiv_alg]
    exact hHd_raw
  have hAd := rb_adjoint_hasDerivWithinAt hHd
  have hconst : HasDerivWithinAt (fun _ : ℝ => φLp) (0 : Lp ℝ 2 (vlasovMeasure f 0))
      (profileTimeInterval T) s0 :=
    hasDerivWithinAt_const s0 (profileTimeInterval T) φLp
  have hphi := hAd.clm_apply hconst
  have hderiv_eq : (((D.Ufam t0 s0 * D.Tfam s0)†) φLp) =
      ((D.Tfam s0)†) (((D.Ufam t0 s0)†) φLp) := by
    simp [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]
  simpa [hderiv_eq] using hphi

end RieszChaos.ProofsB
