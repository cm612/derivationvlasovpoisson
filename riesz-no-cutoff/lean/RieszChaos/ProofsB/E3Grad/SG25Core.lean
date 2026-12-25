module

public import RieszChaos.ProofsB.E3Grad.SG24
public import RieszChaos.ProofsB.E3Grad.M5SchurLog
public import RieszChaos.ProofsB.E3.GronwallProof

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma rowSupL2_nonneg_of_abs_bound {μ : Measure Phase} [IsProbabilityMeasure μ]
    {Q : Phase → Phase → ℝ} {CQ : ℝ} (hCQ0 : 0 ≤ CQ)
    (hQcont : Continuous (fun p : Phase × Phase => Q p.1 p.2))
    (hQb : ∀ z z', |Q z z'| ≤ CQ) :
    0 ≤ rowSupL2 μ Q := by
  have hbddrange : BddAbove (Set.range fun n : ℕ =>
      SoftGrad.rowL2 μ Q (TopologicalSpace.denseSeq Phase n)) := by
    refine ⟨CQ, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact SoftGrad.rowL2_le_of_abs_bound (μ := μ) hCQ0 hQcont hQb _
  have h := SoftGrad.rowSupD_nonneg μ Q hbddrange
  simpa [rowSupL2] using h

set_option maxHeartbeats 790000 in
lemma Pglob_gradL2_le_global (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {N : ℕ} (hN : 1 ≤ N)
    {Tau : ℝ} (hTau : Tau ∈ softTimeInterval T0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u : ℝ,
      gradL2 (vlasovMeasure f 0) (fun z z' => Pglob hb hΦ N Tau u z z') ≤ D := by
  classical
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hb.limiting hb.hT0
  obtain ⟨Dp, hDp0, hDp⟩ := Pglob_deriv_bound hb hΦ hN hTau
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega)
  have hpow : 0 < (softCutoffScale σ N) ^ 3 := by positivity
  have hD0 : 0 ≤ Dp / (softCutoffScale σ N) ^ 3 := div_nonneg hDp0 hpow.le
  refine ⟨Dp / (softCutoffScale σ N) ^ 3, hD0, fun u => ?_⟩
  set Q : Phase → Phase → ℝ := fun z z' => Pglob hb hΦ N Tau u z z'
  have hQdiff : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2) :=
    Pglob_contDiff_phase hb hΦ hN Tau u
  have hmeas2 : AEMeasurable (fun p : Phase × Phase => (gradNormKernel Q p.1 p.2) ^ 2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) :=
    gradNorm_sq_aemeasurable_of_contDiff (μ := vlasovMeasure f 0) hQdiff
  refine gradL2_le_of_gradNorm_bound_const (μ := vlasovMeasure f 0) hD0 hmeas2 ?_
  intro z z'
  have hfst : fderiv ℝ (fun w : Phase => Q w z') z = fstDeriv Q z z' :=
    fderiv_section_fst z z' ((hQdiff.differentiable one_ne_zero) (z, z'))
  unfold gradNormKernel
  rw [hfst]
  exact (fstDeriv_norm_le z z').trans (hDp u (z, z'))


end RieszChaos.ProofsB.E3
