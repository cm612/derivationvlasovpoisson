module

public import RieszChaos.ProofsB.SoftReverse.SdoS
public import RieszChaos.Proofs.RegBackwardData
public import RieszChaos.Proofs.RegBackward1

/-! # Spectral resolution of `A_t = -P_{0,t}` (prefix `sdo_`, step S6) -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace

set_option linter.unusedSectionVars false

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.M6

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

/-- The operators `A_t = -P_{0,t}` have spectral resolutions, from the propagator and the
bounded continuous kernel `P` (the argument of `m6_exists_spectralResolution`). -/
theorem sdo_spectral {C' d T Cs : ℝ} {W : ℝ → Phase → Phase → ℝ}
    (h : SdoKer C' d T μ W) {Tt : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} (hTc : Continuous Tt)
    (hU : IsLinearisedPropagator (softTimeInterval T) W Tt (pr_U Tt))
    (hrep : ∀ r, RepresentsIntegralOperator (fun z z' => W (kpProj 0 T r) z z') (Tt r))
    (hM : ∀ r, ‖Tt r‖ ≤ C')
    (hPs : ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, ∀ z z' : Phase,
      |M6.kp10P h.wk Tt s t z z'| ≤ Cs / d) :
    ∀ t ∈ softTimeInterval T, Nonempty (HasSpectralResolution (A_t_R (pr_U Tt) t)) := by
  intro t ht
  have hT0 : 0 ≤ T := h.T_pos.le
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hT0⟩
  have hCs0 : 0 ≤ Cs / d := (abs_nonneg _).trans (hPs 0 h0 0 h0 (0 : Phase) 0)
  have hcont : Continuous (fun p : Phase × Phase => M6.kp10P h.wk Tt 0 t p.1 p.2) :=
    (kp10_joint_cont h.wk hTc hM).comp (f := fun p : Phase × Phase => ((0, t), p))
      (continuous_const.prodMk continuous_id)
  have hK : IsHilbertSchmidtKernel μ (M6.kp10P h.wk Tt 0 t) := by
    unfold IsHilbertSchmidtKernel
    refine MemLp.of_bound hcont.aestronglyMeasurable (Cs / d)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    exact hPs 0 h0 t ht p.1 p.2
  have hPrep := sdo_P_rep h.wk hTc hM hrep 0 t
  have hPHS : IsHilbertSchmidt (P_R (pr_U Tt) 0 t) :=
    isHilbertSchmidt_of_representsIntegralOperator_proof hK hPrep
  obtain ⟨w, b, hs⟩ := hPHS
  have hHS : IsHilbertSchmidt (A_t_R (pr_U Tt) t) := by
    refine ⟨w, b, ?_⟩
    unfold A_t_R
    simpa [norm_neg] using hs
  exact bd_spectral_of_prop hU h0 ht hHS

end RieszChaos.ProofsB
