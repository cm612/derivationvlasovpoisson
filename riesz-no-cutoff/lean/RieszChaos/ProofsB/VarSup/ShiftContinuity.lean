module

public import RieszChaos.Main.ProcessData
public import RieszChaos.Proofs.KernelP2

@[expose] public section

open Set RieszChaos.Proofs

namespace RieszChaos.ProofsB

/-- The linearised propagator is jointly continuous in its endpoints in operator
norm on the process time interval. -/
theorem varSup_shift_continuous {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (D : LinearisedData α T f) :
    ContinuousOn (fun p : ℝ × ℝ => D.Ufam p.2 p.1) (Icc 0 T ×ˢ Icc 0 T) := by
  have hT : 0 ≤ T + 1 := by linarith [hf.hT]
  let A := kpExt D.Tfam 0 (T + 1)
  have hA : Continuous A :=
    D.T_continuous.comp_continuous (kpProj_continuous 0 (T + 1)) (kpProj_mem hT)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn D.T_continuous
  have hbound (r : ℝ) : ‖A r‖ ≤ M := hM _ (kpProj_mem hT r)
  have hprop := kp_isProp D.propagator.represents D.T_continuous hT
  have hjoint : Continuous (fun p : ℝ × ℝ => pr_U A p.2 p.1) :=
    (kp_pr_U_cont hA hbound).comp (continuous_snd.prodMk continuous_fst)
  refine hjoint.continuousOn.congr ?_
  intro p hp
  have hprofile {r : ℝ} (hr : r ∈ Icc 0 T) : r ∈ profileTimeInterval T :=
    ⟨hr.1, by linarith [hr.2]⟩
  exact D.propagator.unique hprop D.T_continuous p.1 (hprofile hp.1) p.2 (hprofile hp.2)

end RieszChaos.ProofsB
