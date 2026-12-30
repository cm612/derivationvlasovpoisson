module

public import RieszChaos.ProofsB.VarSup.ECTruncated
public import RieszChaos.ProofsB.ECFullEnvelope
public import RieszChaos.ProofsB.EcWQuad
public import RieszChaos.ProofsB.EcTFTC
public import RieszChaos.ProofsB.ECPairing2

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Filter Set

/-- All four stopped-remainder terms are interval integrable along each
collision-free path for the modified exact-Coulomb setup. -/
theorem varSup_ec_path {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ∀ᶠ N : ℕ in atTop, EcGlobalPathIntegrable (EcS.ecsModSetup D) T N := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  intro t ht Z0 hZ0
  let E := EcS.ecsModSetup D
  have htT0 : t ≤ T0 := ht.2.trans hT
  have ht0 : 0 < T0 := hTpos.trans_le hT
  have hfixed : t ∈ Ioc 0 t := ⟨ht.1, le_rfl⟩
  have htrunc := varSup_ec_truncated_int E ht.1 htT0 hN hfixed hZ0
  have hBd_cont := continuousOn_pairKernelAverage_bKernel_reg_along E hN htT0 hZ0
  have hBd_int := hBd_cont.intervalIntegrable_of_Icc (μ := volume) ht.1.le
  have hTder_int := (ect_pkernel_FTC E ht0 hN hTpos hT t ht Z0 hZ0).1
  have hPair_int := (exactCoulombPairingSplit_proof E hN ht.1 htT0).1
  have hQ_int := ecw_quad_pathInt D D.base.limiting D.base.cutoff ht0 hT hN ht hZ0
  have hExact : IntervalIntegrable
      (fun s : ℝ => exactCoulombBackwardError E t N s t (E.S N s Z0)) volume 0 t :=
    ((hTder_int.add hBd_int).add hPair_int).sub hQ_int
  exact ⟨htrunc, hExact.sub htrunc,
    ecw_discPair_intInt E D.base.limiting D.base.cutoff ht0 hT hN ht (E.S N) (E.flow N) hZ0,
    ecw_truncQuad_intervalInt E hT hN ht (E.S N) (E.flow N) hZ0⟩

end RieszChaos.ProofsB
