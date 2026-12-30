module

public import RieszChaos.ProofsB.VarSup.ECWindow
public import RieszChaos.ProofsB.VarSup.ECQuad
public import RieszChaos.ProofsB.ECFullEnvelope
public import RieszChaos.ProofsB.EcVDisc
public import RieszChaos.ProofsB.EcSCont

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set

/-- The sum of the discarded and truncated quadratic envelopes admits a jointly
measurable representative on the positive-time window. -/
theorem varSup_ec_quad_sup {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) {N : ℕ} (hN : 1 ≤ N) :
    ∃ G : ℝ × Config N → ENNReal, Measurable G ∧ ∀ p : ℝ × Config N,
      p.1 ∈ Set.Ioc 0 T → G p = ecQuadDiscSup D T N p.1 p.2 + ecQuadTruncSup D T N p.1 p.2 := by
  let Fd (p : ℝ × Config N) (t : ℝ) :=
    pairKernelAverage (exactCoulombBackwardDiscardedQuadraticKernel D N p.1 t) p.2
  let Ft (p : ℝ × Config N) (t : ℝ) :=
    pairKernelAverage (exactCoulombBackwardTruncatedQuadraticKernel D N p.1 t) p.2
  obtain ⟨Gd, hGd, hd⟩ := varSup_window_sup hTpos Prod.fst measurable_fst Fd
    (fun p hp => ecv_discQuadAvg_cont D hN hT ⟨hp.1.le, hp.2⟩ p.2) (by
      intro t ht
      refine ⟨_, varSup_ec_quad_disc D hTpos hT hN ht, ?_⟩
      intro p hp
      simp only [Fd, ecwCl_eq ⟨hp.1.le, hp.2⟩])
  obtain ⟨Gt, hGt, ht⟩ := varSup_window_sup hTpos Prod.fst measurable_fst Ft
    (fun p hp => EcS.ecs_quad_pair_cont D hTpos hT hN ⟨hp.1.le, hp.2⟩ p.2) (by
      intro t ht
      refine ⟨_, (varSup_ec_quad_trunc D hTpos hT hN ht).measurable, ?_⟩
      intro p hp
      simp only [Ft, ecwCl_eq ⟨hp.1.le, hp.2⟩])
  exact ⟨fun p => Gd p + Gt p, hGd.add hGt, fun p hp => congrArg₂ (· + ·) (hd p hp) (ht p hp)⟩

end RieszChaos.ProofsB
