module

public import RieszChaos.ProofsB.EcWDiscMeas
public import RieszChaos.ProofsB.M3DiscardedCore

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

private theorem varSup_ec_pair_meas {μ : Measure Phase} [IsProbabilityMeasure μ]
    (P Q : ℝ → Phase → Phase → ℝ)
    (hP : Measurable (fun z : ℝ × Phase × Phase => P z.1 z.2.1 z.2.2))
    (hQ : Measurable (fun z : ℝ × Phase × Phase => Q z.1 z.2.1 z.2.2)) :
    Measurable (fun s => kernelPairing μ (P s) (Q s)) := by
  have h : Measurable (fun z : (ℝ × Phase) × Phase =>
      P z.1.1 z.1.2 z.2 * Q z.1.1 z.1.2 z.2) :=
    (hP.mul hQ).comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact (h.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable

/-- The singular pairing is measurable in the clamped starting time. -/
theorem varSup_ec_pair_disc (D : ExactCoulombSetup σ T0 χ f)
    [IsProbabilityMeasure (vlasovMeasure f 0)] {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T0) :
    Measurable (fun s => exactCoulombDiscPairingTerm D N (ecwCl t s) t) := by
  let F (r : ℝ) (z : Phase) := D.Φ (ecwCl t r) 0 z
  have hc : Continuous (fun p : ℝ × Phase => F p.1 p.2) := by
    have hΦ := softVlasovFrameFields_of_isSoftVlasovFrameOn D.frame
    have h := ((ecwCl_cont t).comp
      (continuous_fst : Continuous (Prod.fst : ℝ × Phase → ℝ))).prodMk continuous_snd
    exact hΦ.contDiffOn.continuousOn.comp_continuous h
      (fun p => ⟨ecwCl_mem ht htT _,mem_univ _⟩)
  refine varSup_ec_pair_meas (μ := vlasovMeasure f 0)
    (fun r => D.ops.Pkernel N (ecwCl t r) t)
    (fun r x y => exactCoulombBackwardQDiscarded (χ := χ) (f := f) N (ecwCl t r)
      (F r x) (F r y)) ?_ ?_
  · exact ((D.ops.Pkernel_joint_continuous N).comp_continuous
      ((((ecwCl_cont t).comp continuous_fst).prodMk continuous_const).prodMk continuous_snd)
      (fun p => ⟨⟨ecwCl_mem ht htT _, ⟨ht, htT⟩⟩, mem_univ _⟩)).measurable
  · have hq := ecw_Qd_meas D N ht htT D.base.limiting D.base.cutoff D.base.hT0 hN
    have hF : Measurable (fun p : ℝ × Phase × Phase => (p.1, F p.1 p.2.1, F p.1 p.2.2)) :=
      measurable_fst.prodMk
      ((hc.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
        (hc.measurable.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
    have hprod := hq.comp hF
    dsimp only [Function.comp_def] at hprod
    exact hprod

/-- Integrating the discarded pairing costs only its fixed-scale bound. -/
theorem varSup_ec_pair_disc_int (D : ExactCoulombSetup σ T0 χ f)
    [IsProbabilityMeasure (vlasovMeasure f 0)] {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T0) :
    IntervalIntegrable (fun s => exactCoulombDiscPairingTerm D N s t) volume 0 t := by
  obtain ⟨C,_,hb⟩ := exactCoulomb_discPairing_bound D
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  refine IntegrableOn.congr_fun
    (f := fun s => exactCoulombDiscPairingTerm D N (ecwCl t s) t)
    ?_ (fun s hs => by dsimp only; rw [ecwCl_eq ⟨hs.1.le,hs.2⟩]) measurableSet_Ioc
  apply IntegrableOn.of_bound (C := C * exactTruncationScale N / softCutoffScale σ N) measure_Ioc_lt_top
    (varSup_ec_pair_disc D hN ht htT).aestronglyMeasurable
  exact Eventually.of_forall fun s => by
    rw [Real.norm_eq_abs]
    exact hb N hN _ (ecwCl_mem ht htT s) t ⟨ht,htT⟩

end RieszChaos.ProofsB
