module

public import RieszChaos.ProofsB.VarSup.OverlapPath
public import RieszChaos.ProofsB.VarSup.OverlapVersion

@[expose] public section

open Filter MeasureTheory Set

namespace RieszChaos.ProofsB

/-- A uniform bound on the expected absolute derivative bounds the expected
absolute increment of the corrected likelihood along the particle flow. -/
theorem varSup_overlap_flow {T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile 2 T f)
    {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S) (hN : 0 < N)
    {P : ℝ → Config N → ℝ} (hP : VarSupTransport T S P)
    (hm : Measurable (Function.uncurry P)) {s t C : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hC : 0 ≤ C)
    (hb : ∀ r ∈ Ioo 0 T,
      Integrable (varSupCorrectedDeriv T f S P r) (initialProductLaw (f 0) N) ∧
      (∫ z, |varSupCorrectedDeriv T f S P r z| ∂initialProductLaw (f 0) N) ≤ C) :
    Integrable (fun z => varSupCorrected f S P t z - varSupCorrected f S P s z)
      (initialProductLaw (f 0) N) ∧
      (∫ z, |varSupCorrected f S P t z - varSupCorrected f S P s z|
        ∂initialProductLaw (f 0) N) ≤ (t - s) * C := by
  let μ := initialProductLaw (f 0) N
  have : IsProbabilityMeasure μ := isProbabilityMeasure_initialProductLaw_of_base hf N
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hfin := (hf.schwartz.contDiff 0 h0).continuous.measurable
  have hfree : ∀ᵐ z ∂μ, IsCollisionFree z := by
    rw [ae_iff]
    refine measure_mono_null ?_ (initialProductLaw_collisionSet_eq_zero hfin)
    intro z hz
    by_contra hn
    exact hz ((isCollisionFree_iff_not_mem_collisionSet z).mpr hn)
  have hmeas (r : ℝ) (hr : r ∈ Icc 0 T) : Measurable (varSupCorrected f S P r) :=
    varSup_corrected_measurable hf hS hm ⟨hr.1, by linarith [hr.2]⟩
  obtain ⟨H, hH, hHeq⟩ := varSup_overlap_version hf.hT (EcS.ecs_measurableSet_free N)
    (varSupCorrected f S P) (varSupCorrectedDeriv T f S P) hmeas
    (fun z hz => (varSup_overlap_path hf hS hN hP hz).1)
    (fun z hz => (varSup_overlap_path hf hS hN hP hz).2)
  refine varSup_overlap_ftc (μ := μ) hs hst ht hC (varSupCorrected f S P) H hH ?_ ?_ ?_
  · exact hfree.mono fun z hz => (varSup_overlap_path hf hS hN hP hz).1
  · filter_upwards [hfree] with z hz
    intro r hr
    rw [hHeq z hz r hr]
    exact (varSup_overlap_path hf hS hN hP hz).2 r hr
  · intro r hr
    have heq : varSupCorrectedDeriv T f S P r =ᵐ[μ] H r :=
      hfree.mono fun z hz => (hHeq z hz r hr).symm
    refine ⟨(hb r hr).1.congr heq, ?_⟩
    rw [← integral_congr_ae (heq.mono fun _ hz => congrArg abs hz)]
    exact (hb r hr).2

end RieszChaos.ProofsB
