module

public import RieszChaos.ProofsB.Zero.ZovError
public import RieszChaos.ProofsB.VarSup.OverlapVersion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Set

namespace RieszChaos.ProofsB

/-- A uniform bound on the expected absolute derivative bounds the expected absolute
increment of the corrected likelihood along the particle flow (copy of
`varSup_overlap_flow`). -/
theorem zov_overlap_flow {T : ℝ} {F : ℝ → Phase → ℝ} {E : ℝ → Pos → Pos}
    (hF : ZovLevel T F E) {N : ℕ} {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow 2 S)
    (hN : 0 < N) {P : ℝ → Config N → ℝ} (hP : VarSupTransport T S P)
    (hm : Measurable (Function.uncurry P)) {s t C : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hC : 0 ≤ C)
    (hb : ∀ r ∈ Ioo 0 T,
      Integrable (zovCorrectedDeriv T E F S P r) (initialProductLaw (F 0) N) ∧
      (∫ z, |zovCorrectedDeriv T E F S P r z| ∂initialProductLaw (F 0) N) ≤ C) :
    Integrable (fun z => varSupCorrected F S P t z - varSupCorrected F S P s z)
      (initialProductLaw (F 0) N) ∧
      (∫ z, |varSupCorrected F S P t z - varSupCorrected F S P s z|
        ∂initialProductLaw (F 0) N) ≤ (t - s) * C := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := zov_zero_mem hF.hT
  have : IsProbabilityMeasure (initialProductLaw (F 0) N) :=
    isProbabilityMeasure_initialProductLaw (zov_isProb_oneParticle hF h0)
  have hfin := (zov_cont_slice hF h0).measurable
  have hfree : ∀ᵐ z ∂(initialProductLaw (F 0) N), IsCollisionFree z := by
    rw [ae_iff]
    refine measure_mono_null ?_ (initialProductLaw_collisionSet_eq_zero hfin)
    intro z hz
    by_contra hn
    exact hz ((isCollisionFree_iff_not_mem_collisionSet z).mpr hn)
  have hmeas (r : ℝ) (hr : r ∈ Icc 0 T) : Measurable (varSupCorrected F S P r) :=
    zov_corrected_measurable hF hS hm ⟨hr.1, by linarith [hr.2]⟩
  obtain ⟨H, hH, hHeq⟩ := varSup_overlap_version hF.hT (EcS.ecs_measurableSet_free N)
    (varSupCorrected F S P) (zovCorrectedDeriv T E F S P) hmeas
    (fun z hz => (zov_overlap_path hF hS hN hP hz).1)
    (fun z hz => (zov_overlap_path hF hS hN hP hz).2)
  refine varSup_overlap_ftc (μ := initialProductLaw (F 0) N) hs hst ht hC
    (varSupCorrected F S P) H hH ?_ ?_ ?_
  · exact hfree.mono fun z hz => (zov_overlap_path hF hS hN hP hz).1
  · filter_upwards [hfree] with z hz
    intro r hr
    rw [hHeq z hz r hr]
    exact (zov_overlap_path hF hS hN hP hz).2 r hr
  · intro r hr
    have heq : zovCorrectedDeriv T E F S P r =ᵐ[initialProductLaw (F 0) N] H r :=
      hfree.mono fun z hz => (hHeq z hz r hr).symm
    refine ⟨(hb r hr).1.congr heq, ?_⟩
    rw [← integral_congr_ae (heq.mono fun _ hz => congrArg abs hz)]
    exact (hb r hr).2

end RieszChaos.ProofsB
