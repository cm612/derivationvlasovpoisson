module

public import RieszChaos.Main.ProcessData
public import RieszChaos.Proofs.RegBackwardData

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter RieszChaos.Proofs
open scoped ENNReal

/-- Package the given linearised data with the kernel centring and Schur
properties used by regularised backward data. -/
def varSupPropagatorBase {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : BaseProfile α T f) (D : LinearisedData α T f) :
    LinearisedPropagatorData α T f where
  finiteMeasure := D.finiteMeasure
  Φ := D.Φ
  Tfam := D.Tfam
  Ufam := D.Ufam
  frame := D.frame
  T_continuous := D.T_continuous
  propagator := D.propagator
  kernel_centred := fun t ht => pulledBackKernel_separatelyCentred_proof D.frame
    (fun u hu => linearisedKernel_separatelyCentred_proof hf.toC2 hα hu) ht
  kernel_schur := by
    intro t ht
    have hKm : Measurable (Function.uncurry (pulledBackKernel α f D.Φ t)) :=
      pr_uncurry_comp_measurable (K := linearisedKernel α f t) (pr_linK_measurable hf.toC2 ht)
        (pr_flow_space_continuous D.frame ht).measurable
    obtain ⟨CR, hCR, hrow, hcol⟩ := pr_pulled_bounds hf.toC2 hα D.frame ht
    exact ⟨hKm,
      ⟨CR.toNNReal, ae_of_all _ fun z => (hrow z).trans (ENNReal.coe_toNNReal hCR.ne).ge⟩,
      ⟨CR.toNNReal, ae_of_all _ fun z => (hcol z).trans (ENNReal.coe_toNNReal hCR.ne).ge⟩⟩

/-- A regularised backward propagator can be constructed over the prescribed
Vlasov frame and the prescribed unregularised operator families. -/
theorem varSup_common_base {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hf : BaseProfile α T f) (D : LinearisedData α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ∃ A : RegularisedBackwardData α T f χ R, A.base = varSupPropagatorBase hα hf D := by
  let : IsProbabilityMeasure (vlasovMeasure f 0) := isProbabilityMeasure_vlasovMeasure_zero hf
  let base := varSupPropagatorBase hα hf D
  obtain ⟨TR, hrep⟩ := bd_TR_exists hα hf base.frame hχ hR
  have hTc : ContinuousOn TR (Icc (0 : ℝ) (T+1)) :=
    rb_regTR_continuousOn hα hf hχ hR base.frame hrep
  have hab : (0 : ℝ) ≤ T+1 := by linarith [hf.hT]
  have hs0 : (0 : ℝ) ∈ Icc (0 : ℝ) (T+1) := ⟨le_rfl, hab⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hTc
  have hcontTx : Continuous (kpExt TR 0 (T+1)) :=
    hTc.comp_continuous (kpProj_continuous 0 (T+1)) (fun x => kpProj_mem hab x)
  have hbdd : ∀ r, ‖kpExt TR 0 (T+1) r‖ ≤ C := fun r => hC _ (kpProj_mem hab r)
  let K := regularisedPulledBackKernel α χ R f base.Φ
  have hrepIcc : ∀ t ∈ Icc (0 : ℝ) (T+1), RepresentsIntegralOperator (K t) (TR t) := hrep
  have hprop := kp_isProp (K := K) hrepIcc hTc hab
  have hsmooth : SmoothKernelFamily (vlasovMeasure f 0) (Icc (0 : ℝ) (T+1)) K :=
    rk_smoothFamily hα hf base.frame hχ hR
  obtain ⟨P, hPc, hPd, hPb, hPdb, hPdiff, hPsym, hPcen, hPrep⟩ :=
    kp_exists_kernel (kp_global_of_smooth hab hsmooth) hcontTx hbdd
      (fun r => hrepIcc (kpProj 0 (T+1) r) (kpProj_mem hab r)) 0 (T+1)
  have hHS : ∀ t ∈ profileTimeInterval T,
      IsHilbertSchmidt (A_t_R (fun x y => pr_U (kpExt TR 0 (T+1)) x y) t) :=
    fun t ht => bd_A_HS hf (fun t' ht' => hPd 0 hs0 t' ht') hPb
      (fun t' ht' => hPrep 0 hs0 t' ht') t ht
  exact ⟨{
    base := base
    TR := TR
    UR := fun x y => pr_U (kpExt TR 0 (T+1)) x y
    regularisedPropagator := hprop
    Pkernel := P
    joint_continuous := hPc
    phase_contDiff := hPd
    bounded := hPb
    bounded_phase_deriv := hPdb
    differentiable_s := hPdiff
    symmetric := hPsym
    centred := hPcen
    represents_Pkernel := hPrep
    spectral := fun t ht => (bd_spectral_of_prop hprop hs0 ht (hHS t ht)).some }, rfl⟩

end RieszChaos.ProofsB
