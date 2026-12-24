module

public import RieszChaos.Proofs.BeInitialCore
public import RieszChaos.Proofs.BeInstance
public import RieszChaos.Proofs.RegBackward1
public import RieszChaos.Proofs.RegKernelFamily
public import RieszChaos.Proofs.KernelP3
public import RieszChaos.Estimates.BackwardDefs

/-!
# The pointwise initial-time backward equation

For the regularised backward data `D`, the kernel `P_{s,t}` satisfies, for `s, s' ∈ [0, T+1]`,
`P_{s',t} - P_{s,t} = ∫_s^{s'} G_{u,t} du` with the kernel `G_{u,t} = -b_u + T_u^T P_{u,t} +
P_{u,t} T_u` of the regularised generator, and `G` is jointly continuous on `[0, T+1] × Phase²`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace
open RieszChaos

namespace RieszChaos.Proofs

/-- The kernel `G_{u,t}` of the initial-time backward equation for the data `D`. -/
noncomputable def bi_G {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {R : ℝ}
    (D : RegularisedBackwardData α T f χ R) (u t : ℝ) (z z' : Phase) : ℝ :=
  bi_Gk (vlasovMeasure f 0) (fun r => regularisedPulledBackKernel α χ R f D.base.Φ r)
    (fun r => D.Pkernel r t) u z z'

/-- **Initial-time backward equation (`bq_initial`).** -/
theorem bq_initial {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hbase : BaseProfile α T f)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (D : RegularisedBackwardData α T f χ R) :
    (∀ t ∈ profileTimeInterval T, ∀ s ∈ profileTimeInterval T,
      ∀ s' ∈ profileTimeInterval T, ∀ z z' : Phase,
        D.Pkernel s' t z z' - D.Pkernel s t z z' = ∫ u in s..s', bi_G D u t z z') ∧
    (∀ t ∈ profileTimeInterval T,
      ContinuousOn (fun p : ℝ × (Phase × Phase) => bi_G D p.1 t p.2.1 p.2.2)
        (profileTimeInterval T ×ˢ (Set.univ : Set (Phase × Phase)))) := by
  haveI := isProbabilityMeasure_vlasovMeasure_zero hbase
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hbase.hT]⟩
  haveI : (vlasovMeasure f 0).IsOpenPosMeasure :=
    be_openPos_of_pos ((hbase.schwartz.contDiff 0 h0).continuous.measurable) (hbase.positive 0 h0)
  have hab : (0 : ℝ) ≤ T + 1 := by linarith [hbase.hT]
  set K := regularisedPulledBackKernel α χ R f D.base.Φ with hKdef
  have hrepIcc : ∀ r ∈ Icc (0 : ℝ) (T + 1), RepresentsIntegralOperator (K r) (D.TR r) :=
    D.regularisedPropagator.represents
  have hTc' : ContinuousOn D.TR (Icc (0 : ℝ) (T + 1)) :=
    rb_regTR_continuousOn hα hbase hχ hR D.base.frame D.regularisedPropagator.represents
  have hsmooth : SmoothKernelFamily (vlasovMeasure f 0) (Icc (0 : ℝ) (T + 1)) K :=
    rk_smoothFamily hα hbase D.base.frame hχ hR
  have hK := kp_global_of_smooth hab hsmooth
  have hTc : Continuous (kpExt D.TR 0 (T + 1)) :=
    hTc'.comp_continuous (kpProj_continuous 0 (T + 1)) (fun x => kpProj_mem hab x)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T + 1)).exists_bound_of_continuousOn hTc'
  have hM : ∀ r, ‖kpExt D.TR 0 (T + 1) r‖ ≤ C := fun r => hC _ (kpProj_mem hab r)
  have hV := kp_isProp (K := K) hrepIcc hTc' hab
  have hid := IsLinearisedPropagator.unique (a := 0) (b := T + 1) (K := K) (T := D.TR)
    D.regularisedPropagator hV hTc'
  have hUR : ∀ t ∈ Icc (0 : ℝ) (T + 1), ∀ s ∈ Icc (0 : ℝ) (T + 1),
      D.UR t s = pr_U (kpExt D.TR 0 (T + 1)) t s := fun t ht s hs => hid s hs t ht
  obtain ⟨CK, _, hCK⟩ := hK.bd
  obtain ⟨CP, _, hCP⟩ := D.bounded
  have hkpI : ∀ r, kpProj 0 (T + 1) r ∈ profileTimeInterval T := fun r => kpProj_mem hab r
  have hKc : Continuous fun q : ℝ × (Phase × Phase) => K (kpProj 0 (T + 1) q.1) q.2.1 q.2.2 :=
    hK.cont
  have hKrep : ∀ r, RepresentsIntegralOperator (K (kpProj 0 (T + 1) r)) (kpExt D.TR 0 (T + 1) r) :=
    fun r => hrepIcc (kpProj 0 (T + 1) r) (kpProj_mem hab r)
  -- the common data at a fixed terminal time `t`
  have hdata : ∀ t ∈ profileTimeInterval T,
      Continuous (fun q : ℝ × (Phase × Phase) => D.Pkernel (kpProj 0 (T + 1) q.1) t q.2.1 q.2.2) ∧
      (∀ r z z', |D.Pkernel (kpProj 0 (T + 1) r) t z z'| ≤ CP) ∧
      (∀ r, RepresentsIntegralOperator (D.Pkernel (kpProj 0 (T + 1) r) t)
        (bi_Pg (kpExt D.TR 0 (T + 1)) t (kpProj 0 (T + 1) r))) := by
    intro t ht
    refine ⟨?_, fun r z z' => hCP _ (hkpI r) t ht z z', fun r => ?_⟩
    · have hjc := D.joint_continuous
      have hf : Continuous fun q : ℝ × (Phase × Phase) =>
          ((kpProj 0 (T + 1) q.1, t), q.2) :=
        ((((kpProj_continuous 0 (T + 1)).comp continuous_fst).prodMk continuous_const).prodMk
          continuous_snd)
      exact hjc.comp_continuous hf (fun q => ⟨⟨hkpI q.1, ht⟩, mem_univ _⟩)
    · have e : bi_Pg (kpExt D.TR 0 (T + 1)) t (kpProj 0 (T + 1) r) =
          P_R D.UR (kpProj 0 (T + 1) r) t := by
        unfold bi_Pg P_R
        rw [hUR t ht _ (kpProj_mem hab r)]
        rfl
      rw [e]
      exact D.represents_Pkernel (kpProj 0 (T + 1) r) (kpProj_mem hab r) t ht
  have hPgc : ∀ t' : ℝ, Continuous (bi_Pg (kpExt D.TR 0 (T + 1)) t') := fun t' => by
    have hV : Continuous fun u => pr_U (kpExt D.TR 0 (T + 1)) t' u :=
      (kp_pr_U_cont hTc hM).comp (continuous_const.prodMk continuous_id)
    have hA : Continuous fun u => (pr_U (kpExt D.TR 0 (T + 1)) t' u)† :=
      ContinuousLinearMap.adjoint.isometry.continuous.comp hV
    unfold bi_Pg
    exact continuous_const.sub (hA.mul hV)
  constructor
  · intro t ht s hs s' hs' z z'
    have hs0 : s ∈ Icc (0 : ℝ) (T + 1) := hs
    have hs0' : s' ∈ Icc (0 : ℝ) (T + 1) := hs'
    obtain ⟨hPk, hPb, _⟩ := hdata t ht
    have hPcc : Continuous fun r => bi_Pg (kpExt D.TR 0 (T + 1)) t (kpProj 0 (T + 1) r) :=
      (hPgc t).comp (kpProj_continuous 0 (T + 1))
    have hPcI : ∀ r ∈ Icc (0 : ℝ) (T + 1),
        (fun r => bi_Pg (kpExt D.TR 0 (T + 1)) t (kpProj 0 (T + 1) r)) r =
          bi_Pg (kpExt D.TR 0 (T + 1)) t r := fun r hr => by
      show bi_Pg (kpExt D.TR 0 (T + 1)) t (kpProj 0 (T + 1) r) = _
      rw [kpProj_of_mem hr]
    have hPrep : ∀ r, RepresentsIntegralOperator
        ((fun r => D.Pkernel (kpProj 0 (T + 1) r) t) r)
        ((fun r => bi_Pg (kpExt D.TR 0 (T + 1)) t (kpProj 0 (T + 1) r)) r) :=
      fun r => (hdata t ht).2.2 r
    have key := bi_core (μ := vlasovMeasure f 0) (a := 0) (b := T + 1) (t := t)
      (Tx := kpExt D.TR 0 (T + 1)) hTc (M := C) hM
      (Kc := fun r => K (kpProj 0 (T + 1) r)) (CK := CK) hKc (fun r z w => hCK _ z w) hKrep
      (Pk := fun r => D.Pkernel (kpProj 0 (T + 1) r) t) (CP := CP) hPk hPb
      (Pc := fun r => bi_Pg (kpExt D.TR 0 (T + 1)) t (kpProj 0 (T + 1) r)) hPcc hPrep hPcI
      hs0 hs0' z z'
    simp only [kpProj_of_mem hs0, kpProj_of_mem hs0'] at key
    have hint : ∫ u in s..s', bi_Gk (vlasovMeasure f 0) (fun r => K (kpProj 0 (T + 1) r))
        (fun r => D.Pkernel (kpProj 0 (T + 1) r) t) u z z' = ∫ u in s..s', bi_G D u t z z' := by
      refine intervalIntegral.integral_congr (fun u hu => ?_)
      have hu' : kpProj 0 (T + 1) u = u := kpProj_of_mem (Set.uIcc_subset_Icc hs0 hs0' hu)
      simp only [bi_G, bi_Gk, hu']
      try rfl
    exact key.trans hint
  · intro t ht
    obtain ⟨hPk, hPb, _⟩ := hdata t ht
    have hcont := bi_Gk_cont (μ := vlasovMeasure f 0)
      (Kc := fun r => K (kpProj 0 (T + 1) r)) (Pk := fun r => D.Pkernel (kpProj 0 (T + 1) r) t)
      (CK := CK) (CP := CP) hKc (fun r z w => hCK _ z w) hPk (fun r z w => hPb r z w)
    refine hcont.continuousOn.congr ?_
    rintro ⟨u, z, z'⟩ hu
    have hu0 : u ∈ Icc (0 : ℝ) (T + 1) := hu.1
    have hu' : kpProj 0 (T + 1) u = u := kpProj_of_mem hu0
    simp only [bi_G, bi_Gk, hu']
    try rfl

end RieszChaos.Proofs
