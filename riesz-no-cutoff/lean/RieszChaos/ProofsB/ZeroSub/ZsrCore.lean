module

public import RieszChaos.Proofs.BeInitialCore
public import RieszChaos.Proofs.KernelP11

/-! # Pointwise backward equation in the common frame -/
@[expose] public section

open MeasureTheory Set
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

/-- For a global kernel the integral equation for the pointwise Dyson
representative only needs a representing generator and full support. -/
theorem zsr_kp10P_integral_eq {μ : Measure Phase} [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] {K : ℝ → Phase → Phase → ℝ} (hK : GlobalKernel μ K)
    {G : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hGc : Continuous G)
    {M : ℝ} (hM : ∀ r, ‖G r‖ ≤ M) (hrep : ∀ r, RepresentsIntegralOperator (K r) (G r))
    {L t s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) L) (hs' : s' ∈ Icc (0 : ℝ) L)
    (ht : t ∈ Icc (0 : ℝ) L) (z y : Phase) :
    kp10P hK G s' t z y - kp10P hK G s t z y =
      ∫ r in s..s', bi_Gk μ K (fun u => kp10P hK G u t) r z y := by
  let p := kpProj 0 L
  have hL : 0 ≤ L := hs.1.trans hs.2
  let Q := fun r => kp10P hK G (p r) t
  let AQ := fun r => bi_Pg G t (p r)
  have hpc : Continuous p := kpProj_continuous 0 L
  have hQc : Continuous (fun x : ℝ × (Phase × Phase) => Q x.1 x.2.1 x.2.2) :=
    (kp10_joint_cont hK hGc hM).comp
      (f := fun x : ℝ × (Phase × Phase) => ((p x.1, t), x.2))
      ((((hpc.comp continuous_fst).prodMk continuous_const).prodMk continuous_snd))
  have hmem : ∀ r, p r ∈ Icc 0 L := fun r => kpProj_mem hL r
  obtain ⟨C, _, hC⟩ := kp10_bdd_R hK hGc hM hL
  have hinc (x : ℝ) (hx : x ∈ Icc 0 L) : x ∈ Icc (-L) L := ⟨by linarith [hx.1], hx.2⟩
  have hQb : ∀ r z y, |Q r z y| ≤ C :=
    fun r z y => hC _ (hinc _ (hmem r)) _ (hinc _ ht) z y
  have hUc : Continuous (fun u => pr_U G t u) :=
    (kp_pr_U_cont hGc hM).comp (continuous_const.prodMk continuous_id)
  have hAc : Continuous (fun u => (pr_U G t u)†) :=
    ContinuousLinearMap.adjoint.isometry.continuous.comp hUc
  have hAQc : Continuous AQ := (continuous_const.sub (hAc.mul hUc)).comp hpc
  have hQrep : ∀ r, RepresentsIntegralOperator (Q r) (AQ r) :=
    fun r => kp10_represents hK hGc hM hrep (p r) t
  obtain ⟨CK, _, hCK⟩ := hK.bd
  have hc := bi_core (a := 0) (b := L) (t := t) hGc hM hK.cont hCK hrep hQc hQb hAQc hQrep
    (fun r hr => by show bi_Pg G t (p r) = _; have hp : p r = r := kpProj_of_mem hr; rw [hp]) hs hs' z y
  have he : (∫ r in s..s', bi_Gk μ K Q r z y) =
      ∫ r in s..s', bi_Gk μ K (fun u => kp10P hK G u t) r z y := by
    apply intervalIntegral.integral_congr
    intro r hr
    have hr' : p r = r := kpProj_of_mem (uIcc_subset_Icc hs hs' hr)
    simp only [bi_Gk, Q, hr']
  have hs0 : p s = s := kpProj_of_mem hs
  have hs1 : p s' = s' := kpProj_of_mem hs'
  simpa only [he, Q, hs0, hs1] using hc

/-- The kernel representative is pointwise zero at the terminal time. -/
theorem zsr_kp10P_diag {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : ℝ → Phase → Phase → ℝ} (hK : GlobalKernel μ K)
    (G : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (t : ℝ) (z y : Phase) :
    kp10P hK G t t z y = 0 := by
  simp [kp10P, kpC]

#print axioms zsr_kp10P_integral_eq
#print axioms zsr_kp10P_diag

end RieszChaos.ProofsB
