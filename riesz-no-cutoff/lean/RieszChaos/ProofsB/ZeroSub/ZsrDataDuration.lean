module

public import RieszChaos.ProofsB.ZeroSub.ZsrCore
public import RieszChaos.ProofsB.ZeroSub.ZsrDuration
public import RieszChaos.ProofsB.ZeroSub.ZsrData

/-! # Duration bound for the backward data in the common frame -/
@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

set_option maxHeartbeats 600000 in
theorem zsr_backwardData_duration {α T R : ℝ} {f g : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {D : LinearisedData α T f} [IsProbabilityMeasure (vlasovMeasure g 0)]
    [(vlasovMeasure g 0).IsOpenPosMeasure] (hT : 0 < T + 1)
    (hK : SmoothKernelFamily (vlasovMeasure g 0) (profileTimeInterval T)
      (regularisedPulledBackKernel α χ R g D.Φ))
    (P : ZsbBackwardData D g χ R) (hGc : ContinuousOn P.TR (profileTimeInterval T))
    (hP : P.P = kp10P (kp_global_of_smooth hT.le hK) (kpExt P.TR 0 (T + 1)))
    {w : Phase → ℝ} (hwc : Continuous w) (hw0 : ∀ z, 0 < w z)
    (hw : Integrable (fun z => w z ^ 2) (vlasovMeasure g 0))
    {A B CR S : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hCR : 0 ≤ CR) (hS : 0 ≤ S)
    (hKb : ∀ r ∈ profileTimeInterval T, ∀ z y,
      |regularisedPulledBackKernel α χ R g D.Φ r z y| ≤ A * w z * w y)
    (hPb : ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T, ∀ z y,
      |P.P s t z y| ≤ B * w z * w y)
    (hcol : ∀ r ∈ processTimeInterval T, ∀ y,
      (∫ z, w z * |regularisedPulledBackKernel α χ R g D.Φ r z y| ∂vlasovMeasure g 0) ≤ CR * w y)
    (hseed : ∀ s ∈ processTimeInterval T, ∀ t ∈ processTimeInterval T, ∀ z y,
      |∫ r in s..t, regularisedPulledBackKernel α χ R g D.Φ r z y +
        regularisedPulledBackKernel α χ R g D.Φ r y z| ≤ S * w z * w y) :
    ∀ s ∈ processTimeInterval T, ∀ t ∈ processTimeInterval T, ∀ z y,
      |P.P s t z y| ≤ (S * Real.exp (4 * CR * T)) * w z * w y := by
  intro s hs t ht z y
  let μ := vlasovMeasure g 0
  let p := kpProj 0 (T+1)
  let K := fun r => regularisedPulledBackKernel α χ R g D.Φ (p r)
  let Kx : GlobalKernel μ K := kp_global_of_smooth hT.le hK
  let Q := fun r => P.P (p r) t
  let G := kpExt P.TR 0 (T+1)
  change P.P = kp10P Kx G at hP
  have hmem (r : ℝ) : p r ∈ profileTimeInterval T := kpProj_mem hT.le r
  have hsub : processTimeInterval T ⊆ profileTimeInterval T := fun _ hu =>
    ⟨hu.1, hu.2.trans (by linarith)⟩
  have hproj (r : ℝ) (hr : r ∈ profileTimeInterval T) : p r = r := kpProj_of_mem hr
  have hG : Continuous G :=
    hGc.comp_continuous (kpProj_continuous 0 (T+1)) hmem
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T+1)).exists_bound_of_continuousOn hGc
  have hMx : ∀ r, ‖G r‖ ≤ M := fun r => hM _ (hmem r)
  have hrep : ∀ r, RepresentsIntegralOperator (K r) (G r) :=
    fun r => P.prop.represents _ (hmem r)
  have hQt : Q t = fun _ _ => 0 := by
    funext a b
    dsimp only [Q]
    rw [hproj t (hsub ht), hP]
    exact zsr_kp10P_diag Kx G t a b
  have hQc : Continuous (fun x : ℝ × (Phase × Phase) => Q x.1 x.2.1 x.2.2) := by
    have hcont := (kp10_joint_cont Kx hG hMx).comp
      (f := fun x : ℝ × (Phase × Phase) => ((p x.1, t), x.2))
      ((((kpProj_continuous 0 (T+1)).comp continuous_fst).prodMk continuous_const).prodMk continuous_snd)
    change Continuous (fun x : ℝ × (Phase × Phase) => P.P (p x.1) t x.2.1 x.2.2)
    rw [hP]
    exact hcont
  have hcore (u : ℝ) (hu : u ∈ processTimeInterval T) (a b : Phase) :
      Q t a b - Q u a b = ∫ r in u..t, bi_Gk μ K Q r a b := by
    dsimp only [Q]
    rw [hproj t (hsub ht), hproj u (hsub hu), hP]
    refine (zsr_kp10P_integral_eq Kx hG hMx hrep (hsub hu) (hsub ht) (hsub ht) a b).trans ?_
    apply intervalIntegral.integral_congr
    intro r hr
    have hp : p r = r := hproj r (uIcc_subset_Icc (hsub hu) (hsub ht) hr)
    simp only [bi_Gk, hp]
  have hseed' (u : ℝ) (hu : u ∈ processTimeInterval T) (a b : Phase) :
      |∫ r in u..t, K r a b + K r b a| ≤ S * w a * w b := by
    have e : (∫ r in u..t, K r a b + K r b a) =
        ∫ r in u..t, regularisedPulledBackKernel α χ R g D.Φ r a b +
          regularisedPulledBackKernel α χ R g D.Φ r b a := by
      exact intervalIntegral.integral_congr fun r hr => by
        dsimp only [K]
        rw [hproj r (uIcc_subset_Icc (hsub hu) (hsub ht) hr)]
    rw [e]
    exact hseed u hu t ht a b
  have hm : 0 < ∫ z, w z ^ 2 ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun z => sq_nonneg (w z)) hw]
    have hsupport : Function.support (fun z => w z ^ 2) = univ := by
      ext z
      simp [Function.mem_support, (hw0 z).ne']
    simp [hsupport]
  have hout := zsr_duration_gronwall hwc hw0 hw hm hA hB hCR hS ht Kx.cont hQc
    (fun r a b => hKb _ (hmem r) a b) (fun r a b => hPb _ (hmem r) t (hsub ht) a b)
    (fun r hr b => by
      simpa only [K, hproj r (hsub hr)] using hcol r hr b)
    (fun a b => congrFun (congrFun hQt a) b) hcore hseed' s hs z y
  simpa only [Q, hproj s (hsub hs)] using hout

#print axioms zsr_backwardData_duration

end RieszChaos.ProofsB
