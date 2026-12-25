module

public import RieszChaos.ProofsB.EcTFrame

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

/-- The pair frame map `(r, (z,z')) ↦ (Φ 0 r z, Φ 0 r z')`. -/
noncomputable def ect_F3 {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (q : ℝ × (Phase × Phase)) : Phase × Phase :=
  (D.Φ 0 q.1 q.2.1, D.Φ 0 q.1 q.2.2)

lemma ect_F3_contDiffOn {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) :
    ContDiffOn ℝ 1 (ect_F3 D) (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) := by
  have hΦ := D.frame.contDiffOn_backward
  have ha : ContDiffOn ℝ 1 (fun q : ℝ × (Phase × Phase) => ((q.1, q.2.1) : ℝ × Phase))
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
  have hb : ContDiffOn ℝ 1 (fun q : ℝ × (Phase × Phase) => ((q.1, q.2.2) : ℝ × Phase))
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
    (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
  have h1 := hΦ.comp ha (fun q hq => ⟨hq.1, mem_univ _⟩)
  have h2 := hΦ.comp hb (fun q hq => ⟨hq.1, mem_univ _⟩)
  exact h1.prodMk h2

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- The explicit `r`-derivative of the pair kernel `r ↦ Pkernel N r t (Φ r z) (Φ r z')`,
as a function of `(s, (z,z'))`. -/
noncomputable def ect_Aform (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)] (t : ℝ) (q : ℝ × (Phase × Phase)) : ℝ :=
  ecPkernelDeriv D hN t q.1 (D.Φ 0 q.1 q.2.1) (D.Φ 0 q.1 q.2.2) +
    fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N q.1 t p.1 p.2) (ect_F3 D q)
      (fderivWithin ℝ (ect_F3 D) (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase)))
        (q.1, q.2) (1, 0))

set_option synthInstance.maxHeartbeats 400000 in
/-- Joint continuity of the explicit `r`-derivative on `[0,T0] × (Phase × Phase)`. -/
lemma ect_Aform_contOn (D : ExactCoulombSetup σ T0 χ f) (hT0 : 0 < T0) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)] {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    ContinuousOn (ect_Aform D hN t)
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) := by
  have hFc : ContinuousOn (ect_F3 D) (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
    (ect_F3_contDiffOn D).continuousOn
  have hmapS : MapsTo (fun q : ℝ × (Phase × Phase) =>
      (((t, q.1), ect_F3 D q) : (ℝ × ℝ) × (Phase × Phase)))
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase)))
      ((softTimeInterval T0 ×ˢ softTimeInterval T0) ×ˢ (univ : Set (Phase × Phase))) :=
    fun q hq => ⟨⟨ht, hq.1⟩, mem_univ _⟩
  have hT1 : ContinuousOn (fun q : ℝ × (Phase × Phase) =>
      (((t, q.1), ect_F3 D q) : (ℝ × ℝ) × (Phase × Phase)))
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
    ((continuous_const.prodMk continuous_fst).continuousOn).prodMk hFc
  have hJ1 := (continuousOn_ecPkernelDeriv D hN).comp hT1 hmapS
  have hT2 : ContinuousOn (fun q : ℝ × (Phase × Phase) =>
      (((q.1, t), ect_F3 D q) : (ℝ × ℝ) × (Phase × Phase)))
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
    ((continuous_fst.prodMk (continuous_const)).continuousOn).prodMk hFc
  have hmapS2 : MapsTo (fun q : ℝ × (Phase × Phase) =>
      (((q.1, t), ect_F3 D q) : (ℝ × ℝ) × (Phase × Phase)))
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase)))
      ((softTimeInterval T0 ×ˢ softTimeInterval T0) ×ˢ (univ : Set (Phase × Phase))) :=
    fun q hq => ⟨⟨hq.1, ht⟩, mem_univ _⟩
  have hJ2 := (EcS.ecs_Pkernel_fderiv_joint D hN).comp hT2 hmapS2
  have hD := ect_fderivWithin_joint_cont (F := ect_F3 D) hT0 (ect_F3_contDiffOn D)
  have hD2 : ContinuousOn (fun q : ℝ × (Phase × Phase) =>
      fderivWithin ℝ (ect_F3 D) (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase)))
        (q.1, q.2) (1, 0))
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
    hD.clm_apply continuousOn_const
  unfold ect_Aform
  exact hJ1.add (hJ2.clm_apply hD2)

/-- Along a fixed direction, the explicit `r`-derivative equals the derivative of the
pair kernel along the frame. -/
lemma ect_Aform_hasDerivWithinAt (D : ExactCoulombSetup σ T0 χ f) (hT0 : 0 < T0)
    {N : ℕ} (hN : 1 ≤ N) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {t s : ℝ} (ht : t ∈ softTimeInterval T0) (hs : s ∈ softTimeInterval T0)
    (z z' : Phase) :
    HasDerivWithinAt (fun r : ℝ => D.ops.Pkernel N r t (D.Φ 0 r z) (D.Φ 0 r z'))
      (ect_Aform D hN t (s, (z, z'))) (softTimeInterval T0) s := by
  have h := EcS.ecs_physKernel_hasDerivWithinAt_formula D hN ht hs z z'
  have e2 : fderivWithin ℝ (fun r : ℝ => (D.Φ 0 r z, D.Φ 0 r z')) (softTimeInterval T0) s 1 =
      fderivWithin ℝ (ect_F3 D) (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase)))
        (s, (z, z')) (1, 0) :=
    ect_time_deriv_eq hT0 (ect_F3_contDiffOn D) hs (z, z')
  refine h.congr_deriv ?_
  dsimp only [ect_Aform]
  rw [e2]
  rfl

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- The pair kernel has a Fréchet derivative in the phase pair at `e0`. -/
lemma ect_P_hasFDerivAt (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)] {s t : ℝ} (hs : s ∈ softTimeInterval T0)
    (ht : t ∈ softTimeInterval T0) (e0 : Phase × Phase) :
    HasFDerivAt (fun e : Phase × Phase => D.ops.Pkernel N s t (D.Φ 0 s e.1) (D.Φ 0 s e.2))
      ((fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) (ect_F3 D (s, e0))).comp
        (fderiv ℝ (fun w : Phase × Phase => ect_F3 D (s, w)) e0)) e0 := by
  have hK : ContDiff ℝ 1 (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) :=
    D.ops.Pkernel_phase_contDiff N s hs t ht
  have hsl := EcS.ecs_slice_contDiff D hs
  have hG : ContDiff ℝ 1 (fun w : Phase × Phase => ect_F3 D (s, w)) :=
    (hsl.comp contDiff_fst).prodMk (hsl.comp contDiff_snd)
  have hK1 := hK.differentiable one_ne_zero (ect_F3 D (s, e0))
  have hG1 := hG.differentiable one_ne_zero e0
  have hd : DifferentiableAt ℝ
      ((fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) ∘ (fun w : Phase × Phase => ect_F3 D (s, w))) e0 :=
    DifferentiableAt.comp e0 hK1 hG1
  have hfd := hd.hasFDerivAt
  rw [fderiv_comp e0 hK1 hG1] at hfd
  exact hfd

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- Joint continuity of the phase-pair derivative of the pair kernel, applied to a
direction, along the frame. -/
lemma ect_B_cont (D : ExactCoulombSetup σ T0 χ f) (hT0 : 0 < T0) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)] {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    ContinuousOn (fun q : ℝ × (Phase × Phase) × (Phase × Phase) =>
      fderiv ℝ (fun p : Phase × Phase => D.ops.Pkernel N q.1 t p.1 p.2) (ect_F3 D (q.1, q.2.1))
        (fderivWithin ℝ (ect_F3 D) (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase)))
          (q.1, q.2.1) (0, q.2.2)))
      (softTimeInterval T0 ×ˢ ((univ : Set (Phase × Phase)) ×ˢ (univ : Set (Phase × Phase)))) := by
  have hmapS : MapsTo (fun q : ℝ × (Phase × Phase) × (Phase × Phase) =>
      (((q.1, t), ect_F3 D (q.1, q.2.1)) : (ℝ × ℝ) × (Phase × Phase)))
      (softTimeInterval T0 ×ˢ ((univ : Set (Phase × Phase)) ×ˢ (univ : Set (Phase × Phase))))
      ((softTimeInterval T0 ×ˢ softTimeInterval T0) ×ˢ (univ : Set (Phase × Phase))) :=
    fun q hq => ⟨⟨hq.1, ht⟩, mem_univ _⟩
  have hFc : ContinuousOn (fun q : ℝ × (Phase × Phase) × (Phase × Phase) =>
      ect_F3 D (q.1, q.2.1))
      (softTimeInterval T0 ×ˢ ((univ : Set (Phase × Phase)) ×ˢ (univ : Set (Phase × Phase)))) :=
    (ect_F3_contDiffOn D).continuousOn.comp
      ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn)
      (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hT1 : ContinuousOn (fun q : ℝ × (Phase × Phase) × (Phase × Phase) =>
      (((q.1, t), ect_F3 D (q.1, q.2.1)) : (ℝ × ℝ) × (Phase × Phase)))
      (softTimeInterval T0 ×ˢ ((univ : Set (Phase × Phase)) ×ˢ (univ : Set (Phase × Phase)))) :=
    ((continuous_fst.prodMk continuous_const).continuousOn).prodMk hFc
  have hK := (EcS.ecs_Pkernel_fderiv_joint D hN).comp hT1 hmapS
  have hDmap : MapsTo (fun q : ℝ × (Phase × Phase) × (Phase × Phase) =>
      ((q.1, q.2.1) : ℝ × (Phase × Phase)))
      (softTimeInterval T0 ×ˢ ((univ : Set (Phase × Phase)) ×ˢ (univ : Set (Phase × Phase))))
      (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))) :=
    fun q hq => ⟨hq.1, mem_univ _⟩
  have hDc : ContinuousOn (fun q : ℝ × (Phase × Phase) × (Phase × Phase) =>
      fderivWithin ℝ (ect_F3 D) (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase)))
        (q.1, q.2.1))
      (softTimeInterval T0 ×ˢ ((univ : Set (Phase × Phase)) ×ˢ (univ : Set (Phase × Phase)))) :=
    (ect_fderivWithin_joint_cont (F := ect_F3 D) hT0 (ect_F3_contDiffOn D)).comp
      ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn) hDmap
  have hDv : ContinuousOn (fun q : ℝ × (Phase × Phase) × (Phase × Phase) =>
      fderivWithin ℝ (ect_F3 D) (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase)))
        (q.1, q.2.1) (0, q.2.2))
      (softTimeInterval T0 ×ˢ ((univ : Set (Phase × Phase)) ×ˢ (univ : Set (Phase × Phase)))) :=
    hDc.clm_apply (continuousOn_const.prodMk (continuous_snd.comp continuous_snd).continuousOn)
  exact hK.clm_apply hDv

end RieszChaos.ProofsB
