module

public import RieszChaos.ProofsB.ZeroSub.ZsrData
public import RieszChaos.ProofsB.ZeroSub.ZsrFixed
public import RieszChaos.ProofsB.ZeroSub.ZsrGeneratorNorm

/-! # Fixed-cutoff bounds uniform across probability measures -/
@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

/-- A common bound for the correction and its three jets. -/
noncomputable def zsrCorrectionConstant (A W L : ℝ) : ℝ :=
  let B := 2 * A * A * Real.exp ((A * W ^ 2) * L) * W ^ 2
  A * L + B * L ^ 2 + (A + B * L)

/-- Fixed-scale constant for the sum of the four backward kernel bounds. -/
noncomputable def zsrFixedConstant (A W L : ℝ) : ℝ :=
  16 * zsrCorrectionConstant A W L +
    17 * zsrCorrectionConstant A W L ^ 2 * W ^ 2

theorem zsr_fixedConstant_nonneg {A W L : ℝ} (hA : 0 ≤ A) (hW : 0 ≤ W) (hL : 0 ≤ L) :
    0 ≤ zsrFixedConstant A W L := by
  unfold zsrFixedConstant zsrCorrectionConstant
  positivity

set_option maxHeartbeats 700000 in
/-- The backward representative constructed in the common frame satisfies
the four weighted jet estimates for every admissible weight. -/
theorem zsr_backwardData_fixed {α T R : ℝ} {f g : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {D : LinearisedData α T f} [IsProbabilityMeasure (vlasovMeasure g 0)]
    (hT : 0 < T + 1)
    (hK : SmoothKernelFamily (vlasovMeasure g 0) (profileTimeInterval T)
      (regularisedPulledBackKernel α χ R g D.Φ))
    (P : ZsbBackwardData D g χ R) (hGc : ContinuousOn P.TR (profileTimeInterval T))
    (hP : P.P = kp10P (kp_global_of_smooth hT.le hK) (kpExt P.TR 0 (T + 1)))
    {A W : ℝ} (hA : 0 ≤ A) (hW : 0 ≤ W) {w : Phase → ℝ}
    (hw : MemLp w 2 (vlasovMeasure g 0)) (hw0 : ∀ z, 0 ≤ w z) (hwB : ‖hw.toLp w‖ ≤ W)
    (hv : ∀ r ∈ profileTimeInterval T, ∀ x : Phase × Phase,
      |regularisedPulledBackKernel α χ R g D.Φ r x.1 x.2| ≤ A * w x.1 * w x.2)
    (hd : ∀ r ∈ profileTimeInterval T, ∀ x : Phase × Phase,
      ‖fderiv ℝ (fun y : Phase × Phase =>
        regularisedPulledBackKernel α χ R g D.Φ r y.1 y.2) x‖ ≤ A * w x.1 * w x.2) :
    ContinuousOn
      (fun p : (ℝ × ℝ) × (Phase × Phase) => P.P p.1.1 p.1.2 p.2.1 p.2.2)
      ((profileTimeInterval T ×ˢ profileTimeInterval T) ×ˢ Set.univ) ∧
    ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
      let K := P.P s t
      let J := fun p : Phase × Phase => derivWithin
        (fun u => P.P s u p.1 p.2) (profileTimeInterval T) t
      ContDiff ℝ 1 (Function.uncurry K) ∧ ContDiff ℝ 1 J ∧ ∀ z y,
        DifferentiableWithinAt ℝ (fun u => P.P u t z y) (profileTimeInterval T) s ∧
        DifferentiableWithinAt ℝ (fun u => P.P s u z y) (profileTimeInterval T) t ∧
        |K z y| + ‖fderiv ℝ (Function.uncurry K) (z,y)‖ +
          |J (z,y)| + ‖fderiv ℝ J (z,y)‖ ≤ zsrFixedConstant A W (T + 2) * w z * w y := by
  let Kx := fun r => regularisedPulledBackKernel α χ R g D.Φ (kpProj 0 (T + 1) r)
  let GK : GlobalKernel (vlasovMeasure g 0) Kx := kp_global_of_smooth hT.le hK
  let G := kpExt P.TR 0 (T + 1)
  have hG : Continuous G :=
    hGc.comp_continuous (kpProj_continuous 0 (T + 1)) (fun r => kpProj_mem hT.le r)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T + 1)).exists_bound_of_continuousOn hGc
  have hMx : ∀ r, ‖G r‖ ≤ M := fun r => hM _ (kpProj_mem hT.le r)
  have hrep : ∀ r, RepresentsIntegralOperator (Kx r) (G r) :=
    fun r => P.prop.represents _ (kpProj_mem hT.le r)
  refine ⟨?_, ?_⟩
  · rw [hP]
    exact (kp10_joint_cont GK hG hMx).continuousOn
  intro s hs t ht
  let L := T + 2
  have hL : 0 ≤ L := by dsimp [L]; linarith
  have hst : |t-s| < L := by
    rw [abs_lt]
    exact ⟨by dsimp [L]; linarith [ht.1, hs.2], by dsimp [L]; linarith [ht.2, hs.1]⟩
  have hvx : ∀ r (x : Phase × Phase), |Kx r x.1 x.2| ≤ A * w x.1 * w x.2 :=
    fun r x => hv _ (kpProj_mem hT.le r) x
  have hdx : ∀ r (x : Phase × Phase),
      ‖fderiv ℝ (fun y : Phase × Phase => Kx r y.1 y.2) x‖ ≤ A * w x.1 * w x.2 :=
    fun r x => hd _ (kpProj_mem hT.le r) x
  have hGW : ∀ r, ‖G r‖ ≤ A * W ^ 2 :=
    fun r => zsr_generator_norm_le GK (hrep r) hw hw0 hA hW hwB (fun r z y => hvx r (z,y))
  have hc := zsr_correction_jets GK hG hGW hL hW hA hw hw0 hwB hvx hdx
  change 0 ≤ zsrCorrectionConstant A W L ∧ _ at hc
  obtain ⟨V, hV, hVb⟩ := GK.bd
  obtain ⟨B, hB, hBb⟩ := GK.dbd
  have hone : MemLp (fun _ : Phase => (1 : ℝ)) 2 (vlasovMeasure g 0) :=
    MemLp.of_bound aestronglyMeasurable_const 1 (ae_of_all _ fun _ => norm_one.le)
  have honeB := kp_norm_toLp_le hone zero_le_one (fun _ => abs_one.le)
  have hc₀ := zsr_correction_jets GK hG hMx hL zero_le_one (add_nonneg hV hB)
    hone (fun _ => zero_le_one) honeB
    (fun r x => by simpa using (hVb r x.1 x.2).trans (le_add_of_nonneg_right hB))
    (fun r x => by simpa using (hBb r x).trans (le_add_of_nonneg_left hV))
  have hwI := (memLp_two_iff_integrable_sq hw.aestronglyMeasurable).1 hw
  have hmoment : (∫ z, w z ^ 2 ∂vlasovMeasure g 0) ≤ W ^ 2 := by
    have he := kp_norm_sq_eq (hw.toLp w)
    have he' : (∫ z, (hw.toLp w) z ^ 2 ∂vlasovMeasure g 0) = ∫ z, w z ^ 2 ∂vlasovMeasure g 0 :=
      integral_congr_ae (hw.coeFn_toLp.mono fun z hz => congrArg (fun q : ℝ => q ^ 2) hz)
    rw [← he', ← he]
    exact (sq_le_sq₀ (norm_nonneg _) hW).2 hwB
  have hj := zsr_fixed_jets GK hG hGW hwI hw0 hc.1 hc₀.1 hst
    (fun r hr x => hc.2 s r hr x) (fun x => by simpa using hc₀.2 s t hst.le x)
    ((uniqueDiffOn_Icc hT).uniqueDiffWithinAt ht)
  dsimp only
  rw [hP]
  refine ⟨hj.1, hj.2.1, fun z y => ?_⟩
  have hi := hj.2.2 z y
  refine ⟨hi.1, hi.2.1, hi.2.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (hw0 y)
  apply mul_le_mul_of_nonneg_right _ (hw0 z)
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left hmoment (by positivity)

#print axioms zsr_fixedConstant_nonneg
#print axioms zsr_backwardData_fixed

end RieszChaos.ProofsB
