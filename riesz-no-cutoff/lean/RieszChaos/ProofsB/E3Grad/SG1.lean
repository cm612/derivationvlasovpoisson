module

public import RieszChaos.ProofsB.E3Grad.M5SourceAux
public import RieszChaos.ProofsB.E3.DyadicProof

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

lemma bSourceKernel_comm (χ : ℝ → ℝ) (d : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (v : ℝ) (z z' : Phase) :
    SoftGrad.bSourceKernel χ d f Φ v z z' = SoftGrad.bSourceKernel χ d f Φ v z' z := by
  unfold SoftGrad.bSourceKernel
  ring

lemma regPulled_clamped_continuous (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {d a0 b0 : ℝ} (hd : 0 < d)
    (ha0 : 0 ≤ a0) (hab : a0 ≤ b0) (hbT : b0 ≤ T0) :
    Continuous (fun q : ℝ × (Phase × Phase) =>
      regularisedPulledBackKernel 2 χ d f Φ (kpProj a0 b0 q.1) q.2.1 q.2.2) := by
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hframe : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  have hcont := regPulled_continuousOn_joint (T0 := T0) (f := f) (Φ := Φ)
    hf hframe hT0 hχ (R := d) hd
  let ψ : ℝ × (Phase × Phase) → ℝ × (Phase × Phase) :=
    fun q => (kpProj a0 b0 q.1, q.2)
  have hψ : Continuous ψ :=
    ((kpProj_continuous a0 b0).comp continuous_fst).prodMk continuous_snd
  have hcomp := hcont.comp (s := Set.univ) hψ.continuousOn (by
    intro q _
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · exact le_trans ha0 (kpProj_mem hab q.1).1
    · exact le_trans (kpProj_mem hab q.1).2 hbT)
  simpa [Function.comp_def, ψ] using continuousOn_univ.mp hcomp

lemma bSource_continuousOn_joint_snd_fixed (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {d : ℝ} (hd : 0 < d) (z' : Phase) :
    ContinuousOn (fun q : ℝ × Phase =>
      SoftGrad.bSourceKernel χ d f Φ q.1 q.2 z')
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) := by
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hframe : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  have hcont := regPulled_continuousOn_joint (T0 := T0) (f := f) (Φ := Φ)
    hf hframe hT0 hχ (R := d) hd
  have hcomp1 : ContinuousOn (fun q : ℝ × Phase =>
      regularisedPulledBackKernel 2 χ d f Φ q.1 q.2 z')
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) := by
    let m1 : ℝ × Phase → ℝ × (Phase × Phase) := fun q => (q.1, (q.2, z'))
    have hm1 : Continuous m1 := by fun_prop
    have hmap : Set.MapsTo m1 (softTimeInterval T0 ×ˢ (Set.univ : Set Phase))
        (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) := by
      intro q hq; exact ⟨hq.1, mem_univ _⟩
    have := hcont.comp hm1.continuousOn hmap
    simpa [m1, Function.comp_def] using this
  have hcomp2 : ContinuousOn (fun q : ℝ × Phase =>
      regularisedPulledBackKernel 2 χ d f Φ q.1 z' q.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set Phase)) := by
    let m2 : ℝ × Phase → ℝ × (Phase × Phase) := fun q => (q.1, (z', q.2))
    have hm2 : Continuous m2 := by fun_prop
    have hmap : Set.MapsTo m2 (softTimeInterval T0 ×ˢ (Set.univ : Set Phase))
        (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) := by
      intro q hq; exact ⟨hq.1, mem_univ _⟩
    have := hcont.comp hm2.continuousOn hmap
    simpa [m2, Function.comp_def] using this
  exact hcomp1.add hcomp2

lemma bSource_clamped_continuous_snd_fixed (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {d : ℝ} (hd : 0 < d)
    {a0 b0 : ℝ} (ha0 : 0 ≤ a0) (hab : a0 ≤ b0) (hbT : b0 ≤ T0) (z' : Phase) :
    Continuous (fun q : ℝ × Phase =>
      SoftGrad.bSourceKernel χ d f Φ (kpProj a0 b0 q.1) q.2 z') := by
  have hK := regPulled_clamped_continuous hb hΦ hd ha0 hab hbT
  let m1 : ℝ × Phase → (ℝ × (Phase × Phase)) := fun q => (q.1, (q.2, z'))
  have hm1 : Continuous m1 := by fun_prop
  let m2 : ℝ × Phase → (ℝ × (Phase × Phase)) := fun q => (q.1, (z', q.2))
  have hm2 : Continuous m2 := by fun_prop
  have h1 : Continuous (fun q : ℝ × Phase =>
      regularisedPulledBackKernel 2 χ d f Φ (kpProj a0 b0 q.1) q.2 z') := by
    have hcomp := hK.comp hm1
    simpa [m1, Function.comp_def] using hcomp
  have h2 : Continuous (fun q : ℝ × Phase =>
      regularisedPulledBackKernel 2 χ d f Φ (kpProj a0 b0 q.1) z' q.2) := by
    have hcomp := hK.comp hm2
    simpa [m2, Function.comp_def] using hcomp
  have hsum := h1.add h2
  refine hsum.congr ?_
  intro q
  rfl


lemma regCentring_hasFDerivAt (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {d : ℝ} (hd0 : 0 < d)
    {v : ℝ} (hv : v ∈ softTimeInterval T0) (z z' : Phase) :
    HasFDerivAt (fun w : Phase => regCentringPulledBackKernel χ d f Φ v w z')
      (fderiv ℝ (fun w : Phase => regCentringPulledBackKernel χ d f Φ v w z') z) z := by
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hframe : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  have hC2 : ContDiff ℝ 2 (f v) := ecm1_slice_contDiff hf hv 2
  have hposf : ∀ w, 0 < f v w := fun w => SoftProfileCoulomb.positive_at hf hv w
  set Dflow : Phase →L[ℝ] Phase := fderiv ℝ (fun w : Phase => Φ v 0 w) z with hDflowdef
  set Dpos : Phase →L[ℝ] Pos :=
    (ContinuousLinearMap.fst ℝ Pos Pos).comp Dflow with hDposdef
  have hflow_has : HasFDerivAt (fun w : Phase => Φ v 0 w) Dflow z := by
    have hcd := ecm1_flow_contDiff hframe hv
    exact ((hcd.differentiable (by norm_num)) z).hasFDerivAt
  have hpos_has : HasFDerivAt (fun w : Phase => position (Φ v 0 w)) Dpos z := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := (Φ v 0 z))).comp z hflow_has
    simpa [Dpos, position, Function.comp_def] using h
  have hψ0 : HasFDerivAt (fun w => velocityScore f v w)
      (rkScoreDeriv f v (Φ v 0 z)) (Φ v 0 z) :=
    rk_velocityScore_hasFDerivAt hC2 hposf (Φ v 0 z)
  have hψ_has : HasFDerivAt (fun w : Phase => velocityScore f v (Φ v 0 w))
      ((rkScoreDeriv f v (Φ v 0 z)).comp Dflow) z := hψ0.comp z hflow_has
  have hE0 : HasFDerivAt (fun x : Pos => regularisedRieszField 2 χ d f v x)
      (rkFieldDeriv 2 χ d f v (position (Φ v 0 z)))
      (position (Φ v 0 z)) :=
    ecm1_field_hasFDerivAt hf hT0 hχ hd0 hv (position (Φ v 0 z))
  have hE_has : HasFDerivAt
      (fun w : Phase => regularisedRieszField 2 χ d f v (position (Φ v 0 w)))
      ((rkFieldDeriv 2 χ d f v (position (Φ v 0 z))).comp Dpos) z := by
    have h := hE0.comp z hpos_has
    simpa [Function.comp_def] using h
  have hinner := HasFDerivAt.inner ℝ hψ_has hE_has
  have hneg := hinner.neg
  have hfun_eq : (fun w : Phase => regCentringPulledBackKernel χ d f Φ v w z') =
      fun w : Phase => -⟪velocityScore f v (Φ v 0 w),
        regularisedRieszField 2 χ d f v (position (Φ v 0 w))⟫_ℝ := rfl
  have hfun_neg : (fun w : Phase => -⟪velocityScore f v (Φ v 0 w),
        regularisedRieszField 2 χ d f v (position (Φ v 0 w))⟫_ℝ) =
      - (fun t : Phase => ⟪velocityScore f v (Φ v 0 t),
        regularisedRieszField 2 χ d f v (position (Φ v 0 t))⟫_ℝ) := rfl
  rw [hfun_eq, hfun_neg, hneg.fderiv]
  exact hneg
lemma fderiv_bSource_fst_norm_le (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ (d : ℝ), 0 < d → d < 1 →
      ∀ v ∈ softTimeInterval T0, ∀ z z' : Phase,
        ‖fderiv ℝ (fun w : Phase => SoftGrad.bSourceKernel χ d f Φ v w z') z‖ ≤
          rawGradKernel χ d f Φ v z z' + Cc * (1 + Real.log (1 / d)) := by
  obtain ⟨Cc, hCc0, hCc⟩ := regCentring_fderiv_log_bound hb hΦ
  refine ⟨Cc, hCc0, fun d hd0 hd1 v hv z z' => ?_⟩
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hframe : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  let K : Phase → Phase → ℝ := fun a b => regularisedPulledBackKernel 2 χ d f Φ v a b
  let R : Phase → Phase → ℝ := fun a b => regRawPulledBackKernel χ d f Φ v a b
  let CcK : Phase → Phase → ℝ := fun a b => regCentringPulledBackKernel χ d f Φ v a b
  have hKdiff : ContDiff ℝ 1 (fun q : Phase × Phase => K q.1 q.2) :=
    m6_family_contDiff_fixed hf hframe hT0 hχ hd0 hv
  have hK1 : HasFDerivAt (fun w : Phase => K w z') (M6.m2_secF K z' z) z :=
    M6.m2_hasFDerivAt_fst_slot hKdiff z' z
  have hK2 : HasFDerivAt (fun w : Phase => K z' w) (M6.m2_secL K z' z) z :=
    M6.m2_hasFDerivAt_snd_slot hKdiff z' z
  have hCent1 : HasFDerivAt (fun w : Phase => CcK w z')
      (fderiv ℝ (fun w : Phase => CcK w z') z) z :=
    regCentring_hasFDerivAt hb hΦ hd0 hv z z'
  have hCent2 : HasFDerivAt (fun w : Phase => CcK z' w) (0 : Phase →L[ℝ] ℝ) z := by
    have hfun : (fun w : Phase => CcK z' w) = fun _ : Phase => CcK z' z := by
      funext w; rfl
    rw [hfun]
    exact hasFDerivAt_const (𝕜 := ℝ) (x := z) (c := CcK z' z)
  -- raw = K - centring, both slots
  have hRaw1_fun : (fun w : Phase => R w z') = fun w => K w z' - CcK w z' := by
    funext w
    have h := regularisedPulledBackKernel_eq_regRaw_add_regCentring
      (χ := χ) (f := f) (Φ := Φ) d v w z'
    dsimp only [K, R, CcK]
    linarith
  have hRaw2_fun : (fun w : Phase => R z' w) = fun w => K z' w - CcK z' w := by
    funext w
    have h := regularisedPulledBackKernel_eq_regRaw_add_regCentring
      (χ := χ) (f := f) (Φ := Φ) d v z' w
    dsimp only [K, R, CcK]
    linarith
  have hRaw1 : HasFDerivAt (fun w : Phase => R w z')
      (M6.m2_secF K z' z - fderiv ℝ (fun w : Phase => CcK w z') z) z := by
    rw [hRaw1_fun]
    exact hK1.sub hCent1
  have hRaw2 : HasFDerivAt (fun w : Phase => R z' w) (M6.m2_secL K z' z - (0 : Phase →L[ℝ] ℝ)) z := by
    rw [hRaw2_fun]
    exact hK2.sub hCent2
  -- identify slot derivatives with fderivs
  have hfdRaw1 : fderiv ℝ (fun w : Phase => R w z') z =
      M6.m2_secF K z' z - fderiv ℝ (fun w : Phase => CcK w z') z := hRaw1.fderiv
  have hfdRaw2 : fderiv ℝ (fun w : Phase => R z' w) z = M6.m2_secL K z' z := by
    simpa using hRaw2.fderiv
  have hK1eq : fderiv ℝ (fun w : Phase => K w z') z =
      fderiv ℝ (fun w : Phase => R w z') z + fderiv ℝ (fun w : Phase => CcK w z') z := by
    rw [hK1.fderiv, hfdRaw1]
    abel
  have hK2eq : fderiv ℝ (fun w : Phase => K z' w) z =
      fderiv ℝ (fun w : Phase => R z' w) z := by
    rw [hK2.fderiv, hfdRaw2]
  have hbs0 : HasFDerivAt (fun w : Phase => SoftGrad.bSourceKernel χ d f Φ v w z')
      (M6.m2_secF K z' z + M6.m2_secL K z' z) z := by
    have h := hK1.add hK2
    have hfun : ((fun w : Phase => K w z') + fun w => K z' w) =
        fun w : Phase => SoftGrad.bSourceKernel χ d f Φ v w z' := by
      funext w
      rfl
    rwa [hfun] at h
  have hbs : HasFDerivAt (fun w : Phase => SoftGrad.bSourceKernel χ d f Φ v w z')
      (fderiv ℝ (fun w : Phase => K w z') z + fderiv ℝ (fun w : Phase => K z' w) z) z := by
    convert hbs0 using 1
    rw [hK1.fderiv, hK2.fderiv]
  have hcentbd := hCc d hd0 hd1 v hv z z'
  have hrawdef : rawGradKernel χ d f Φ v z z' =
      ‖fderiv ℝ (fun w : Phase => R w z') z‖ + ‖fderiv ℝ (fun w : Phase => R z' w) z‖ := rfl
  rw [hrawdef]
  rw [hbs.fderiv, hK1eq, hK2eq]
  calc ‖(fderiv ℝ (fun w : Phase => R w z') z + fderiv ℝ (fun w : Phase => CcK w z') z) +
            fderiv ℝ (fun w : Phase => R z' w) z‖
      ≤ ‖fderiv ℝ (fun w : Phase => R w z') z + fderiv ℝ (fun w : Phase => CcK w z') z‖ +
          ‖fderiv ℝ (fun w : Phase => R z' w) z‖ := norm_add_le _ _
    _ ≤ (‖fderiv ℝ (fun w : Phase => R w z') z‖ + ‖fderiv ℝ (fun w : Phase => CcK w z') z‖) +
          ‖fderiv ℝ (fun w : Phase => R z' w) z‖ :=
        add_le_add (norm_add_le _ _) (le_refl _)
    _ ≤ ‖fderiv ℝ (fun w : Phase => R w z') z‖ + ‖fderiv ℝ (fun w : Phase => R z' w) z‖ +
          Cc * (1 + Real.log (1 / d)) := by
        have hC := hcentbd
        linarith
