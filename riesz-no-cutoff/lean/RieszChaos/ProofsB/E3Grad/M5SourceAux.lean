module

public import RieszChaos.ProofsB.E3Grad.M5SourceAuxMid

public import RieszChaos.ProofsB.E3Grad.M5ShellMain
public import RieszChaos.ProofsB.E3Grad.M5LogBounds
public import RieszChaos.ProofsB.KernelHSNormFubini
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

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

set_option maxHeartbeats 790000 in
/-- First-variable derivative of the centring part has a logarithmic cutoff
cost `C (1 + log(1/d))`. -/
lemma regCentring_fderiv_log_bound (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℝ), 0 < d → d < 1 →
      ∀ v ∈ softTimeInterval T0, ∀ z z' : Phase,
        ‖fderiv ℝ (fun w : Phase => regCentringPulledBackKernel χ d f Φ v w z') z‖ ≤
          C * (1 + Real.log (1 / d)) := by
  classical
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hframe : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  obtain ⟨B, hB0, hB⟩ := ecm1_score_bound hf
  obtain ⟨Mf, hMf0, hMf⟩ := ecm1_flow_fderiv_bound hf hframe hT0
  obtain ⟨Lψ, hLψ0, hLψ⟩ := hf.score_boundedLipschitz.lipschitz
  obtain ⟨Clog, hClog0, hClog⟩ := rkFieldDeriv_log_bound hb hΦ
  obtain ⟨Cρ0, hCρ00, hCρ⟩ := soft_spatialDensity_bound hf.regularity
  let Ebound : ℝ := Cρ0 * m14CutoffCoreIntegral + 1
  have hEbound0 : 0 ≤ Ebound := by
    have hpi0 : 0 ≤ m14CutoffCoreIntegral := by
      unfold m14CutoffCoreIntegral
      positivity
    positivity
  let C : ℝ := 2 * Lψ * Mf * Ebound + B * Mf * Clog
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun d hd0 hd1 v hv z z' => ?_⟩
  have hlog0 : 0 ≤ Real.log (1 / d) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hd0]
    linarith
  have h1log1 : (1 : ℝ) ≤ 1 + Real.log (1 / d) := by linarith
  have hC2 : ContDiff ℝ 2 (f v) := ecm1_slice_contDiff hf hv 2
  have hposf : ∀ w, 0 < f v w := fun w => SoftProfileCoulomb.positive_at hf hv w
  set Dflow : Phase →L[ℝ] Phase := fderiv ℝ (fun w : Phase => Φ v 0 w) z with hDflowdef
  set Dpos : Phase →L[ℝ] Pos :=
    (ContinuousLinearMap.fst ℝ Pos Pos).comp Dflow with hDposdef
  have hDflow_norm : ‖Dflow‖ ≤ Mf := hMf v hv z
  have hDpos_apply : ∀ h : Phase, ‖Dpos h‖ ≤ Mf * ‖h‖ := by
    intro h
    have h1 : Dpos h = (Dflow h).1 := rfl
    have h2 : ‖Dpos h‖ ≤ ‖Dflow h‖ := by rw [h1]; exact norm_fst_le _
    have h3 : ‖Dflow h‖ ≤ Mf * ‖h‖ :=
      (ContinuousLinearMap.le_opNorm Dflow h).trans
        (mul_le_mul_of_nonneg_right hDflow_norm (norm_nonneg h))
    exact h2.trans h3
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
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [neg_apply, norm_neg]
  have hDψbd : ∀ h : Phase,
      ‖(rkScoreDeriv f v (Φ v 0 z)).comp Dflow h‖ ≤ (2 * Lψ * Mf) * ‖h‖ := by
    intro h
    have hsc : ‖rkScoreDeriv f v (Φ v 0 z)‖ ≤ 2 * Lψ := by
      have hres := rk_velocityScore_fderiv_bound (g := fun w => velocityScore f v w) (L := Lψ)
        (fun z₁ z₂ => hLψ v hv z₁ z₂) hLψ0 (Φ v 0 z)
      rwa [(rk_velocityScore_hasFDerivAt hC2 hposf (Φ v 0 z)).fderiv] at hres
    have happ : ‖(rkScoreDeriv f v (Φ v 0 z)).comp Dflow h‖ ≤
        ‖rkScoreDeriv f v (Φ v 0 z)‖ * ‖Dflow h‖ := by
      rw [ContinuousLinearMap.comp_apply]
      exact ContinuousLinearMap.le_opNorm _ _
    have hflowbd : ‖Dflow h‖ ≤ Mf * ‖h‖ :=
      (ContinuousLinearMap.le_opNorm Dflow h).trans
        (mul_le_mul_of_nonneg_right hDflow_norm (norm_nonneg h))
    calc ‖(rkScoreDeriv f v (Φ v 0 z)).comp Dflow h‖
        ≤ ‖rkScoreDeriv f v (Φ v 0 z)‖ * ‖Dflow h‖ := happ
      _ ≤ (2 * Lψ) * (Mf * ‖h‖) := by gcongr
      _ = (2 * Lψ * Mf) * ‖h‖ := by ring
  have hDEbd : ∀ h : Phase,
      ‖(rkFieldDeriv 2 χ d f v (position (Φ v 0 z))).comp Dpos h‖ ≤
        (Clog * (1 + Real.log (1 / d)) * Mf) * ‖h‖ := by
    intro h
    have hF := hClog d hd0 hd1 v hv (position (Φ v 0 z))
    have happ : ‖(rkFieldDeriv 2 χ d f v (position (Φ v 0 z))).comp Dpos h‖ ≤
        ‖rkFieldDeriv 2 χ d f v (position (Φ v 0 z))‖ * ‖Dpos h‖ := by
      rw [ContinuousLinearMap.comp_apply]
      exact ContinuousLinearMap.le_opNorm _ _
    have hposbd := hDpos_apply h
    calc ‖(rkFieldDeriv 2 χ d f v (position (Φ v 0 z))).comp Dpos h‖
        ≤ ‖rkFieldDeriv 2 χ d f v (position (Φ v 0 z))‖ * ‖Dpos h‖ := happ
      _ ≤ (Clog * (1 + Real.log (1 / d))) * (Mf * ‖h‖) := by gcongr
      _ = (Clog * (1 + Real.log (1 / d)) * Mf) * ‖h‖ := by ring
  have hψbd : ‖velocityScore f v (Φ v 0 z)‖ ≤ B := hB v hv _
  have hEbd : ‖regularisedRieszField 2 χ d f v (position (Φ v 0 z))‖ ≤ Ebound :=
    m14_regField_bound_unif hf hframe hT0 hCρ00 hCρ hχ hd0 hv
      (position (Φ v 0 z))
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply]
  have hsplit : ‖⟪velocityScore f v (Φ v 0 z),
        (rkFieldDeriv 2 χ d f v (position (Φ v 0 z))).comp Dpos h⟫_ℝ +
      ⟪(rkScoreDeriv f v (Φ v 0 z)).comp Dflow h,
        regularisedRieszField 2 χ d f v (position (Φ v 0 z))⟫_ℝ‖
      ≤ ‖⟪velocityScore f v (Φ v 0 z),
          (rkFieldDeriv 2 χ d f v (position (Φ v 0 z))).comp Dpos h⟫_ℝ‖ +
        ‖⟪(rkScoreDeriv f v (Φ v 0 z)).comp Dflow h,
          regularisedRieszField 2 χ d f v (position (Φ v 0 z))⟫_ℝ‖ :=
    norm_add_le _ _
  refine hsplit.trans ?_
  have hterm1 : ‖⟪velocityScore f v (Φ v 0 z),
        (rkFieldDeriv 2 χ d f v (position (Φ v 0 z))).comp Dpos h⟫_ℝ‖ ≤
      B * ((Clog * (1 + Real.log (1 / d)) * Mf) * ‖h‖) := by
    exact (norm_inner_le_norm _ _).trans (mul_le_mul hψbd (hDEbd h)
      (norm_nonneg _) hB0)
  have hterm2 : ‖⟪(rkScoreDeriv f v (Φ v 0 z)).comp Dflow h,
        regularisedRieszField 2 χ d f v (position (Φ v 0 z))⟫_ℝ‖ ≤
      ((2 * Lψ * Mf) * ‖h‖) * Ebound := by
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hDψbd h) hEbd
      (norm_nonneg _) (by positivity))
  refine (add_le_add hterm1 hterm2).trans ?_
  have hcoef1 : 2 * Lψ * Mf * Ebound ≤ (2 * Lψ * Mf * Ebound) * (1 + Real.log (1 / d)) := by
    nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * Lψ * Mf * Ebound) hlog0]
  have hEq : B * ((Clog * (1 + Real.log (1 / d)) * Mf) * ‖h‖) +
      ((2 * Lψ * Mf) * ‖h‖) * Ebound =
      (B * Mf * Clog * (1 + Real.log (1 / d)) +
        (2 * Lψ * Mf * Ebound)) * ‖h‖ := by ring
  rw [hEq]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
  have hA : B * Mf * Clog * (1 + Real.log (1 / d)) ≤
      (B * Mf * Clog) * (1 + Real.log (1 / d)) := le_of_eq (by ring)
  dsimp only [C]
  nlinarith [hcoef1, hCρ00, hEbound0, hB0, hMf0, hClog0, h1log1]


lemma rawGradKernel_aeStronglyMeasurable_time (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {a0 b0 : ℝ} (ha0 : 0 ≤ a0) (hab : a0 ≤ b0)
    (hbT : b0 ≤ T0) {d : ℝ} (hd : 0 < d) (z z' : Phase) :
    AEStronglyMeasurable (fun v : ℝ => rawGradKernel χ d f Φ v z z')
      (volume.restrict (Set.uIoc a0 b0)) := by
  have hcl := rawGradKernel_clamped_measurable hb hΦ ha0 hab hbT hd
  have hmap : Measurable (fun v : ℝ => ((v, (z, z')) : ℝ × (Phase × Phase))) :=
    measurable_id.prodMk measurable_const
  have hm : Measurable (fun v : ℝ =>
      rawGradKernel χ d f Φ (kpProj a0 b0 v) z z') := by
    have h := hcl.comp hmap
    simpa [Function.comp_def] using h
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Set.uIoc a0 b0) measurableSet_uIoc]
    with v hv
  rw [Set.uIoc_of_le hab] at hv
  have hvI : v ∈ Set.Icc a0 b0 := ⟨le_of_lt hv.1, hv.2⟩
  simp [kpProj_of_mem hvI]

lemma rawGradShell_aeStronglyMeasurable_time (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {a0 b0 : ℝ} (ha0 : 0 ≤ a0) (hab : a0 ≤ b0)
    (hbT : b0 ≤ T0) {d : ℝ} (hd : 0 < d) (a : ℝ) (z z' : Phase) :
    AEStronglyMeasurable (fun v : ℝ => rawGradShell χ d f Φ a v z z')
      (volume.restrict (Set.uIoc a0 b0)) := by
  have hcl := rawGradShell_clamped_measurable hb hΦ (a := a) hd ha0 hab hbT
  have hmap : Measurable (fun v : ℝ => ((v, (z, z')) : ℝ × (Phase × Phase))) :=
    measurable_id.prodMk measurable_const
  have hm : Measurable (fun v : ℝ =>
      rawGradShell χ d f Φ a (kpProj a0 b0 v) z z') := by
    have h := hcl.comp hmap
    simpa [Function.comp_def] using h
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Set.uIoc a0 b0) measurableSet_uIoc]
    with v hv
  rw [Set.uIoc_of_le hab] at hv
  have hvI : v ∈ Set.Icc a0 b0 := ⟨le_of_lt hv.1, hv.2⟩
  simp [kpProj_of_mem hvI]

set_option maxHeartbeats 790000 in
lemma rawGradKernel_intervalIntegrable (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    {a0 b0 : ℝ} (ha0 : 0 ≤ a0) (hbT : b0 ≤ T0) (hab : a0 ≤ b0) (z z' : Phase) :
    IntervalIntegrable (fun v : ℝ => rawGradKernel χ d f Φ v z z') volume a0 b0 := by
  obtain ⟨Cg, Cf, hCg0, hCf0, hglob, hfar⟩ := rawGradKernel_global_and_far_le hb hΦ
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hAE := rawGradKernel_aeStronglyMeasurable_time hb hΦ ha0 hab hbT hd0 z z'
  refine Integrable.of_bound ?_ (Cg / d ^ 3) ?_
  · simpa [Set.uIoc_of_le hab] using hAE
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hvS : v ∈ softTimeInterval T0 :=
      ⟨le_trans ha0 (le_of_lt hv.1), le_trans hv.2 hbT⟩
    have h1 := hglob d hd0 hd1 v hvS z z'
    have h2 : 0 ≤ Cg / d ^ 3 := by positivity
    have h3 : 0 ≤ rawGradKernel χ d f Φ v z z' := by
      unfold rawGradKernel; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg h3]
    exact h1

set_option maxHeartbeats 790000 in
lemma rawGradShell_intervalIntegrable (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {d a : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (ha0' : 0 < a) (hda : d ≤ a) (ha1 : a ≤ 1)
    {a0 b0 : ℝ} (ha0 : 0 ≤ a0) (hbT : b0 ≤ T0) (hab : a0 ≤ b0) (z z' : Phase) :
    IntervalIntegrable (fun v : ℝ => rawGradShell χ d f Φ a v z z') volume a0 b0 := by
  obtain ⟨M0, hM00, hM0⟩ := rawGradKernel_shell_le hb hΦ
  have hMabs0 : 0 ≤ M0 * a ^ (-3 : ℝ) :=
    mul_nonneg hM00 (Real.rpow_nonneg ha0'.le _)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hAE := rawGradShell_aeStronglyMeasurable_time hb hΦ ha0 hab hbT hd0 a z z'
  refine Integrable.of_bound ?_ (M0 * a ^ (-3 : ℝ)) ?_
  · simpa [Set.uIoc_of_le hab] using hAE
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hvS : v ∈ softTimeInterval T0 :=
      ⟨le_trans ha0 (le_of_lt hv.1), le_trans hv.2 hbT⟩
    have hnn : 0 ≤ rawGradShell χ d f Φ a v z z' := by
      unfold rawGradShell
      by_cases hmem : (z, z') ∈ shellSet Φ a v
      · rw [Set.indicator_of_mem hmem]
        have h1 : 0 ≤ rawGradKernel χ d f Φ v z z' := by
          unfold rawGradKernel; positivity
        exact h1
      · rw [Set.indicator_of_notMem hmem]
    have hval : rawGradShell χ d f Φ a v z z' ≤ M0 * a ^ (-3 : ℝ) := by
      unfold rawGradShell
      by_cases hmem : (z, z') ∈ shellSet Φ a v
      · rw [Set.indicator_of_mem hmem]
        exact hM0 d a hd0 hd1 ha0' hda ha1 v hvS z z' hmem
      · rw [Set.indicator_of_notMem hmem]
        exact hMabs0
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hval

set_option maxHeartbeats 790000 in
/-- Pointwise dyadic partition of `rawGradKernel`: far part plus dyadic
shells with radii above the cutoff. -/
lemma rawGradKernel_le_far_add_shells (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1),
      ∀ v ∈ softTimeInterval T0, ∀ z z' : Phase,
        rawGradKernel χ d f Φ v z z' ≤
          Cf * (Set.indicator {p : Phase × Phase | 1 < relDistance Φ v p}
            (1 : Phase × Phase → ℝ) (z, z')) +
          ∑ j ∈ Finset.range (dyadCutoffIndex d hd0),
            rawGradShell χ d f Φ (dyadRadius j) v z z' := by
  obtain ⟨Cg, Cf, hCg0, hCf0, hglob, hfar⟩ := rawGradKernel_global_and_far_le hb hΦ
  refine ⟨Cf, hCf0, fun d hd0 hd1 v hv z z' => ?_⟩
  set J : ℕ := dyadCutoffIndex d hd0 with hJdef
  have hJle : dyadRadius J ≤ d := dyadCutoffIndex_le d hd0
  set t : ℝ := relDistance Φ v (z, z') with htdef
  have hshell_nn : ∀ j : ℕ, 0 ≤ rawGradShell χ d f Φ (dyadRadius j) v z z' := by
    intro j
    unfold rawGradShell
    by_cases hm : (z, z') ∈ shellSet Φ (dyadRadius j) v
    · rw [Set.indicator_of_mem hm]
      unfold rawGradKernel; positivity
    · rw [Set.indicator_of_notMem hm]
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range J, rawGradShell χ d f Φ (dyadRadius j) v z z' :=
    Finset.sum_nonneg (fun j _ => hshell_nn j)
  have hfar_nn : 0 ≤ Cf * Set.indicator {p : Phase × Phase | 1 < relDistance Φ v p}
      (1 : Phase × Phase → ℝ) (z, z') := by
    refine mul_nonneg hCf0 ?_
    by_cases hm : (z, z') ∈ {p : Phase × Phase | 1 < relDistance Φ v p}
    · rw [Set.indicator_of_mem hm]; norm_num
    · rw [Set.indicator_of_notMem hm]
  by_cases hsmall : t ≤ dyadRadius J
  · have hclose : relDistance Φ v (z, z') ≤ d := le_trans hsmall hJle
    have hzero := rawGradKernel_eq_zero_of_inner hb hΦ hd0 hd1 hv hclose
    rw [hzero]
    exact add_nonneg hfar_nn hsum_nn
  · push_neg at hsmall
    by_cases hfar_gt : 1 < t
    · have h1 := hfar d hd0 hd1 v hv z z' (by simpa [htdef] using hfar_gt)
      have hind : Set.indicator {p : Phase × Phase | 1 < relDistance Φ v p}
          (1 : Phase × Phase → ℝ) (z, z') = 1 := by
        rw [Set.indicator_of_mem (by simpa [htdef] using hfar_gt)]
        rfl
      rw [hind, mul_one]
      exact le_trans h1 (le_add_of_nonneg_right hsum_nn)
    · push_neg at hfar_gt
      have ht1 : t ≤ 1 := hfar_gt
      obtain ⟨j, hjJ, hlow, hhigh⟩ := exists_dyadic_shell (J := J) (t := t) hsmall ht1
      have hlow' : dyadRadius j / 2 < relDistance Φ v (z, z') := by
        rw [show dyadRadius j / 2 = dyadRadius (j + 1) by rw [dyadRadius_succ], ← htdef]
        exact hlow
      have hmem : (z, z') ∈ shellSet Φ (dyadRadius j) v := ⟨hlow', by simpa [htdef] using hhigh⟩
      have hshell_eq : rawGradShell χ d f Φ (dyadRadius j) v z z' =
          rawGradKernel χ d f Φ v z z' := by
        unfold rawGradShell
        rw [Set.indicator_of_mem hmem]
      have hle_sum : rawGradKernel χ d f Φ v z z' ≤
          ∑ j' ∈ Finset.range J, rawGradShell χ d f Φ (dyadRadius j') v z z' := by
        have hmemJ : j ∈ Finset.range J := Finset.mem_range.mpr hjJ
        have hsingle := Finset.single_le_sum
          (f := fun j' : ℕ => rawGradShell χ d f Φ (dyadRadius j') v z z')
          (fun j' _ => hshell_nn j') hmemJ
        rw [hshell_eq] at hsingle
        exact hsingle
      exact le_trans hle_sum (le_add_of_nonneg_left hfar_nn)


end RieszChaos.ProofsB.E3
