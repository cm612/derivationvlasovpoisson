module

public import RieszChaos.ProofsB.E3Grad.M5SourceAuxCore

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
/-- Global and far-field bounds for the first-slot derivative of the raw
attraction kernel (complementing `regRaw_snd_fderiv_global_and_far_le`). -/
lemma regRaw_fst_fderiv_global_and_far_le (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ Cg Cf : ℝ, 0 ≤ Cg ∧ 0 ≤ Cf ∧
      (∀ d : ℝ, 0 < d → d < 1 → ∀ v ∈ softTimeInterval T0,
        ∀ z z' : Phase,
          ‖fderiv ℝ (fun w : Phase => regRawPulledBackKernel χ d f Φ v w z') z‖ ≤
            Cg / d ^ 3) ∧
      (∀ d : ℝ, 0 < d → d < 1 → ∀ v ∈ softTimeInterval T0,
        ∀ z z' : Phase, 1 < relDistance Φ v (z, z') →
          ‖fderiv ℝ (fun w : Phase => regRawPulledBackKernel χ d f Φ v w z') z‖ ≤ Cf) := by
  classical
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hframe : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  obtain ⟨B, hB0, hB⟩ := ecm1_score_bound hf
  obtain ⟨Mf, hMf0, hMf⟩ := ecm1_flow_fderiv_bound hf hframe hT0
  obtain ⟨Lψ, hLψ0, hLψ⟩ := hf.score_boundedLipschitz.lipschitz
  obtain ⟨D, hD0, hD⟩ := m4_regKernel_fderiv_bound_exp hχ
  obtain ⟨Cinv, hCinv0, hCinv⟩ := regKernel_fderiv_inv_cube_le (χ := χ) hχ
  have hcalc : ∀ {d : ℝ}, 0 < d → ∀ v ∈ softTimeInterval T0,
      ∀ z z' : Phase, ∀ DK Kb : ℝ, 0 ≤ DK → 0 ≤ Kb →
        ‖fderiv ℝ (regularisedKernel 2 χ d)
          (position (Φ v 0 z) - position (Φ v 0 z'))‖ ≤ DK →
        ‖regularisedKernel 2 χ d
          (position (Φ v 0 z) - position (Φ v 0 z'))‖ ≤ Kb →
        ‖fderiv ℝ (fun w : Phase => regRawPulledBackKernel χ d f Φ v w z') z‖ ≤
          B * DK * Mf + (2 * Lψ * Mf) * Kb := by
    intro d hd0 v hv z z' DK Kb hDK0 hKb0 hDKbd hKbbd
    set Dflow : Phase →L[ℝ] Phase := fderiv ℝ (fun w : Phase => Φ v 0 w) z with hDflowdef
    set Dpos : Phase →L[ℝ] Pos :=
      (ContinuousLinearMap.fst ℝ Pos Pos).comp Dflow with hDposdef
    have hDflow_norm : ‖Dflow‖ ≤ Mf := hMf v hv z
    have hDpos_apply : ∀ h : Phase, ‖Dpos h‖ ≤ Mf * ‖h‖ := by
      intro h
      have h1 : Dpos h = (Dflow h).1 := rfl
      have h2 : ‖Dpos h‖ ≤ ‖Dflow h‖ := by
        rw [h1]; exact norm_fst_le _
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
    have hy_has : HasFDerivAt
        (fun w : Phase => position (Φ v 0 w) - position (Φ v 0 z')) Dpos z :=
      hpos_has.sub_const (position (Φ v 0 z'))
    have hC2 : ContDiff ℝ 2 (f v) := ecm1_slice_contDiff hf hv 2
    have hposf : ∀ w, 0 < f v w := fun w => SoftProfileCoulomb.positive_at hf hv w
    have hψ0 : HasFDerivAt (fun w => velocityScore f v w)
        (rkScoreDeriv f v (Φ v 0 z)) (Φ v 0 z) :=
      rk_velocityScore_hasFDerivAt hC2 hposf (Φ v 0 z)
    have hψ_has : HasFDerivAt (fun w : Phase => velocityScore f v (Φ v 0 w))
        ((rkScoreDeriv f v (Φ v 0 z)).comp Dflow) z := hψ0.comp z hflow_has
    set y0 : Pos := position (Φ v 0 z) - position (Φ v 0 z') with hy0def
    have hKdiff : DifferentiableAt ℝ (regularisedKernel 2 χ d) y0 := by
      have hK := rk_regKernel_contDiff (α := 2) (by norm_num : (1 : ℝ) < 2) hχ hd0
      exact (hK.differentiable (by norm_num)) y0
    have hKcomp : HasFDerivAt
        (fun w : Phase => regularisedKernel 2 χ d
          (position (Φ v 0 w) - position (Φ v 0 z')))
        ((fderiv ℝ (regularisedKernel 2 χ d) y0).comp Dpos) z := by
      have h := (hKdiff.hasFDerivAt).comp z hy_has
      simpa [y0, hy0def, Function.comp_def] using h
    have hfun_eq : (fun w : Phase => regRawPulledBackKernel χ d f Φ v w z') =
        fun w : Phase => ⟪velocityScore f v (Φ v 0 w),
          regularisedKernel 2 χ d (position (Φ v 0 w) - position (Φ v 0 z'))⟫_ℝ := rfl
    have hinner := HasFDerivAt.inner ℝ hψ_has hKcomp
    rw [hfun_eq, hinner.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply]
    have hK'bd : ‖fderiv ℝ (regularisedKernel 2 χ d) y0 (Dpos h)‖ ≤
        DK * Mf * ‖h‖ := by
      have happ := (ContinuousLinearMap.le_opNorm (fderiv ℝ (regularisedKernel 2 χ d) y0)
        (Dpos h)).trans (mul_le_mul_of_nonneg_right hDKbd (norm_nonneg (Dpos h)))
      have hposbd := hDpos_apply h
      calc ‖fderiv ℝ (regularisedKernel 2 χ d) y0 (Dpos h)‖
          ≤ DK * ‖Dpos h‖ := happ
        _ ≤ DK * (Mf * ‖h‖) := by gcongr
        _ = DK * Mf * ‖h‖ := by ring
    have hψ'bd : ∀ h : Phase,
        ‖(rkScoreDeriv f v (Φ v 0 z)).comp Dflow h‖ ≤ (2 * Lψ * Mf) * ‖h‖ := by
      intro h
      have hsc : ‖rkScoreDeriv f v (Φ v 0 z)‖ ≤ 2 * Lψ := by
        have h := rk_velocityScore_fderiv_bound (g := fun w => velocityScore f v w) (L := Lψ)
          (fun z₁ z₂ => hLψ v hv z₁ z₂) hLψ0 (Φ v 0 z)
        rwa [(rk_velocityScore_hasFDerivAt hC2 hposf (Φ v 0 z)).fderiv] at h
      have happ : ‖(rkScoreDeriv f v (Φ v 0 z)).comp Dflow h‖ ≤
          ‖rkScoreDeriv f v (Φ v 0 z)‖ * ‖Dflow h‖ := by
        rw [ContinuousLinearMap.comp_apply]
        exact ContinuousLinearMap.le_opNorm _ _
      have hflowbd : ‖Dflow h‖ ≤ Mf * ‖h‖ := by
        exact (ContinuousLinearMap.le_opNorm Dflow h).trans
          (mul_le_mul_of_nonneg_right hDflow_norm (norm_nonneg h))
      calc ‖(rkScoreDeriv f v (Φ v 0 z)).comp Dflow h‖
          ≤ ‖rkScoreDeriv f v (Φ v 0 z)‖ * ‖Dflow h‖ := happ
        _ ≤ (2 * Lψ) * (Mf * ‖h‖) := by gcongr
        _ = (2 * Lψ * Mf) * ‖h‖ := by ring
    have hψbd : ‖velocityScore f v (Φ v 0 z)‖ ≤ B := hB v hv _
    calc ‖⟪velocityScore f v (Φ v 0 z), fderiv ℝ (regularisedKernel 2 χ d) y0 (Dpos h)⟫_ℝ +
          ⟪(rkScoreDeriv f v (Φ v 0 z)).comp Dflow h,
            regularisedKernel 2 χ d y0⟫_ℝ‖
        ≤ ‖⟪velocityScore f v (Φ v 0 z), fderiv ℝ (regularisedKernel 2 χ d) y0 (Dpos h)⟫_ℝ‖ +
          ‖⟪(rkScoreDeriv f v (Φ v 0 z)).comp Dflow h,
            regularisedKernel 2 χ d y0⟫_ℝ‖ := norm_add_le _ _
      _ ≤ ‖velocityScore f v (Φ v 0 z)‖ *
            ‖fderiv ℝ (regularisedKernel 2 χ d) y0 (Dpos h)‖ +
          ‖(rkScoreDeriv f v (Φ v 0 z)).comp Dflow h‖ *
            ‖regularisedKernel 2 χ d y0‖ := by
          gcongr <;> exact norm_inner_le_norm _ _
      _ ≤ B * (DK * Mf * ‖h‖) + ((2 * Lψ * Mf) * ‖h‖) * Kb := by
          have hterm1 : ‖velocityScore f v (Φ v 0 z)‖ *
              ‖fderiv ℝ (regularisedKernel 2 χ d) y0 (Dpos h)‖ ≤
              B * (DK * Mf * ‖h‖) :=
            mul_le_mul hψbd hK'bd (norm_nonneg _) hB0
          have hterm2 : ‖(rkScoreDeriv f v (Φ v 0 z)).comp Dflow h‖ *
              ‖regularisedKernel 2 χ d y0‖ ≤ ((2 * Lψ * Mf) * ‖h‖) * Kb :=
            mul_le_mul (hψ'bd h) hKbbd (norm_nonneg _) (by positivity)
          exact add_le_add hterm1 hterm2
      _ = (B * DK * Mf + (2 * Lψ * Mf) * Kb) * ‖h‖ := by ring
  have hd2le : ∀ {d : ℝ}, 0 < d → d < 1 → d ^ (-2 : ℝ) ≤ 1 / d ^ 3 := by
    intro d hd0 hd1
    have h1 := rpow_neg_two_le_neg_three hd0 hd1.le
    have h2 : d ^ (-3 : ℝ) = 1 / d ^ 3 := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hd0.le,
        Real.rpow_natCast, one_div]
    rwa [h2] at h1
  refine ⟨B * Mf * D + 2 * Lψ * Mf, B * Mf * Cinv + 2 * Lψ * Mf,
    by positivity, by positivity, ?_, ?_⟩
  · intro d hd0 hd1 v hv z z'
    have hDb := hD d hd0 (position (Φ v 0 z) - position (Φ v 0 z'))
    have hKb := norm_regularisedKernel_le (χ := χ) hχ hd0.le
      (position (Φ v 0 z) - position (Φ v 0 z'))
    have h1 := hcalc hd0 v hv z z' (D / d ^ 3) (d ^ (-2 : ℝ))
      (by positivity) (Real.rpow_nonneg hd0.le _) hDb hKb
    have h2 : (2 * Lψ * Mf) * d ^ (-2 : ℝ) ≤ (2 * Lψ * Mf) * (1 / d ^ 3) :=
      mul_le_mul_of_nonneg_left (hd2le hd0 hd1) (by positivity)
    calc ‖fderiv ℝ (fun w : Phase => regRawPulledBackKernel χ d f Φ v w z') z‖
        ≤ B * (D / d ^ 3) * Mf + (2 * Lψ * Mf) * d ^ (-2 : ℝ) := h1
      _ ≤ B * (D / d ^ 3) * Mf + (2 * Lψ * Mf) * (1 / d ^ 3) := by linarith
      _ = (B * Mf * D + 2 * Lψ * Mf) / d ^ 3 := by ring
  · intro d hd0 hd1 v hv z z' hdist
    set y0 : Pos := position (Φ v 0 z) - position (Φ v 0 z') with hy0def
    have hdist' : 1 < ‖y0‖ := by
      have hrel : ‖y0‖ = ‖relPosition Φ v (z, z')‖ := rfl
      rw [hrel]
      simpa [relDistance] using hdist
    have hy_ge_d : d ≤ ‖y0‖ := le_trans hd1.le (le_of_lt hdist')
    have hDb := hCinv d hd0 y0 hy_ge_d
    have hpowle : ‖y0‖ ^ (-3 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt hdist') (by norm_num)
    have hDb' : ‖fderiv ℝ (regularisedKernel 2 χ d) y0‖ ≤ Cinv := by
      calc ‖fderiv ℝ (regularisedKernel 2 χ d) y0‖ ≤ Cinv * ‖y0‖ ^ (-3 : ℝ) := hDb
        _ ≤ Cinv * 1 := by gcongr
        _ = Cinv := mul_one _
    have hKb : ‖regularisedKernel 2 χ d y0‖ ≤ 1 := by
      calc ‖regularisedKernel 2 χ d y0‖ ≤ ‖y0‖ ^ (-2 : ℝ) :=
            norm_regularisedKernel_two_le (χ := χ) hχ hd0 y0
        _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt hdist') (by norm_num)
    have h1 := hcalc hd0 v hv z z' Cinv 1 hCinv0 (by norm_num) hDb' hKb
    calc ‖fderiv ℝ (fun w : Phase => regRawPulledBackKernel χ d f Φ v w z') z‖
        ≤ B * Cinv * Mf + (2 * Lψ * Mf) * 1 := h1
      _ = B * Mf * Cinv + 2 * Lψ * Mf := by ring


/-- Global and far-field bounds for `rawGradKernel`, combining both slots. -/
lemma rawGradKernel_global_and_far_le (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ Cg Cf : ℝ, 0 ≤ Cg ∧ 0 ≤ Cf ∧
      (∀ d : ℝ, 0 < d → d < 1 → ∀ v ∈ softTimeInterval T0,
        ∀ z z' : Phase, rawGradKernel χ d f Φ v z z' ≤ Cg / d ^ 3) ∧
      (∀ d : ℝ, 0 < d → d < 1 → ∀ v ∈ softTimeInterval T0,
        ∀ z z' : Phase, 1 < relDistance Φ v (z, z') →
          rawGradKernel χ d f Φ v z z' ≤ Cf) := by
  obtain ⟨Cg1, Cf1, hCg10, hCf10, h1⟩ := regRaw_fst_fderiv_global_and_far_le hb hΦ
  obtain ⟨Cg2, Cf2, hCg20, hCf20, h2⟩ := regRaw_snd_fderiv_global_and_far_le hb hΦ
  refine ⟨Cg1 + Cg2, Cf1 + Cf2, by positivity, by positivity, ?_, ?_⟩
  · intro d hd0 hd1 v hv z z'
    unfold rawGradKernel
    calc ‖fderiv ℝ (fun w : Phase => regRawPulledBackKernel χ d f Φ v w z') z‖ +
          ‖fderiv ℝ (fun w : Phase => regRawPulledBackKernel χ d f Φ v z' w) z‖
        ≤ Cg1 / d ^ 3 + Cg2 / d ^ 3 :=
          add_le_add (h1.1 d hd0 hd1 v hv z z') (h2.1 d hd0 hd1 v hv z z')
      _ = (Cg1 + Cg2) / d ^ 3 := by ring
  · intro d hd0 hd1 v hv z z' hdist
    unfold rawGradKernel
    calc ‖fderiv ℝ (fun w : Phase => regRawPulledBackKernel χ d f Φ v w z') z‖ +
          ‖fderiv ℝ (fun w : Phase => regRawPulledBackKernel χ d f Φ v z' w) z‖
        ≤ Cf1 + Cf2 :=
          add_le_add (h1.2 d hd0 hd1 v hv z z' hdist) (h2.2 d hd0 hd1 v hv z z' hdist)
      _ = Cf1 + Cf2 := rfl

set_option maxHeartbeats 790000 in
/-- `rawGradKernel` vanishes strictly inside the cutoff ball. -/
lemma rawGradKernel_eq_zero_of_inner (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    {v : ℝ} (hv : v ∈ softTimeInterval T0) {z z' : Phase}
    (hclose : relDistance Φ v (z, z') ≤ d) :
    rawGradKernel χ d f Φ v z z' = 0 := by
  classical
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hframe : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  have hC2 : ContDiff ℝ 2 (f v) := ecm1_slice_contDiff hf hv 2
  have hposf : ∀ w, 0 < f v w := fun w => SoftProfileCoulomb.positive_at hf hv w
  have hDflow_has : ∀ w : Phase, HasFDerivAt (fun u : Phase => Φ v 0 u)
      (fderiv ℝ (fun u : Phase => Φ v 0 u) w) w := by
    intro w
    have hcd := ecm1_flow_contDiff hframe hv
    exact ((hcd.differentiable (by norm_num)) w).hasFDerivAt
  have hpos_has : ∀ w : Phase, HasFDerivAt (fun u : Phase => position (Φ v 0 u))
      ((ContinuousLinearMap.fst ℝ Pos Pos).comp
        (fderiv ℝ (fun u : Phase => Φ v 0 u) w)) w := by
    intro w
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := (Φ v 0 w))).comp w (hDflow_has w)
    simpa [position, Function.comp_def] using h
  -- first-slot derivative
  have hfirst : ‖fderiv ℝ (fun w : Phase => regRawPulledBackKernel χ d f Φ v w z') z‖ = 0 := by
    set Dflow : Phase →L[ℝ] Phase := fderiv ℝ (fun w : Phase => Φ v 0 w) z with hDflowdef
    set Dpos : Phase →L[ℝ] Pos :=
      (ContinuousLinearMap.fst ℝ Pos Pos).comp Dflow with hDposdef
    have hpos_has_z : HasFDerivAt (fun w : Phase => position (Φ v 0 w)) Dpos z := by
      simpa [Dpos, Dflow] using hpos_has z
    have hy_has : HasFDerivAt
        (fun w : Phase => position (Φ v 0 w) - position (Φ v 0 z')) Dpos z :=
      hpos_has_z.sub_const (position (Φ v 0 z'))
    have hψ0 : HasFDerivAt (fun w => velocityScore f v w)
        (rkScoreDeriv f v (Φ v 0 z)) (Φ v 0 z) :=
      rk_velocityScore_hasFDerivAt hC2 hposf (Φ v 0 z)
    have hψ_has : HasFDerivAt (fun w : Phase => velocityScore f v (Φ v 0 w))
        ((rkScoreDeriv f v (Φ v 0 z)).comp Dflow) z := hψ0.comp z (hDflow_has z)
    set y0 : Pos := position (Φ v 0 z) - position (Φ v 0 z') with hy0def
    have hy_norm : ‖y0‖ ≤ d := by
      have hrel : ‖y0‖ = relDistance Φ v (z, z') := rfl
      rw [hrel]; exact hclose
    have hKzero : regularisedKernel 2 χ d y0 = 0 :=
      rk_regKernel_eq_zero_of_norm_le hχ hd0 hy_norm
    have hKDzero : fderiv ℝ (regularisedKernel 2 χ d) y0 = 0 :=
      regKernel_fderiv_zero_of_norm_le hχ hd0 y0 hy_norm
    have hKdiff : DifferentiableAt ℝ (regularisedKernel 2 χ d) y0 := by
      have hK := rk_regKernel_contDiff (α := 2) (by norm_num : (1 : ℝ) < 2) hχ hd0
      exact (hK.differentiable (by norm_num)) y0
    have hKcomp : HasFDerivAt
        (fun w : Phase => regularisedKernel 2 χ d
          (position (Φ v 0 w) - position (Φ v 0 z')))
        ((fderiv ℝ (regularisedKernel 2 χ d) y0).comp Dpos) z := by
      have h := (hKdiff.hasFDerivAt).comp z hy_has
      simpa [y0, hy0def, Function.comp_def] using h
    have hfun_eq : (fun w : Phase => regRawPulledBackKernel χ d f Φ v w z') =
        fun w : Phase => ⟪velocityScore f v (Φ v 0 w),
          regularisedKernel 2 χ d (position (Φ v 0 w) - position (Φ v 0 z'))⟫_ℝ := rfl
    have hinner := HasFDerivAt.inner ℝ hψ_has hKcomp
    rw [hfun_eq, hinner.fderiv, hKDzero, hKzero]
    apply le_antisymm _ (norm_nonneg _)
    refine ContinuousLinearMap.opNorm_le_bound _ (le_refl 0) fun h => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply]
    simp
  -- second-slot derivative
  have hsecond : ‖fderiv ℝ (fun w : Phase => regRawPulledBackKernel χ d f Φ v z' w) z‖ = 0 := by
    set Dflow : Phase →L[ℝ] Phase := fderiv ℝ (fun w : Phase => Φ v 0 w) z with hDflowdef
    set Dpos : Phase →L[ℝ] Pos :=
      (ContinuousLinearMap.fst ℝ Pos Pos).comp Dflow with hDposdef
    have hpos_has_z : HasFDerivAt (fun w : Phase => position (Φ v 0 w)) Dpos z := by
      simpa [Dpos, Dflow] using hpos_has z
    have hneg_has : HasFDerivAt (fun w : Phase => position (Φ v 0 z') - position (Φ v 0 w))
        (-Dpos) z := hpos_has_z.const_sub (position (Φ v 0 z'))
    set y0 : Pos := position (Φ v 0 z') - position (Φ v 0 z) with hy0def
    have hy_norm : ‖y0‖ ≤ d := by
      have hneg : y0 = -relPosition Φ v (z, z') := by
        simpa [relPosition, y0, hy0def] using
          (neg_sub (position (Φ v 0 z)) (position (Φ v 0 z'))).symm
      rw [hneg, norm_neg]
      simpa [relDistance] using hclose
    have hKzero : regularisedKernel 2 χ d y0 = 0 :=
      rk_regKernel_eq_zero_of_norm_le hχ hd0 hy_norm
    have hKDzero : fderiv ℝ (regularisedKernel 2 χ d) y0 = 0 :=
      regKernel_fderiv_zero_of_norm_le hχ hd0 y0 hy_norm
    have hKdiff : DifferentiableAt ℝ (regularisedKernel 2 χ d) y0 := by
      have hK := rk_regKernel_contDiff (α := 2) (by norm_num : (1 : ℝ) < 2) hχ hd0
      exact (hK.differentiable (by norm_num)) y0
    have hKcomp : HasFDerivAt
        (fun w : Phase => regularisedKernel 2 χ d
          (position (Φ v 0 z') - position (Φ v 0 w)))
        ((fderiv ℝ (regularisedKernel 2 χ d) y0).comp (-Dpos)) z := by
      have h := (hKdiff.hasFDerivAt).comp z hneg_has
      simpa [y0, hy0def, Function.comp_def] using h
    let ψ0 : Pos := velocityScore f v (Φ v 0 z')
    have hinner := (hasFDerivAt_const ψ0 z).inner ℝ hKcomp
    have hfun_eq : (fun w : Phase => regRawPulledBackKernel χ d f Φ v z' w) =
        fun w : Phase => ⟪ψ0, regularisedKernel 2 χ d
          (position (Φ v 0 z') - position (Φ v 0 w))⟫_ℝ := rfl
    rw [hfun_eq, hinner.fderiv, hKDzero, hKzero]
    apply le_antisymm _ (norm_nonneg _)
    refine ContinuousLinearMap.opNorm_le_bound _ (le_refl 0) fun h => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply]
    simp
  unfold rawGradKernel
  rw [hfirst, hsecond]
  norm_num



end RieszChaos.ProofsB.E3
