module

public import RieszChaos.ProofsB.E3.Defs
public import RieszChaos.ProofsB.E3.ShellCond
public import RieszChaos.ProofsB.ECM1GradAux
public import RieszChaos.ProofsB.ECM1GradBounds
public import RieszChaos.ProofsB.ECM1SmoothKernel
public import RieszChaos.ProofsB.KernelGeometry
public import RieszChaos.ProofsB.SoftShellBound
public import RieszChaos.ProofsB.SoftBetaContinuity
public import RieszChaos.ProofsB.ECM1SoftOps
public import RieszChaos.Proofs.RegKernel1
public import RieszChaos.Proofs.RegKernelVelocity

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

lemma div_cube_le_rpow_neg_cube {D R a : ℝ} (ha : 0 < a) (hD0 : 0 ≤ D)
    (hR : a / 4 < R) : D / R ^ 3 ≤ 64 * D * a ^ (-3 : ℝ) := by
  have hRpos : 0 < R := by linarith
  have hR3 : (0 : ℝ) < R ^ 3 := by positivity
  have hcube : (a / 4) ^ 3 < R ^ 3 :=
    pow_lt_pow_left₀ hR (by positivity) (by norm_num : (3 : ℕ) ≠ 0)
  have h64 : a ^ 3 / 64 < R ^ 3 := by
    have he : (a / 4) ^ 3 = a ^ 3 / 64 := by ring
    rwa [he] at hcube
  have ha3 : a ^ (-3 : ℝ) = (a ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha.le,
      Real.rpow_natCast]
  rw [div_le_iff₀ hR3]
  have ha3pos : 0 < a ^ 3 := by positivity
  have h1 : (1 : ℝ) / 64 < (a ^ 3)⁻¹ * R ^ 3 := by
    have hmul := mul_lt_mul_of_pos_left h64 (inv_pos.mpr ha3pos)
    have hl : (a ^ 3)⁻¹ * (a ^ 3 / 64) = 1 / 64 := by
      field_simp [ha3pos.ne']
    rwa [hl] at hmul
  have h2 : D ≤ 64 * D * ((a ^ 3)⁻¹ * R ^ 3) := by
    calc D = D * 1 := by ring
      _ ≤ D * (64 * ((a ^ 3)⁻¹ * R ^ 3)) :=
          mul_le_mul_of_nonneg_left (by linarith) hD0
      _ = 64 * D * ((a ^ 3)⁻¹ * R ^ 3) := by ring
  calc D ≤ 64 * D * ((a ^ 3)⁻¹ * R ^ 3) := h2
    _ = 64 * D * a ^ (-3 : ℝ) * R ^ 3 := by rw [ha3]; ring

/-- On a dyadic shell of radius `a ≥ R`, the derivative of the regularised
kernel is bounded by `C a^{-3}` uniformly in `R`. -/
lemma regKernel_fderiv_shell_le (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R a : ℝ), 0 < R → R ≤ a → a ≤ 1 →
      ∀ y : Pos, a / 2 < ‖y‖ → ‖y‖ ≤ a →
        ‖fderiv ℝ (regularisedKernel 2 χ R) y‖ ≤ C * a ^ (-3 : ℝ) := by
  obtain ⟨D, hD0, hD⟩ := m4_regKernel_fderiv_bound_exp (χ := χ) hχ
  refine ⟨64 * D + 16, by positivity, fun R a hR hRa ha1 y hy hya => ?_⟩
  have ha0 : 0 < a := by linarith
  have hy0 : 0 < ‖y‖ := by linarith
  have hyne : y ≠ 0 := by
    intro h; rw [h, norm_zero] at hy0; exact lt_irrefl 0 hy0
  by_cases hfar : 2 * R < ‖y‖
  · have hopen : {z : Pos | 2 * R < ‖z‖} ∈ 𝓝 y :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hfar
    have hev : regularisedKernel 2 χ R =ᶠ[𝓝 y] rieszKernel 2 := by
      filter_upwards [hopen] with z hz
      exact rk_regKernel_eq_riesz_of_two_mul_le hχ hR hz.le
    rw [hev.fderiv_eq]
    have h1 : ‖fderiv ℝ (rieszKernel 2) y‖ ≤ 2 * ‖y‖ ^ (-3 : ℝ) := by
      have h := RieszChaos.Geometry.norm_fderiv_rieszKernel_le_of_one_le (α := 2)
        (by norm_num) hyne
      have hr : ‖y‖ ^ (-(1 + (2 : ℝ))) = ‖y‖ ^ (-3 : ℝ) := by norm_num
      rwa [hr] at h
    have hmono : ‖y‖ ^ (-3 : ℝ) ≤ (a / 2) ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity : 0 < a / 2) hy.le (by norm_num)
    have hpow : (a / 2) ^ (-3 : ℝ) = 8 * a ^ (-3 : ℝ) := by
      have h : (a / 2 : ℝ) = a * (1 / 2) := by ring
      rw [h, Real.mul_rpow ha0.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h2 : ((1 : ℝ) / 2) ^ (-3 : ℝ) = 8 := by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2), Real.rpow_natCast]
        norm_num
      rw [h2]; ring
    calc ‖fderiv ℝ (rieszKernel 2) y‖ ≤ 2 * ‖y‖ ^ (-3 : ℝ) := h1
      _ ≤ 2 * (a / 2) ^ (-3 : ℝ) := by gcongr
      _ = 16 * a ^ (-3 : ℝ) := by rw [hpow]; ring
      _ ≤ (64 * D + 16) * a ^ (-3 : ℝ) := by
          have hnn : 0 ≤ a ^ (-3 : ℝ) := Real.rpow_nonneg ha0.le _
          nlinarith [hD0, hnn]
  · have hyR : ‖y‖ ≤ 2 * R := le_of_not_gt hfar
    have hRgt : a / 4 < R := by linarith
    have hbound := hD R hR y
    have harith := div_cube_le_rpow_neg_cube ha0 hD0 hRgt
    calc ‖fderiv ℝ (regularisedKernel 2 χ R) y‖ ≤ D / R ^ 3 := hbound
      _ ≤ 64 * D * a ^ (-3 : ℝ) := harith
      _ ≤ (64 * D + 16) * a ^ (-3 : ℝ) := by
          have hnn : 0 ≤ a ^ (-3 : ℝ) := Real.rpow_nonneg ha0.le _
          nlinarith [hD0, hnn]

/-- Joint continuity in `(v,z,z')` of the raw attraction kernel on the soft
time interval. -/
lemma regRaw_continuousOn_joint (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun q : ℝ × (Phase × Phase) =>
      regRawPulledBackKernel χ R f Φ q.1 q.2.1 q.2.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) := by
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hframe : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  have hP := regPulled_continuousOn_joint (T0 := T0) (f := f) (Φ := Φ)
    hf hframe hT0 hχ hR
  have hsc := soft_velocityScore_continuousOn hf hT0
  have hE := m14_regField_continuousOn hf hT0 hχ hR
  have hmap1 : ContinuousOn (fun q : ℝ × (Phase × Phase) => (q.1, Φ q.1 0 q.2.1))
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) := by
    refine continuous_fst.continuousOn.prodMk ?_
    exact (hframe.contDiffOn.continuousOn).comp
      (continuous_fst.continuousOn.prodMk
        ((continuous_fst.comp continuous_snd).continuousOn))
      (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hmap2 : ContinuousOn (fun q : ℝ × (Phase × Phase) =>
      (q.1, position (Φ q.1 0 q.2.1)))
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) := by
    refine continuous_fst.continuousOn.prodMk ?_
    exact (continuous_fst.comp_continuousOn
      ((hframe.contDiffOn.continuousOn).comp
        (continuous_fst.continuousOn.prodMk
          ((continuous_fst.comp continuous_snd).continuousOn))
        (fun q hq => ⟨hq.1, mem_univ _⟩)))
  have hψ : ContinuousOn (fun q : ℝ × (Phase × Phase) =>
      velocityScore f q.1 (Φ q.1 0 q.2.1))
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
    hsc.comp hmap1 (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hE' : ContinuousOn (fun q : ℝ × (Phase × Phase) =>
      regularisedRieszField 2 χ R f q.1 (position (Φ q.1 0 q.2.1)))
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) :=
    hE.comp hmap2 (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hcent : ContinuousOn (fun q : ℝ × (Phase × Phase) =>
      regCentringPulledBackKernel χ R f Φ q.1 q.2.1 q.2.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) := by
    have h := ContinuousOn.inner (𝕜 := ℝ) hψ hE'
    refine h.neg.congr ?_
    intro q hq
    rfl
  have heq : (fun q : ℝ × (Phase × Phase) =>
      regRawPulledBackKernel χ R f Φ q.1 q.2.1 q.2.2) =
      fun q : ℝ × (Phase × Phase) =>
        regularisedPulledBackKernel 2 χ R f Φ q.1 q.2.1 q.2.2 -
          regCentringPulledBackKernel χ R f Φ q.1 q.2.1 q.2.2 := by
    funext q
    have h := regularisedPulledBackKernel_eq_regRaw_add_regCentring
      (χ := χ) (f := f) (Φ := Φ) R q.1 q.2.1 q.2.2
    linarith
  rw [heq]
  exact hP.sub hcent


lemma rpow_neg_two_le_neg_three {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    a ^ (-2 : ℝ) ≤ a ^ (-3 : ℝ) := by
  have h1 : a ^ (-2 : ℝ) = (a ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha.le,
      Real.rpow_natCast]
  have h2 : a ^ (-3 : ℝ) = (a ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha.le,
      Real.rpow_natCast]
  rw [h1, h2]
  apply inv_anti₀ (by positivity)
  have h3 : a ^ 3 = a ^ 2 * a := by ring
  rw [h3]
  exact mul_le_of_le_one_right (by positivity) ha1

set_option maxHeartbeats 790000 in
/-- First-slot derivative of the raw attraction kernel on a shell of radius
`a ≥ d`: bounded by `C a^{-3}` uniformly in `d, a, v, z, z'`. -/
lemma regRaw_fst_fderiv_shell_le (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (d a : ℝ), 0 < d → d < 1 → 0 < a → d ≤ a → a ≤ 1 →
      ∀ v ∈ softTimeInterval T0, ∀ z z' : Phase, (z, z') ∈ shellSet Φ a v →
        ‖fderiv ℝ (fun w : Phase => regRawPulledBackKernel χ d f Φ v w z') z‖ ≤
          M * a ^ (-3 : ℝ) := by
  classical
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hframe : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  obtain ⟨B, hB0, hB⟩ := ecm1_score_bound hf
  obtain ⟨Mf, hMf0, hMf⟩ := ecm1_flow_fderiv_bound hf hframe hT0
  obtain ⟨Lψ, hLψ0, hLψ⟩ := hf.score_boundedLipschitz.lipschitz
  obtain ⟨CK, hCK0, hCK⟩ := regKernel_fderiv_shell_le (χ := χ) hχ
  refine ⟨B * (CK * Mf) + 8 * Lψ * Mf, by positivity, ?_⟩
  intro d a hd0 hd1 ha0 hda ha1 v hv z z' hz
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
  rw [ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearMap.prod_apply]
  rw [fderivInnerCLM_apply]
  have hshell : a / 2 < ‖y0‖ ∧ ‖y0‖ ≤ a := by
    simpa [shellSet, relDistance, relPosition, y0, hy0def] using hz
  have hKbd : ‖regularisedKernel 2 χ d y0‖ ≤ 4 * a ^ (-2 : ℝ) := by
    have h1 := norm_regularisedKernel_two_le (χ := χ) hχ hd0 y0
    have hmono : ‖y0‖ ^ (-2 : ℝ) ≤ (a / 2) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity : 0 < a / 2) hshell.1.le (by norm_num)
    have hpow : (a / 2) ^ (-2 : ℝ) = 4 * a ^ (-2 : ℝ) := by
      have h : (a / 2 : ℝ) = a * (1 / 2) := by ring
      rw [h, Real.mul_rpow ha0.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h2 : ((1 : ℝ) / 2) ^ (-2 : ℝ) = 4 := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2), Real.rpow_natCast]
        norm_num
      rw [h2]; ring
    exact h1.trans (hmono.trans_eq hpow)
  have hK'bd : ∀ h : Phase,
      ‖fderiv ℝ (regularisedKernel 2 χ d) y0 (Dpos h)‖ ≤
        (CK * Mf) * a ^ (-3 : ℝ) * ‖h‖ := by
    intro h
    have hfd := hCK d a hd0 hda ha1 y0 hshell.1 hshell.2
    have happ := (ContinuousLinearMap.le_opNorm (fderiv ℝ (regularisedKernel 2 χ d) y0)
      (Dpos h)).trans (mul_le_mul_of_nonneg_right hfd (norm_nonneg (Dpos h)))
    have hposbd := hDpos_apply h
    calc ‖fderiv ℝ (regularisedKernel 2 χ d) y0 (Dpos h)‖
        ≤ (CK * a ^ (-3 : ℝ)) * ‖Dpos h‖ := happ
      _ ≤ (CK * a ^ (-3 : ℝ)) * (Mf * ‖h‖) := by gcongr
      _ = (CK * Mf) * a ^ (-3 : ℝ) * ‖h‖ := by ring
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
  calc ‖⟪velocityScore f v (Φ v 0 z),
        fderiv ℝ (regularisedKernel 2 χ d) y0 (Dpos h)⟫_ℝ +
      ⟪(rkScoreDeriv f v (Φ v 0 z)).comp Dflow h,
        regularisedKernel 2 χ d y0⟫_ℝ‖
      ≤ ‖⟪velocityScore f v (Φ v 0 z),
          fderiv ℝ (regularisedKernel 2 χ d) y0 (Dpos h)⟫_ℝ‖ +
        ‖⟪(rkScoreDeriv f v (Φ v 0 z)).comp Dflow h,
          regularisedKernel 2 χ d y0⟫_ℝ‖ := norm_add_le _ _
    _ ≤ ‖velocityScore f v (Φ v 0 z)‖ *
          ‖fderiv ℝ (regularisedKernel 2 χ d) y0 (Dpos h)‖ +
        ‖(rkScoreDeriv f v (Φ v 0 z)).comp Dflow h‖ *
          ‖regularisedKernel 2 χ d y0‖ := by
        gcongr <;> exact norm_inner_le_norm _ _
    _ ≤ B * ((CK * Mf) * a ^ (-3 : ℝ) * ‖h‖) +
        ((2 * Lψ * Mf) * ‖h‖) * (4 * a ^ (-2 : ℝ)) := by
        gcongr
        · exact hK'bd h
        · exact hψ'bd h
    _ ≤ (B * (CK * Mf) + 8 * Lψ * Mf) * a ^ (-3 : ℝ) * ‖h‖ := by
        have h23 : a ^ (-2 : ℝ) ≤ a ^ (-3 : ℝ) := rpow_neg_two_le_neg_three ha0 ha1
        have hfour : 4 * a ^ (-2 : ℝ) ≤ 4 * a ^ (-3 : ℝ) := by linarith
        have hcoef : 0 ≤ (2 * Lψ * Mf) * ‖h‖ := by positivity
        have hstep : ((2 * Lψ * Mf) * ‖h‖) * (4 * a ^ (-2 : ℝ)) ≤
            ((2 * Lψ * Mf) * ‖h‖) * (4 * a ^ (-3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hfour hcoef
        calc B * ((CK * Mf) * a ^ (-3 : ℝ) * ‖h‖) +
              ((2 * Lψ * Mf) * ‖h‖) * (4 * a ^ (-2 : ℝ))
            ≤ B * ((CK * Mf) * a ^ (-3 : ℝ) * ‖h‖) +
                ((2 * Lψ * Mf) * ‖h‖) * (4 * a ^ (-3 : ℝ)) := by linarith
          _ = (B * (CK * Mf) + 8 * Lψ * Mf) * a ^ (-3 : ℝ) * ‖h‖ := by ring

set_option maxHeartbeats 790000 in
/-- Second-slot derivative of the raw attraction kernel on a shell of radius
`a ≥ d`: bounded by `C a^{-3}` uniformly in `d, a, v, z, z'`. -/
lemma regRaw_snd_fderiv_shell_le (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (d a : ℝ), 0 < d → d < 1 → 0 < a → d ≤ a → a ≤ 1 →
      ∀ v ∈ softTimeInterval T0, ∀ z z' : Phase, (z, z') ∈ shellSet Φ a v →
        ‖fderiv ℝ (fun w : Phase => regRawPulledBackKernel χ d f Φ v z' w) z‖ ≤
          M * a ^ (-3 : ℝ) := by
  classical
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hframe : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  obtain ⟨B, hB0, hB⟩ := ecm1_score_bound hf
  obtain ⟨Mf, hMf0, hMf⟩ := ecm1_flow_fderiv_bound hf hframe hT0
  obtain ⟨CK, hCK0, hCK⟩ := regKernel_fderiv_shell_le (χ := χ) hχ
  refine ⟨B * CK * Mf, by positivity, ?_⟩
  intro d a hd0 hd1 ha0 hda ha1 v hv z z' hz
  set Dflow : Phase →L[ℝ] Phase := fderiv ℝ (fun w : Phase => Φ v 0 w) z with hDflowdef
  have hDflow_norm : ‖Dflow‖ ≤ Mf := hMf v hv z
  have hflow_has : HasFDerivAt (fun w : Phase => Φ v 0 w) Dflow z := by
    have hcd := ecm1_flow_contDiff hframe hv
    exact ((hcd.differentiable (by norm_num)) z).hasFDerivAt
  have hpos_has : HasFDerivAt (fun w : Phase => position (Φ v 0 w))
      ((ContinuousLinearMap.fst ℝ Pos Pos).comp Dflow) z := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := (Φ v 0 z))).comp z hflow_has
    simpa [position, Function.comp_def] using h
  have hneg_has : HasFDerivAt (fun w : Phase => position (Φ v 0 z') - position (Φ v 0 w))
      (-((ContinuousLinearMap.fst ℝ Pos Pos).comp Dflow)) z := by
    exact hpos_has.const_sub (position (Φ v 0 z'))
  have hDpos_apply : ∀ h : Phase,
      ‖((ContinuousLinearMap.fst ℝ Pos Pos).comp Dflow) h‖ ≤ Mf * ‖h‖ := by
    intro h
    have h1 : ((ContinuousLinearMap.fst ℝ Pos Pos).comp Dflow) h = (Dflow h).1 := rfl
    have h2 : ‖((ContinuousLinearMap.fst ℝ Pos Pos).comp Dflow) h‖ ≤ ‖Dflow h‖ := by
      rw [h1]; exact norm_fst_le _
    have h3 : ‖Dflow h‖ ≤ Mf * ‖h‖ :=
      (ContinuousLinearMap.le_opNorm Dflow h).trans
        (mul_le_mul_of_nonneg_right hDflow_norm (norm_nonneg h))
    exact h2.trans h3
  set y0 : Pos := position (Φ v 0 z') - position (Φ v 0 z) with hy0def
  have hKdiff : DifferentiableAt ℝ (regularisedKernel 2 χ d) y0 := by
    have hK := rk_regKernel_contDiff (α := 2) (by norm_num : (1 : ℝ) < 2) hχ hd0
    exact (hK.differentiable (by norm_num)) y0
  have hKcomp : HasFDerivAt
      (fun w : Phase => regularisedKernel 2 χ d
        (position (Φ v 0 z') - position (Φ v 0 w)))
      ((fderiv ℝ (regularisedKernel 2 χ d) y0).comp
        (-((ContinuousLinearMap.fst ℝ Pos Pos).comp Dflow))) z := by
    have h := (hKdiff.hasFDerivAt).comp z hneg_has
    simpa [y0, hy0def, Function.comp_def] using h
  let ψ0 : Pos := velocityScore f v (Φ v 0 z')
  have hinner := (hasFDerivAt_const ψ0 z).inner ℝ hKcomp
  have hfun_eq : (fun w : Phase => regRawPulledBackKernel χ d f Φ v z' w) =
      fun w : Phase => ⟪ψ0, regularisedKernel 2 χ d
        (position (Φ v 0 z') - position (Φ v 0 w))⟫_ℝ := rfl
  rw [hfun_eq, hinner.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearMap.prod_apply]
  rw [fderivInnerCLM_apply]
  have hzero : ((0 : Phase →L[ℝ] Pos)) h = 0 := rfl
  simp only [hzero, inner_zero_left]
  have hshell_rel : a / 2 < ‖relPosition Φ v (z, z')‖ ∧
      ‖relPosition Φ v (z, z')‖ ≤ a := by
    simpa [shellSet, relDistance] using hz
  have hYnorm : ‖y0‖ = ‖relPosition Φ v (z, z')‖ := by
    have hneg : y0 = - relPosition Φ v (z, z') := by
      simpa [relPosition, y0, hy0def] using
        (neg_sub (position (Φ v 0 z)) (position (Φ v 0 z'))).symm
    rw [hneg, norm_neg]
  have hshell : a / 2 < ‖y0‖ ∧ ‖y0‖ ≤ a := by
    rw [hYnorm]; exact hshell_rel
  have hK'bd : ‖fderiv ℝ (regularisedKernel 2 χ d) y0
        ((-((ContinuousLinearMap.fst ℝ Pos Pos).comp Dflow)) h)‖ ≤
      (CK * Mf) * a ^ (-3 : ℝ) * ‖h‖ := by
    have hfd := hCK d a hd0 hda ha1 y0 hshell.1 hshell.2
    have hnorm_apply : ‖(-((ContinuousLinearMap.fst ℝ Pos Pos).comp Dflow)) h‖ =
        ‖((ContinuousLinearMap.fst ℝ Pos Pos).comp Dflow) h‖ := norm_neg _
    have happ := (ContinuousLinearMap.le_opNorm (fderiv ℝ (regularisedKernel 2 χ d) y0)
      ((-((ContinuousLinearMap.fst ℝ Pos Pos).comp Dflow)) h)).trans
      (mul_le_mul_of_nonneg_right hfd (norm_nonneg _))
    have hposbd := hDpos_apply h
    rw [hnorm_apply] at happ
    calc ‖fderiv ℝ (regularisedKernel 2 χ d) y0
          ((-((ContinuousLinearMap.fst ℝ Pos Pos).comp Dflow)) h)‖
        ≤ (CK * a ^ (-3 : ℝ)) *
            ‖((ContinuousLinearMap.fst ℝ Pos Pos).comp Dflow) h‖ := happ
      _ ≤ (CK * a ^ (-3 : ℝ)) * (Mf * ‖h‖) := by gcongr
      _ = (CK * Mf) * a ^ (-3 : ℝ) * ‖h‖ := by ring
  have hψbd : ‖ψ0‖ ≤ B := hB v hv _
  have hstep : ‖⟪ψ0, fderiv ℝ (regularisedKernel 2 χ d) y0
        ((-((ContinuousLinearMap.fst ℝ Pos Pos).comp Dflow)) h)⟫_ℝ‖ ≤
      (B * CK * Mf) * a ^ (-3 : ℝ) * ‖h‖ := by
    calc ‖⟪ψ0, fderiv ℝ (regularisedKernel 2 χ d) y0
          ((-((ContinuousLinearMap.fst ℝ Pos Pos).comp Dflow)) h)⟫_ℝ‖
        ≤ ‖ψ0‖ * ‖fderiv ℝ (regularisedKernel 2 χ d) y0
            ((-((ContinuousLinearMap.fst ℝ Pos Pos).comp Dflow)) h)‖ :=
          norm_inner_le_norm _ _
      _ ≤ B * ((CK * Mf) * a ^ (-3 : ℝ) * ‖h‖) := by gcongr
      _ = (B * CK * Mf) * a ^ (-3 : ℝ) * ‖h‖ := by ring
  simpa [y0, hy0def, ψ0] using hstep

set_option maxHeartbeats 790000 in
/-- Pointwise shell bound for `rawGradKernel`. -/
lemma rawGradKernel_shell_le (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (d a : ℝ), 0 < d → d < 1 → 0 < a → d ≤ a → a ≤ 1 →
      ∀ v ∈ softTimeInterval T0, ∀ z z' : Phase, (z, z') ∈ shellSet Φ a v →
        rawGradKernel χ d f Φ v z z' ≤ M * a ^ (-3 : ℝ) := by
  obtain ⟨M1, hM10, hM1⟩ := regRaw_fst_fderiv_shell_le hb hΦ
  obtain ⟨M2, hM20, hM2⟩ := regRaw_snd_fderiv_shell_le hb hΦ
  refine ⟨M1 + M2, by positivity, fun d a hd0 hd1 ha0 hda ha1 v hv z z' hz => ?_⟩
  have h1 := hM1 d a hd0 hd1 ha0 hda ha1 v hv z z' hz
  have h2 := hM2 d a hd0 hd1 ha0 hda ha1 v hv z z' hz
  unfold rawGradKernel
  calc ‖fderiv ℝ (fun w : Phase => regRawPulledBackKernel χ d f Φ v w z') z‖ +
        ‖fderiv ℝ (fun w : Phase => regRawPulledBackKernel χ d f Φ v z' w) z‖
      ≤ M1 * a ^ (-3 : ℝ) + M2 * a ^ (-3 : ℝ) := add_le_add h1 h2
    _ = (M1 + M2) * a ^ (-3 : ℝ) := by ring
