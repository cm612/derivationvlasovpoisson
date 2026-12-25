module

public import RieszChaos.ProofsB.ECM1GradBounds
public import RieszChaos.ProofsB.ECM1TimeIntegral
public import RieszChaos.ProofsB.KernelGeometry
public import RieszChaos.ProofsB.ExactCoulombCutoffL1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.M6

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- Pointwise bound: the derivative of the regularised Coulomb kernel is
bounded by `C / R` times the (unregularised) Riesz kernel norm. -/
theorem m2_regKernel_fderiv_mul_bound {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ y : Pos,
      ‖fderiv ℝ (regularisedKernel 2 χ R) y‖ ≤ C / R * ‖rieszKernel 2 y‖ := by
  obtain ⟨D, hD0, hD⟩ := m4_regKernel_fderiv_bound_exp hχ
  refine ⟨max (4 * D) 2, by positivity, fun R hR y => ?_⟩
  have hC0 : (0 : ℝ) ≤ max (4 * D) 2 := by positivity
  by_cases hy : ‖y‖ < R
  · -- the kernel vanishes on a neighbourhood of `y`
    have hopen : {z : Pos | ‖z‖ < R} ∈ 𝓝 y :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds hy
    have hev : regularisedKernel 2 χ R =ᶠ[𝓝 y] fun _ => (0 : Pos) := by
      filter_upwards [hopen] with z hz
      exact rk_regKernel_eq_zero_of_norm_le hχ hR hz.le
    rw [hev.fderiv_eq]
    have h0 : fderiv ℝ (fun _ : Pos => (0 : Pos)) y = 0 :=
      (hasFDerivAt_const (0 : Pos) y).fderiv
    rw [h0, norm_zero]
    positivity
  · have hy' : R ≤ ‖y‖ := le_of_not_gt hy
    have hy0 : y ≠ 0 := by
      intro h
      subst h
      simp at hy'
      linarith
    rcases lt_or_ge (2 * R) ‖y‖ with hy2 | hy2
    · -- far regime: `K^R = K` near `y`
      have hev : regularisedKernel 2 χ R =ᶠ[𝓝 y] rieszKernel 2 := by
        have hopen : {z : Pos | 2 * R < ‖z‖} ∈ 𝓝 y :=
          (isOpen_lt continuous_const continuous_norm).mem_nhds hy2
        filter_upwards [hopen] with z hz
        exact rk_regKernel_eq_riesz_of_two_mul_le hχ hR hz.le
      rw [hev.fderiv_eq]
      have h1 : ‖fderiv ℝ (rieszKernel 2) y‖ ≤ 2 * ‖y‖ ^ (-3 : ℝ) := by
        have h := RieszChaos.Geometry.norm_fderiv_rieszKernel_le_of_one_le (α := 2) (by norm_num) hy0
        have hr : ‖y‖ ^ (-(1 + (2 : ℝ))) = ‖y‖ ^ (-3 : ℝ) := by norm_num
        rwa [hr] at h
      have hK : ‖rieszKernel 2 y‖ = ‖y‖ ^ (-2 : ℝ) := norm_rieszKernel_two y
      have hypos : 0 < ‖y‖ := by linarith
      have hpow : ‖y‖ ^ (-3 : ℝ) = ‖y‖⁻¹ * ‖y‖ ^ (-2 : ℝ) := by
        have : (-3 : ℝ) = (-1 : ℝ) + (-2 : ℝ) := by norm_num
        rw [this, Real.rpow_add hypos]
        congr 1
        rw [Real.rpow_neg_one]
      have hinv : ‖y‖⁻¹ ≤ R⁻¹ := by
        apply inv_anti₀ hR
        linarith
      have h2 : 2 * ‖y‖ ^ (-3 : ℝ) ≤ max (4 * D) 2 / R * ‖rieszKernel 2 y‖ := by
        rw [hK, hpow]
        have hstep : 2 * (‖y‖⁻¹ * ‖y‖ ^ (-2 : ℝ)) ≤ 2 * (R⁻¹ * ‖y‖ ^ (-2 : ℝ)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg hypos.le _)) (by norm_num)
        refine hstep.trans ?_
        have hRinv : R⁻¹ = 1 / R := (one_div R).symm
        rw [hRinv]
        have hCge : (2 : ℝ) ≤ max (4 * D) 2 := le_max_right _ _
        calc 2 * (1 / R * ‖y‖ ^ (-2 : ℝ))
            = 2 / R * ‖y‖ ^ (-2 : ℝ) := by ring
          _ ≤ max (4 * D) 2 / R * ‖y‖ ^ (-2 : ℝ) := by
              exact mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right hCge hR.le)
                (Real.rpow_nonneg hypos.le _)
      exact h1.trans h2
    · -- middle regime: `R ≤ ‖y‖ ≤ 2R`
      have hy2' : ‖y‖ ≤ 2 * R := hy2
      have h1 : ‖fderiv ℝ (regularisedKernel 2 χ R) y‖ ≤ D / R ^ 3 := hD R hR y
      have hK : ‖rieszKernel 2 y‖ = ‖y‖ ^ (-2 : ℝ) := norm_rieszKernel_two y
      have hypos : 0 < ‖y‖ := lt_of_lt_of_le hR hy'
      have h2Rpos : 0 < 2 * R := by positivity
      have hRy2 : (2 * R) ^ (-2 : ℝ) ≤ ‖y‖ ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hypos hy2' (by norm_num : (-2 : ℝ) ≤ 0)
      have hstep : D / R ^ 3 ≤ max (4 * D) 2 / R * ‖rieszKernel 2 y‖ := by
        rw [hK]
        have hpow : (2 * R) ^ (-2 : ℝ) = 1 / (4 * R ^ 2) := by
          rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * R), inv_eq_one_div, Real.rpow_two]
          field_simp [hR.ne']
          ring
        have hle : D / R ^ 3 ≤ (4 * D) / R * (2 * R) ^ (-2 : ℝ) := by
          rw [hpow]
          have hD4 : D ≤ 4 * D := by nlinarith [hD0]
          have hpos : 0 < R ^ 3 := by positivity
          rw [div_le_iff₀ hpos]
          have heq : (4 * D) / R * (1 / (4 * R ^ 2)) * R ^ 3 = D := by
            field_simp [hR.ne']
          rw [heq]
        have hmul : (4 * D) / R * (2 * R) ^ (-2 : ℝ) ≤
            max (4 * D) 2 / R * ‖y‖ ^ (-2 : ℝ) := by
          have hCge : (4 * D) ≤ max (4 * D) 2 := le_max_left _ _
          have hnn : 0 ≤ (4 * D) / R := by positivity
          have h1' : (2 * R) ^ (-2 : ℝ) ≤ ‖y‖ ^ (-2 : ℝ) := hRy2
          have h2' : (4 * D) / R * (2 * R) ^ (-2 : ℝ) ≤
              (4 * D) / R * ‖y‖ ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_left h1' hnn
          have h3' : (4 * D) / R * ‖y‖ ^ (-2 : ℝ) ≤
              max (4 * D) 2 / R * ‖y‖ ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hCge hR.le)
              (Real.rpow_nonneg hypos.le _)
          exact h2'.trans h3'
        exact hle.trans hmul
      exact h1.trans hstep

/-- Derivative of the physical kernel `rkPhys` in the second phase slot only. -/
lemma m2_rkDg_zero_fst {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {R : ℝ} {t : ℝ}
    (a b δ : Phase) :
    rkDg 2 χ R f t (a, b) ((0 : Phase), δ) =
      - inner ℝ (velocityScore f t a)
          (fderiv ℝ (regularisedKernel 2 χ R) (a.1 - b.1) δ.1) := by
  rw [rk_rkDg_apply, rk_rkDG_apply]
  have h1 : rkScoreDeriv f t a ((0 : Phase)) = 0 := map_zero _
  have h2 : rkFieldDeriv 2 χ R f t a.1 ((0 : Phase).1) = 0 := by
    rw [show (0 : Phase).1 = 0 from rfl, map_zero]
  have h3 : ((0 : Phase).1 - δ.1) = -δ.1 := by
    rw [show (0 : Phase).1 = 0 from rfl, zero_sub]
  rw [h1, h2, h3, map_neg, sub_zero, inner_zero_left, zero_add, inner_neg_right]

/-- Bound on the derivative of the pulled-back regularised kernel in its
second phase variable, with the `R^{-1} |y|^{-2}` rate. -/
theorem m2_family_snd_fderiv_bound {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hf : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → R ≤ 1 →
      ∀ t ∈ softTimeInterval T0, ∀ w z : Phase,
        ‖fderiv ℝ (fun z' : Phase => regularisedPulledBackKernel 2 χ R f Φ t w z') z‖ ≤
          C / R * ‖rieszKernel 2 (position (Φ t 0 w) - position (Φ t 0 z))‖ := by
  obtain ⟨B, hB0, hB⟩ := ecm1_score_bound hf
  obtain ⟨M, hM0, hM⟩ := ecm1_flow_fderiv_bound hf hΦ hT0
  obtain ⟨C0, hC00, hC0⟩ := m2_regKernel_fderiv_mul_bound hχ
  refine ⟨B * M * C0, by positivity, fun R hR hR1 t ht w z => ?_⟩
  have hFR : HasFDerivAt (fun z' : Phase => regularisedPulledBackKernel 2 χ R f Φ t w z')
      (((rkDg 2 χ R f t (Φ t 0 w, Φ t 0 z)).comp (rkFlowPair Φ t (w, z))).comp
        (ContinuousLinearMap.inr ℝ Phase Phase)) z := by
    have hF := ecm1_family_hasFDerivAt hf hΦ hT0 hχ hR ht (w, z)
    have hlin : HasFDerivAt (fun z' : Phase => ((w, z') : Phase × Phase))
        (ContinuousLinearMap.inr ℝ Phase Phase) z := by
      simpa [ContinuousLinearMap.inr] using
        ((hasFDerivAt_const w z).prodMk (hasFDerivAt_id z))
    exact hF.comp z hlin
  rw [hFR.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hpair : (ContinuousLinearMap.inr ℝ Phase Phase) h = ((0 : Phase), h) := rfl
  rw [hpair]
  have hflow : rkFlowPair Φ t (w, z) ((0 : Phase), h) =
      ((0 : Phase), fderiv ℝ (fun z' : Phase => Φ t 0 z') z h) := by
    unfold rkFlowPair
    simp [ContinuousLinearMap.comp_apply]
  rw [hflow, m2_rkDg_zero_fst, norm_neg]
  have hψ : ‖velocityScore f t (Φ t 0 w)‖ ≤ B := hB t ht _
  have hK := hC0 R hR (position (Φ t 0 w) - position (Φ t 0 z))
  have hfl : ‖fderiv ℝ (fun z' : Phase => Φ t 0 z') z h‖ ≤ M * ‖h‖ := by
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hM t ht z) (norm_nonneg h))
  have hpos : ‖position (fderiv ℝ (fun z' : Phase => Φ t 0 z') z h)‖ ≤ M * ‖h‖ :=
    (norm_fst_le _).trans hfl
  have hKapp : ‖fderiv ℝ (regularisedKernel 2 χ R)
        (position (Φ t 0 w) - position (Φ t 0 z))
        (position (fderiv ℝ (fun z' : Phase => Φ t 0 z') z h))‖ ≤
      (C0 / R * ‖rieszKernel 2 (position (Φ t 0 w) - position (Φ t 0 z))‖) *
        (M * ‖h‖) := by
    have h1 := (ContinuousLinearMap.le_opNorm
      (fderiv ℝ (regularisedKernel 2 χ R)
        (position (Φ t 0 w) - position (Φ t 0 z)))
      (position (fderiv ℝ (fun z' : Phase => Φ t 0 z') z h))).trans
      (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
    exact h1.trans (mul_le_mul_of_nonneg_left hpos (by positivity))
  calc ‖inner ℝ (velocityScore f t (Φ t 0 w))
        (fderiv ℝ (regularisedKernel 2 χ R)
          (position (Φ t 0 w) - position (Φ t 0 z))
          (position (fderiv ℝ (fun z' : Phase => Φ t 0 z') z h)))‖
      ≤ ‖velocityScore f t (Φ t 0 w)‖ *
          ‖fderiv ℝ (regularisedKernel 2 χ R)
            (position (Φ t 0 w) - position (Φ t 0 z))
            (position (fderiv ℝ (fun z' : Phase => Φ t 0 z') z h))‖ :=
        norm_inner_le_norm _ _
    _ ≤ B * ((C0 / R * ‖rieszKernel 2 (position (Φ t 0 w) - position (Φ t 0 z))‖) *
          (M * ‖h‖)) :=
        mul_le_mul hψ hKapp (norm_nonneg _) hB0
    _ = B * M * C0 / R * ‖rieszKernel 2 (position (Φ t 0 w) - position (Φ t 0 z))‖ * ‖h‖ := by
        field_simp

/-- The second-slot derivative as a composition with `inr`. -/
lemma m2_snd_fderiv_eq_comp_inr {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hf : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {t : ℝ} (ht : t ∈ softTimeInterval T0) (w z : Phase) :
    fderiv ℝ (fun z' : Phase => regularisedPulledBackKernel 2 χ R f Φ t w z') z =
      (fderiv ℝ (fun q : Phase × Phase =>
        regularisedPulledBackKernel 2 χ R f Φ t q.1 q.2) (w, z)).comp
          (ContinuousLinearMap.inr ℝ Phase Phase) := by
  have hF := ecm1_family_hasFDerivAt hf hΦ hT0 hχ hR ht (w, z)
  have hlin : HasFDerivAt (fun z' : Phase => ((w, z') : Phase × Phase))
      (ContinuousLinearMap.inr ℝ Phase Phase) z := by
    simpa [ContinuousLinearMap.inr] using
      ((hasFDerivAt_const w z).prodMk (hasFDerivAt_id z))
  have h1 := (hF.comp z hlin).fderiv
  have h2 := hF.fderiv
  have heqfun : ((fun q : Phase × Phase =>
      regularisedPulledBackKernel 2 χ R f Φ t q.1 q.2) ∘ Prod.mk w) =
      (fun z' : Phase => regularisedPulledBackKernel 2 χ R f Φ t w z') := rfl
  rw [heqfun] at h1
  rw [h2]
  exact h1

/-- Pointwise bound on the second-slot partial derivative `kpDsecL` of the
clamped regularised pulled-back kernel, with the `R^{-1} |y|^{-2}` rate. -/
lemma m2_kpDsecL_bound {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hf : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → R ≤ 1 → ∀ r : ℝ, ∀ z w : Phase,
      ‖kpDsecL (Kx := fun r z z' =>
          regularisedPulledBackKernel 2 χ R f Φ (kpProj 0 T0 r) z z') r z w‖ ≤
        C / R * ‖rieszKernel 2 (position (Φ (kpProj 0 T0 r) 0 w) -
          position (Φ (kpProj 0 T0 r) 0 z))‖ := by
  obtain ⟨C, hC0, hC⟩ := m2_family_snd_fderiv_bound hf hΦ hT0 hχ
  refine ⟨C, hC0, fun R hR hR1 r z w => ?_⟩
  have ht : kpProj 0 T0 r ∈ softTimeInterval T0 :=
    ⟨(kpProj_mem hT0.le r).1, (kpProj_mem hT0.le r).2⟩
  have heq := m2_snd_fderiv_eq_comp_inr hf hΦ hT0 hχ hR ht w z
  change ‖(fderiv ℝ (fun q : Phase × Phase =>
      regularisedPulledBackKernel 2 χ R f Φ (kpProj 0 T0 r) q.1 q.2) (w, z)).comp
        (ContinuousLinearMap.inr ℝ Phase Phase)‖ ≤ _
  rw [← heq]
  exact hC R hR hR1 (kpProj 0 T0 r) ht w z

/-- Uniform `L¹` bound in the first phase variable for the second-slot
derivative `kpDsecL` of the clamped regularised pulled-back kernel. -/
theorem m2_kpDsecL_lintegral_bound {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hf : SoftProfileCoulomb T0 f) (hΦ : IsSoftVlasovFrameOn T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ CL : ℝ, 0 ≤ CL ∧ ∀ R : ℝ, 0 < R → R ≤ 1 → ∀ r : ℝ, ∀ z : Phase,
      ∫⁻ w, ENNReal.ofReal ‖kpDsecL (Kx := fun r z z' =>
          regularisedPulledBackKernel 2 χ R f Φ (kpProj 0 T0 r) z z') r z w‖
        ∂(vlasovMeasure f 0) ≤ ENNReal.ofReal (CL / R) := by
  have hΦf : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  obtain ⟨C, hC0, hC⟩ := m2_kpDsecL_bound hf hΦf hT0 hχ
  obtain ⟨CK, hCKtop, hCK⟩ := ecm1_phase_row_bound_uniform hf
  refine ⟨C * CK.toReal, mul_nonneg hC0 ENNReal.toReal_nonneg, fun R hR hR1 r z => ?_⟩
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  let t := kpProj 0 T0 r
  have ht : t ∈ softTimeInterval T0 :=
    ⟨(kpProj_mem hT0.le r).1, (kpProj_mem hT0.le r).2⟩
  let Kx : ℝ → Phase → Phase → ℝ := fun r z z' =>
    regularisedPulledBackKernel 2 χ R f Φ (kpProj 0 T0 r) z z'
  have hK : WKernel (vlasovMeasure f 0) Kx := m6W hf hΦf hT0 hχ hR
  have hcontL : Continuous (fun w : Phase => kpDsecL (Kx := Kx) r z w) := by
    have hDc : Continuous (fun p : Phase × Phase =>
        fderiv ℝ (fun q : Phase × Phase => Kx r q.1 q.2) p) :=
      (hK.diff r).continuous_fderiv one_ne_zero
    have hcomp : Continuous (fun w : Phase =>
        fderiv ℝ (fun q : Phase × Phase => Kx r q.1 q.2) (w, z)) :=
      hDc.comp (continuous_id.prodMk continuous_const)
    change Continuous (fun w : Phase =>
      (fderiv ℝ (fun q : Phase × Phase => Kx r q.1 q.2) (w, z)).comp
        (ContinuousLinearMap.inr ℝ Phase Phase))
    exact hcomp.clm_comp continuous_const
  have hpt : ∀ w : Phase, ‖kpDsecL (Kx := Kx) r z w‖ ≤
      C / R * ‖rieszKernel 2 (position (Φ t 0 w) - position (Φ t 0 z))‖ :=
    fun w => hC R hR hR1 r z w
  have hmeas : Measurable (fun w : Phase => ENNReal.ofReal ‖kpDsecL (Kx := Kx) r z w‖) :=
    (hcontL.norm).measurable.ennreal_ofReal
  have hcongr : (fun w : Phase => ENNReal.ofReal
        (C / R * ‖rieszKernel 2 (position (Φ t 0 w) - position (Φ t 0 z))‖)) =
      fun w : Phase => ENNReal.ofReal (C / R) *
        ENNReal.ofReal ‖rieszKernel 2 (position (Φ t 0 w) - position (Φ t 0 z))‖ := by
    funext w
    rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ C / R)]
  have hchang : ∫⁻ w, ENNReal.ofReal
        ‖rieszKernel 2 (position (Φ t 0 w) - position (Φ t 0 z))‖ ∂(vlasovMeasure f 0)
      = ∫⁻ v, ENNReal.ofReal ‖rieszKernel 2 (v.1 - position (Φ t 0 z))‖
          ∂(vlasovMeasure f t) := by
    have hmp := hΦf.pushes_measure t ht
    have hg : Measurable (fun v : Phase =>
        ENNReal.ofReal ‖rieszKernel 2 (v.1 - position (Φ t 0 z))‖) :=
      ((RieszChaos.Proofs.pr_rieszKernel_measurable 2).comp
        (measurable_fst.sub measurable_const)).norm.ennreal_ofReal
    have hstep := hmp.lintegral_comp hg
    simpa only [position] using hstep
  have hCKb : ∫⁻ v, ENNReal.ofReal ‖rieszKernel 2 (v.1 - position (Φ t 0 z))‖
        ∂(vlasovMeasure f t) ≤ CK := by
    refine le_trans (lintegral_mono fun v => ?_) (hCK t ht (position (Φ t 0 z)))
    refine ENNReal.ofReal_le_ofReal ?_
    have hneg : v.1 - position (Φ t 0 z) = -(position (Φ t 0 z) - v.1) := by abel
    rw [hneg, rieszKernel_neg, norm_neg]
  calc ∫⁻ w, ENNReal.ofReal ‖kpDsecL (Kx := Kx) r z w‖ ∂(vlasovMeasure f 0)
      ≤ ∫⁻ w, ENNReal.ofReal
          (C / R * ‖rieszKernel 2 (position (Φ t 0 w) - position (Φ t 0 z))‖)
          ∂(vlasovMeasure f 0) :=
        lintegral_mono fun w => ENNReal.ofReal_le_ofReal (hpt w)
    _ = ENNReal.ofReal (C / R) * ∫⁻ w, ENNReal.ofReal
          ‖rieszKernel 2 (position (Φ t 0 w) - position (Φ t 0 z))‖
          ∂(vlasovMeasure f 0) := by
        rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (C / R) * ∫⁻ v, ENNReal.ofReal
          ‖rieszKernel 2 (v.1 - position (Φ t 0 z))‖ ∂(vlasovMeasure f t) := by
        rw [hchang]
    _ ≤ ENNReal.ofReal (C / R) * CK := by
        gcongr
    _ = ENNReal.ofReal (C / R) * ENNReal.ofReal CK.toReal := by
        rw [ENNReal.ofReal_toReal hCKtop.ne]
    _ = ENNReal.ofReal (C / R * CK.toReal) := by
        rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ C / R)]
    _ = ENNReal.ofReal (C * CK.toReal / R) := by
        congr 1
        ring

end RieszChaos.ProofsB.M6
