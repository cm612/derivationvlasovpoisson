module

public import RieszChaos.ProofsB.E3Grad.M5ShellMain
public import RieszChaos.ProofsB.TailLocalization
public import RieszChaos.ProofsB.SoftPositivity
public import RieszChaos.ProofsB.SoftVlasovFrameCore
public import Mathlib.MeasureTheory.Group.Integral
public import RieszChaos.ProofsB.E3.SchurAux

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

lemma visit_one_time_data (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ t ∈ softTimeInterval T0, ∀ a : ℝ, 0 < a →
      ∀ z0 : Phase,
        (vlasovMeasure f 0) {z : Phase | relDistance Φ t (z, z0) ≤ a} ≤
          ENNReal.ofReal (Cb * a ^ 3) := by
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hframe : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  obtain ⟨L, hL0, hTaylor⟩ := svb_trajectory_position_taylor hf hframe
  obtain ⟨Cb, Cc, Cr, hCb0, hCc0, hCr0, hCb, hCc, hCr⟩ :=
    SoftGrad.fixed_z_visit_bounds hf hframe L hL0 hTaylor
  refine ⟨Cb, hCb0, ?_⟩
  intro t ht a ha z0
  have h := hCb t ht a ha z0
  have hset : {z : Phase | relDistance Φ t (z, z0) ≤ a} =
      {z' : Phase | relDistance Φ t (z0, z') ≤ a} := by
    ext z
    simp only [Set.mem_setOf_eq, SoftGrad.relDistance_swap Φ t z z0]
  rwa [hset]

lemma dyadCutoffIndex_log_bound {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) :
    ((dyadCutoffIndex d hd0 : ℕ) : ℝ) ≤ 3 * (1 + Real.log (1 / d)) := by
  set J : ℕ := dyadCutoffIndex d hd0 with hJdef
  have hJle : dyadRadius J ≤ d := dyadCutoffIndex_le d hd0
  have hJge : d < 2 * dyadRadius J := dyadCutoffIndex_ge d hd0 hd1
  have hdy : dyadRadius J = ((2 : ℝ) ^ J)⁻¹ := by
    unfold dyadRadius
    rw [← inv_pow]
    norm_num
  have hpowpos : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
  have hd_lt : d < 2 / (2 : ℝ) ^ J := by
    have := hJge
    rw [hdy] at this
    field_simp [hpowpos.ne'] at this ⊢
    linarith
  have h2J : (2 : ℝ) ^ J < 2 / d := by
    rw [lt_div_iff₀ hd0]
    have := (lt_div_iff₀ hpowpos).mp hd_lt
    linarith
  have hlog : Real.log ((2 : ℝ) ^ J) < Real.log (2 / d) := by
    exact Real.log_lt_log (by positivity) h2J
  have hlogpow : Real.log ((2 : ℝ) ^ J) = (J : ℝ) * Real.log 2 := by
    rw [Real.log_pow]
  have hlogdiv : Real.log (2 / d) = Real.log 2 + Real.log (1 / d) := by
    rw [show (2 : ℝ) / d = 2 * (1 / d) by ring,
      Real.log_mul (by norm_num) (by positivity)]
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    have hneg : Real.log (1 / 2) = - Real.log 2 := by
      rw [one_div, Real.log_inv]
    linarith
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlogd0 : 0 ≤ Real.log (1 / d) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hd0]
    linarith
  have hlogineq : (J : ℝ) * Real.log 2 < Real.log 2 + Real.log (1 / d) := by
    simpa [hlogpow, hlogdiv] using hlog
  have hJlt : (J : ℝ) < 2 * (Real.log 2 + Real.log (1 / d)) := by
    nlinarith [hlogineq, hlog2_ge]
  nlinarith [hJlt, hlog2_le, hlogd0]

lemma measure_shell_le_visit (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ (a : ℝ), 0 < a →
      ∀ v ∈ softTimeInterval T0, ∀ z : Phase,
        (vlasovMeasure f 0) {w : Phase | (w, z) ∈ shellSet Φ a v} ≤
          ENNReal.ofReal (Cb * a ^ 3) := by
  obtain ⟨Cb, hCb0, hCb⟩ := visit_one_time_data hb hΦ
  refine ⟨Cb, hCb0, fun a ha v hv z => ?_⟩
  have hsub : {w : Phase | (w, z) ∈ shellSet Φ a v} ⊆
      {w : Phase | relDistance Φ v (w, z) ≤ a} := by
    intro w hw
    exact hw.2
  exact (measure_mono hsub).trans (hCb v hv a ha z)


set_option maxHeartbeats 790000 in
lemma regRaw_snd_fderiv_global_and_far_le (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ Cg Cf : ℝ, 0 ≤ Cg ∧ 0 ≤ Cf ∧
      (∀ d : ℝ, 0 < d → d < 1 → ∀ v ∈ softTimeInterval T0,
        ∀ z z' : Phase,
          ‖fderiv ℝ (fun w : Phase => regRawPulledBackKernel χ d f Φ v z' w) z‖ ≤
            Cg / d ^ 3) ∧
      (∀ d : ℝ, 0 < d → d < 1 → ∀ v ∈ softTimeInterval T0,
        ∀ z z' : Phase, 1 < relDistance Φ v (z, z') →
          ‖fderiv ℝ (fun w : Phase => regRawPulledBackKernel χ d f Φ v z' w) z‖ ≤ Cf) := by
  classical
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hframe : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  obtain ⟨B, hB0, hB⟩ := ecm1_score_bound hf
  obtain ⟨Mf, hMf0, hMf⟩ := ecm1_flow_fderiv_bound hf hframe hT0
  obtain ⟨D, hD0, hD⟩ := m4_regKernel_fderiv_bound_exp (χ := χ) hχ
  have hcalc : ∀ {d : ℝ}, 0 < d → ∀ v ∈ softTimeInterval T0,
      ∀ z z' : Phase, ∀ DK : ℝ, 0 ≤ DK →
        ‖fderiv ℝ (regularisedKernel 2 χ d)
          (position (Φ v 0 z') - position (Φ v 0 z))‖ ≤ DK →
        ‖fderiv ℝ (fun w : Phase => regRawPulledBackKernel χ d f Φ v z' w) z‖ ≤
          B * Mf * DK := by
    intro d hd0 v hv z z' DK hDK0 hKbd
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
        (-((ContinuousLinearMap.fst ℝ Pos Pos).comp Dflow)) z :=
      hpos_has.const_sub (position (Φ v 0 z'))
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
    simp only [hzero, inner_zero_left, add_zero]
    have hK'bd : ‖fderiv ℝ (regularisedKernel 2 χ d) y0
          ((-((ContinuousLinearMap.fst ℝ Pos Pos).comp Dflow)) h)‖ ≤
        DK * Mf * ‖h‖ := by
      have hnorm_apply : ‖(-((ContinuousLinearMap.fst ℝ Pos Pos).comp Dflow)) h‖ =
          ‖((ContinuousLinearMap.fst ℝ Pos Pos).comp Dflow) h‖ := norm_neg _
      have happ := (ContinuousLinearMap.le_opNorm (fderiv ℝ (regularisedKernel 2 χ d) y0)
        ((-((ContinuousLinearMap.fst ℝ Pos Pos).comp Dflow)) h)).trans
        (mul_le_mul_of_nonneg_right hKbd (norm_nonneg _))
      have hposbd := hDpos_apply h
      rw [hnorm_apply] at happ
      calc ‖fderiv ℝ (regularisedKernel 2 χ d) y0
            ((-((ContinuousLinearMap.fst ℝ Pos Pos).comp Dflow)) h)‖
          ≤ DK * ‖((ContinuousLinearMap.fst ℝ Pos Pos).comp Dflow) h‖ := happ
        _ ≤ DK * (Mf * ‖h‖) := by gcongr
        _ = DK * Mf * ‖h‖ := by ring
    have hψbd : ‖ψ0‖ ≤ B := hB v hv _
    calc ‖⟪ψ0, fderiv ℝ (regularisedKernel 2 χ d) y0
          ((-((ContinuousLinearMap.fst ℝ Pos Pos).comp Dflow)) h)⟫_ℝ‖
        ≤ ‖ψ0‖ * ‖fderiv ℝ (regularisedKernel 2 χ d) y0
            ((-((ContinuousLinearMap.fst ℝ Pos Pos).comp Dflow)) h)‖ :=
          norm_inner_le_norm _ _
      _ ≤ B * (DK * Mf * ‖h‖) := by gcongr
      _ = B * Mf * DK * ‖h‖ := by ring
  have hfarK : ∀ d : ℝ, 0 < d → d < 1 → ∀ y : Pos, 1 < ‖y‖ →
      ‖fderiv ℝ (regularisedKernel 2 χ d) y‖ ≤ max 2 (8 * D) := by
    intro d hd0 hd1 y hy
    have hy0 : y ≠ 0 := by
      intro h; rw [h, norm_zero] at hy; linarith
    by_cases hfar : 2 * d < ‖y‖
    · have hopen : {z : Pos | 2 * d < ‖z‖} ∈ 𝓝 y :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds hfar
      have hev : regularisedKernel 2 χ d =ᶠ[𝓝 y] rieszKernel 2 := by
        filter_upwards [hopen] with z hz
        exact rk_regKernel_eq_riesz_of_two_mul_le hχ hd0 hz.le
      rw [hev.fderiv_eq]
      have h1 : ‖fderiv ℝ (rieszKernel 2) y‖ ≤ 2 * ‖y‖ ^ (-3 : ℝ) := by
        have h := RieszChaos.Geometry.norm_fderiv_rieszKernel_le_of_one_le (α := 2)
          (by norm_num) hy0
        have hr : ‖y‖ ^ (-(1 + (2 : ℝ))) = ‖y‖ ^ (-3 : ℝ) := by norm_num
        rwa [hr] at h
      have hle_one : ‖y‖ ^ (-3 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hy.le (by norm_num)
      calc ‖fderiv ℝ (rieszKernel 2) y‖ ≤ 2 * ‖y‖ ^ (-3 : ℝ) := h1
        _ ≤ 2 * 1 := by gcongr
        _ ≤ max 2 (8 * D) := by
            have : (2 : ℝ) ≤ max 2 (8 * D) := le_max_left _ _
            linarith
    · have hdle : ‖y‖ ≤ 2 * d := le_of_not_gt hfar
      have hd_half : (1 : ℝ) / 2 < d := by linarith
      have hglobal := hD d hd0 y
      have hdinv : 1 / d ^ 3 ≤ 8 := by
        have hd3 : (1 : ℝ) / 8 < d ^ 3 := by
          have := pow_lt_pow_left₀ hd_half (by norm_num) (by norm_num : (3:ℕ) ≠ 0)
          norm_num at this ⊢
          linarith
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < d ^ 3)]
        nlinarith
      calc ‖fderiv ℝ (regularisedKernel 2 χ d) y‖ ≤ D / d ^ 3 := hglobal
        _ = D * (1 / d ^ 3) := by ring
        _ ≤ D * 8 := by gcongr
        _ = 8 * D := by ring
        _ ≤ max 2 (8 * D) := le_max_right _ _
  refine ⟨B * Mf * D, B * Mf * max 2 (8 * D), by positivity, by positivity, ?_, ?_⟩
  · intro d hd0 hd1 v hv z z'
    have h0 := hcalc hd0 v hv z z' (D / d ^ 3) (by positivity) (hD d hd0 _)
    calc ‖fderiv ℝ (fun w : Phase => regRawPulledBackKernel χ d f Φ v z' w) z‖
        ≤ B * Mf * (D / d ^ 3) := h0
      _ = B * Mf * D / d ^ 3 := by ring
  · intro d hd0 hd1 v hv z z' hdist
    have hdist' : 1 < ‖position (Φ v 0 z') - position (Φ v 0 z)‖ := by
      simpa [relDistance, relPosition, norm_sub_rev] using hdist
    refine hcalc hd0 v hv z z' (max 2 (8 * D)) (by positivity) ?_
    exact hfarK d hd0 hd1 _ hdist'
lemma secDeriv_regularisedPulledBack_eq (hb : ExactCoulombBase σ T0 χ f)
    (hΦ : IsSoftVlasovFrameOn T0 f Φ) {d : ℝ} (hd0 : 0 < d)
    {v : ℝ} (hv : v ∈ softTimeInterval T0) (w z : Phase) :
    secDeriv (fun w u => regularisedPulledBackKernel 2 χ d f Φ v w u) w z =
      fderiv ℝ (fun u : Phase => regRawPulledBackKernel χ d f Φ v w u) z := by
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hframe : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  have hsec : secDeriv (fun w u => regularisedPulledBackKernel 2 χ d f Φ v w u) w z =
      fderiv ℝ (fun u : Phase => regularisedPulledBackKernel 2 χ d f Φ v w u) z := by
    rw [secDeriv]
    exact (m2_snd_fderiv_eq_comp_inr hf hframe hT0 hχ hd0 hv w z).symm
  rw [hsec]
  set c : ℝ := regCentringPulledBackKernel χ d f Φ v w z with hcdef
  have hfun : (fun u : Phase => regRawPulledBackKernel χ d f Φ v w u) =
      fun u : Phase => regularisedPulledBackKernel 2 χ d f Φ v w u - c := by
    funext u
    have h := regularisedPulledBackKernel_eq_regRaw_add_regCentring
      (χ := χ) (f := f) (Φ := Φ) d v w u
    have hcent : regCentringPulledBackKernel χ d f Φ v w u =
        regCentringPulledBackKernel χ d f Φ v w z := rfl
    rw [hcent] at h
    dsimp only [c]
    linarith
  rw [hfun]
  exact (fderiv_sub_const (𝕜 := ℝ)
    (f := fun u : Phase => regularisedPulledBackKernel 2 χ d f Φ v w u) c).symm

end RieszChaos.ProofsB.E3
