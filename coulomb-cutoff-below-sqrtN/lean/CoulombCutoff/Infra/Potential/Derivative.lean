module

public import CoulombCutoff.Infra.Potential.SupBound
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import CoulombCutoff.Setting.CutoffKernel
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Derivatives of `K ∗ ρ` moved onto `ρ`

Infrastructure I3, node A.I3.4 (PLAN §3). Realises "derivatives of `K ∗ ρ` fall on `ρ`":
`∇(K ∗ ρ) = K ∗ ∇ρ` (rev4 L279-295; R4.2.3 centring by integration by parts).
Lean form: for `ρ ∈ C¹`, with `ρ` and `∇ρ` bounded and integrable (`ρ` not compactly supported),
`K ∗ ρ` is differentiable and `fderiv (K∗ρ) x v = ∫ (∂_v ρ)(y) K(x - y) dy`.

Main declarations: `differentiableAt_kernelConv`, `fderiv_kernelConv_apply`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Metric

/-- smooth cutoff, equal to `1` on `B₁` and supported in `B₂`. -/
noncomputable def kcut : ContDiffBump (0 : Pos) := ⟨1, 2, one_pos, one_lt_two⟩

/-- near part of the kernel. -/
noncomputable def kNear (ω : ℝ) (z : Pos) : Pos := kcut z • coulombKernel ω z
/-- far part of the kernel. -/
noncomputable def kFar (ω : ℝ) (z : Pos) : Pos := (1 - kcut z) • coulombKernel ω z

/-- The two parts of the kernel add up to `K`. -/
lemma kNear_add_kFar (ω : ℝ) (z : Pos) : kNear ω z + kFar ω z = coulombKernel ω z := by
  simp [kNear, kFar, ← add_smul]

/-- `K` is smooth away from the origin. -/
lemma contDiffAt_coulombKernel (ω : ℝ) {z : Pos} (hz : z ≠ 0) :
    ContDiffAt ℝ 1 (coulombKernel ω) z := by
  unfold coulombKernel
  have h1 : ContDiffAt ℝ 1 (fun z : Pos => ‖z‖) z := contDiffAt_norm ℝ hz
  have h2 : ContDiffAt ℝ 1 (fun z : Pos => (‖z‖ ^ 3)⁻¹) z :=
    (h1.pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr hz))
  exact (contDiffAt_const.mul h2).smul contDiffAt_id

/-- The far part of the kernel is `C¹` (it vanishes near `0`). -/
lemma contDiff_kFar (ω : ℝ) : ContDiff ℝ 1 (kFar ω) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have : kFar ω =ᶠ[nhds 0] fun _ => 0 := by
      filter_upwards [kcut.eventuallyEq_one] with y hy
      simp [kFar, hy]
    exact (contDiffAt_const).congr_of_eventuallyEq this
  · exact (contDiffAt_const.sub kcut.contDiffAt).smul (contDiffAt_coulombKernel ω hz)

/-- The far part equals `K` outside `B₂`. -/
lemma kFar_eq_of_two_le (ω : ℝ) {z : Pos} (hz : 2 ≤ ‖z‖) :
    kFar ω z = coulombKernel ω z := by
  have : kcut z = 0 := kcut.zero_of_le_dist (by simpa [kcut] using hz)
  simp [kFar, this]

/-- The derivative of the far part is bounded (Lipschitz outside `B₂`, compactness inside). -/
lemma exists_bound_fderiv_kFar (ω : ℝ) : ∃ M : ℝ, ∀ z, ‖fderiv ℝ (kFar ω) z‖ ≤ M := by
  obtain ⟨C₀, hC⟩ := maxCutoffKernel_isCutoffKernel
  have hK1 := hC 1 (by simp) 1 one_pos
  set G : Pos → Pos := fun z => ω • maxCutoffKernel 1 1 z with hG
  have hGl : LipschitzWith (Real.toNNReal (|ω| * (C₀ * (1 ^ 3)⁻¹))) G := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal', hG]
    simp only
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hK1.lipschitz x y) (abs_nonneg _)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hbig : ∀ z : Pos, 2 < ‖z‖ → ‖fderiv ℝ (kFar ω) z‖ ≤ Real.toNNReal (|ω| * (C₀ * (1 ^ 3)⁻¹)) := by
    intro z hz
    have : kFar ω =ᶠ[nhds z] G := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (show z ∈ {y : Pos | 2 < ‖y‖} from hz)] with y hy
      have hy' : (2:ℝ) < ‖y‖ := hy
      rw [kFar_eq_of_two_le ω hy'.le]
      have := hK1.eq_outside y (by linarith)
      simp only [hG, this]
      simp [coulombKernel, mul_smul]
    rw [this.fderiv_eq]
    exact norm_fderiv_le_of_lipschitz ℝ hGl
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : Pos) 2).exists_bound_of_continuousOn
    ((contDiff_kFar ω).continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max M₁ (Real.toNNReal (|ω| * (C₀ * (1 ^ 3)⁻¹))), fun z => ?_⟩
  by_cases hz : 2 < ‖z‖
  · exact (hbig z hz).trans (le_max_right _ _)
  · exact (hM₁ z (by simpa using not_lt.mp hz)).trans (le_max_left _ _)


/-- `K` is measurable. -/
lemma measurable_coulombKernel (ω : ℝ) : Measurable (coulombKernel ω) := by
  unfold coulombKernel
  exact ((measurable_norm.pow_const 3).inv.const_mul ω).smul measurable_id

/-- Measurability of the near part. -/
lemma measurable_kNear (ω : ℝ) : Measurable (kNear ω) :=
  (kcut.continuous.measurable).smul (measurable_coulombKernel ω)

/-- Measurability of the far part. -/
lemma measurable_kFar (ω : ℝ) : Measurable (kFar ω) :=
  ((measurable_const.sub kcut.continuous.measurable)).smul (measurable_coulombKernel ω)

/-- The near part of the kernel is integrable. -/
lemma integrable_kNear (ω : ℝ) : Integrable (kNear ω) := by
  have hn : IntegrableOn (fun z => ‖coulombKernel ω z‖) (ball (0 : Pos) 2) :=
    (integrableOn_coulombKernel_ball ω (r := 2) two_pos).norm
  have h := (integrable_indicator_iff (measurableSet_ball (x := (0 : Pos)) (ε := 2))).mpr hn
  refine h.mono' (measurable_kNear ω).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : ‖z‖ < 2
  · have hz' : z ∈ ball (0 : Pos) 2 := by simpa using hz
    rw [Set.indicator_of_mem hz', kNear, norm_smul, Real.norm_eq_abs, abs_of_nonneg kcut.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) kcut.le_one
  · have : kcut z = 0 := kcut.zero_of_le_dist (by simpa [kcut] using not_lt.mp hz)
    simp only [kNear, this, zero_smul, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _

/-- The far part of the kernel is bounded by `|ω|`. -/
lemma norm_kFar_le (ω : ℝ) (z : Pos) : ‖kFar ω z‖ ≤ |ω| := by
  by_cases hz : ‖z‖ < 1
  · have : kcut z = 1 := kcut.one_of_mem_closedBall (by simpa [kcut] using hz.le)
    simp [kFar, this]
  · have h1 : 1 ≤ ‖z‖ := not_lt.mp hz
    rw [kFar, norm_smul, Real.norm_eq_abs, norm_coulombKernel_eq]
    have : ‖z‖ ^ (-(2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
    have h2 : |1 - kcut z| ≤ 1 := by
      rw [abs_of_nonneg (by linarith [kcut.le_one (x := z)])]
      linarith [kcut.nonneg (x := z)]
    calc |1 - kcut z| * (|ω| * ‖z‖ ^ (-(2 : ℝ))) ≤ 1 * (|ω| * 1) :=
          mul_le_mul h2 (mul_le_mul_of_nonneg_left this (abs_nonneg _)) (by positivity) zero_le_one
      _ = |ω| := by ring

/-- Integrability of `y ↦ ρ y K_near(x - y)`. -/
lemma integrable_conv_kNear (ω : ℝ) {ρ : Pos → ℝ} {R : ℝ} (hint : Integrable ρ)
    (hR : ∀ x, |ρ x| ≤ R) (x : Pos) : Integrable (fun y => ρ y • kNear ω (x - y)) :=
  Integrable.bdd_smul (f := fun y => kNear ω (x - y)) (φ := ρ)
    ((integrable_kNear ω).comp_sub_left x) R hint.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hR y)

/-- Integrability of `y ↦ ρ y K_far(x - y)`. -/
lemma integrable_conv_kFar (ω : ℝ) {ρ : Pos → ℝ} (hint : Integrable ρ) (x : Pos) :
    Integrable (fun y => ρ y • kFar ω (x - y)) :=
  Integrable.smul_bdd (f := fun y => kFar ω (x - y)) hint |ω|
    ((measurable_kFar ω).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => norm_kFar_le ω _)


/-- Differentiation under the integral for the near part (derivative falls on `ρ`). -/
lemma hasFDerivAt_conv_kNear (ω : ℝ) {ρ : Pos → ℝ} {R R₁ : ℝ} (hρ : ContDiff ℝ 1 ρ)
    (hR : ∀ x, |ρ x| ≤ R) (hR₁ : ∀ x, ‖fderiv ℝ ρ x‖ ≤ R₁) (x : Pos) :
    ∃ L : Pos →L[ℝ] Pos, HasFDerivAt (fun x => ∫ y, ρ y • kNear ω (x - y)) L x ∧
      ∀ v, L v = ∫ y, (fderiv ℝ ρ y v) • kNear ω (x - y) := by
  have hdiff : Differentiable ℝ ρ := hρ.differentiable one_ne_zero
  have hcont' : Continuous (fderiv ℝ ρ) := hρ.continuous_fderiv one_ne_zero
  have hfun : (fun x : Pos => ∫ y, ρ y • kNear ω (x - y)) = fun x => ∫ z, ρ (x - z) • kNear ω z := by
    funext x
    rw [← integral_sub_left_eq_self (fun z => ρ (x - z) • kNear ω z) volume x]
    simp
  let F : Pos → Pos → Pos := fun x z => ρ (x - z) • kNear ω z
  let F' : Pos → Pos → Pos →L[ℝ] Pos := fun x z => (fderiv ℝ ρ (x - z)).smulRight (kNear ω z)
  have hF'meas : ∀ x, AEStronglyMeasurable (F' x) volume := fun x => by
    have := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Pos Pos).continuous₂.comp_aestronglyMeasurable₂
      ((hcont'.comp ((continuous_const (y := x)).sub continuous_id)).aestronglyMeasurable (μ := volume))
      (measurable_kNear ω).aestronglyMeasurable
    exact this
  have hbound : ∀ x z, ‖F' x z‖ ≤ R₁ * ‖kNear ω z‖ := fun x z => by
    refine (ContinuousLinearMap.norm_smulRight_apply _ _).le.trans ?_
    exact mul_le_mul_of_nonneg_right (hR₁ _) (norm_nonneg _)
  have hboundint : Integrable (fun z => R₁ * ‖kNear ω z‖) := (integrable_kNear ω).norm.const_mul R₁
  have hF'int : ∀ x, Integrable (F' x) := fun x =>
    hboundint.mono' (hF'meas x) (Filter.Eventually.of_forall (hbound x))
  have hFmeas : ∀ x, AEStronglyMeasurable (F x) volume := fun x =>
    ((hρ.continuous.comp ((continuous_const (y := x)).sub continuous_id)).aestronglyMeasurable).smul
      (measurable_kNear ω).aestronglyMeasurable
  have hFint : Integrable (F x) :=
    Integrable.bdd_smul (f := kNear ω) (φ := fun z => ρ (x - z)) (integrable_kNear ω) R
      (hρ.continuous.comp ((continuous_const (y := x)).sub continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hR _)
  have hD := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (F := F) (F' := F')
    (bound := fun z => R₁ * ‖kNear ω z‖) (x₀ := x) (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall hFmeas) hFint (hF'meas x)
    (Filter.Eventually.of_forall fun z x' _ => hbound x' z) hboundint
    (Filter.Eventually.of_forall fun z x' _ => by
      have h1 : HasFDerivAt (fun x' : Pos => x' - z) (ContinuousLinearMap.id ℝ Pos) x' :=
        (hasFDerivAt_id x').sub_const z
      have h2 := (hdiff (x' - z)).hasFDerivAt.comp x' h1
      have h3 := h2.smul_const (kNear ω z)
      simpa [F] using h3)
  refine ⟨∫ z, F' x z, ?_, fun v => ?_⟩
  · rw [hfun]; exact hD
  · rw [ContinuousLinearMap.integral_apply (hF'int x) v]
    rw [← integral_sub_left_eq_self (fun z => (fderiv ℝ ρ (x - z)).smulRight (kNear ω z) v) volume x]
    simp


/-- Directional derivatives of an integrable `∇ρ` are integrable. -/
lemma integrable_fderiv_apply {ρ : Pos → ℝ} (hint' : Integrable (fun y => fderiv ℝ ρ y)) (v : Pos) :
    Integrable (fun y => fderiv ℝ ρ y v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hint'

/-- The far part: differentiate the smooth kernel, then integrate by parts onto `ρ`. -/
lemma hasFDerivAt_conv_kFar (ω : ℝ) {ρ : Pos → ℝ} (hρ : ContDiff ℝ 1 ρ)
    (hint : Integrable ρ) (hint' : Integrable (fun y => fderiv ℝ ρ y)) (x : Pos) :
    ∃ L : Pos →L[ℝ] Pos, HasFDerivAt (fun x => ∫ y, ρ y • kFar ω (x - y)) L x ∧
      ∀ v, L v = ∫ y, (fderiv ℝ ρ y v) • kFar ω (x - y) := by
  obtain ⟨M, hM⟩ := exists_bound_fderiv_kFar ω
  have hKd : Differentiable ℝ (kFar ω) := (contDiff_kFar ω).differentiable one_ne_zero
  have hKc : Continuous (fderiv ℝ (kFar ω)) := (contDiff_kFar ω).continuous_fderiv one_ne_zero
  let F : Pos → Pos → Pos := fun x y => ρ y • kFar ω (x - y)
  let F' : Pos → Pos → Pos →L[ℝ] Pos := fun x y => ρ y • fderiv ℝ (kFar ω) (x - y)
  have hF'meas : ∀ x, AEStronglyMeasurable (F' x) volume := fun x =>
    hint.aestronglyMeasurable.smul
      (hKc.comp ((continuous_const (y := x)).sub continuous_id)).aestronglyMeasurable
  have hbound : ∀ x y, ‖F' x y‖ ≤ ‖ρ y‖ * M := fun x y => by
    simp only [F']
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  have hboundint : Integrable (fun y => ‖ρ y‖ * M) := hint.norm.mul_const M
  have hFmeas : ∀ x, AEStronglyMeasurable (F x) volume := fun x =>
    hint.aestronglyMeasurable.smul
      ((contDiff_kFar ω).continuous.comp ((continuous_const (y := x)).sub continuous_id)).aestronglyMeasurable
  have hF'int : ∀ x, Integrable (F' x) := fun x =>
    hboundint.mono' (hF'meas x) (Filter.Eventually.of_forall (hbound x))
  have hD := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (F := F) (F' := F')
    (bound := fun y => ‖ρ y‖ * M) (x₀ := x) (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall hFmeas) (integrable_conv_kFar ω hint x) (hF'meas x)
    (Filter.Eventually.of_forall fun z x' _ => hbound x' z) hboundint
    (Filter.Eventually.of_forall fun y x' _ => by
      have h1 : HasFDerivAt (fun x' : Pos => x' - y) (ContinuousLinearMap.id ℝ Pos) x' :=
        (hasFDerivAt_id x').sub_const y
      have h2 := (hKd (x' - y)).hasFDerivAt.comp x' h1
      have h3 := h2.const_smul (ρ y)
      exact h3)
  refine ⟨∫ y, F' x y, hD, fun v => ?_⟩
  rw [ContinuousLinearMap.integral_apply (hF'int x) v]
  -- integration by parts
  let g : Pos → Pos := fun y => kFar ω (x - y)
  let g' : Pos → Pos →L[ℝ] Pos := fun y => (fderiv ℝ (kFar ω) (x - y)).comp (-ContinuousLinearMap.id ℝ Pos)
  have hg : ∀ y, HasFDerivAt g (g' y) y := fun y =>
    (hKd (x - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub x)
  have hgv : ∀ y, g' y v = -(fderiv ℝ (kFar ω) (x - y) v) := fun y => by simp [g']
  have hbv : ∀ y, ‖g' y v‖ ≤ M * ‖v‖ := fun y => by
    rw [hgv, norm_neg]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
  have hgvc : Continuous (fun y => g' y v) := by
    have : (fun y => g' y v) = fun y => -(fderiv ℝ (kFar ω) (x - y) v) := funext hgv
    rw [this]
    exact ((hKc.comp ((continuous_const (y := x)).sub continuous_id)).clm_apply continuous_const).neg
  have hIBP := integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (f := ρ) (f' := fun y => fderiv ℝ ρ y) (g := g) (g' := g') (v := v)
    (B := ContinuousLinearMap.lsmul ℝ ℝ)
    (by
      have : Integrable (fun y => fderiv ℝ ρ y v • g y) :=
        Integrable.smul_bdd (f := g) (integrable_fderiv_apply hint' v) |ω|
          ((contDiff_kFar ω).continuous.comp ((continuous_const (y := x)).sub continuous_id)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun _ => norm_kFar_le ω _)
      simpa using this)
    (by
      have : Integrable (fun y => ρ y • g' y v) :=
        Integrable.smul_bdd (f := fun y => g' y v) hint (M * ‖v‖)
          hgvc.aestronglyMeasurable
          (Filter.Eventually.of_forall hbv)
      simpa using this)
    (by simpa using integrable_conv_kFar ω hint x)
    (fun y _ => (hρ.differentiable one_ne_zero y).hasFDerivAt)
    (fun y _ => hg y)
  simp only [ContinuousLinearMap.lsmul_apply] at hIBP
  have e : ∀ y, F' x y v = -(ρ y • g' y v) := fun y => by
    simp [F', hgv, smul_neg]
  simp_rw [e]
  rw [integral_neg, hIBP, neg_neg]


/-- A.I3.4 (assembled): `K ∗ ρ` has the derivative `v ↦ ∫ (∇ρ(y) v) K(x - y) dy` at `x`. -/
theorem hasFDerivAt_kernelConv (ω : ℝ) {ρ : Pos → ℝ} {R R₁ : ℝ} (hρ : ContDiff ℝ 1 ρ)
    (hint : Integrable ρ) (hint' : Integrable (fun y => fderiv ℝ ρ y))
    (hR : ∀ x, |ρ x| ≤ R) (hR₁ : ∀ x, ‖fderiv ℝ ρ x‖ ≤ R₁) (x : Pos) :
    ∃ L : Pos →L[ℝ] Pos, HasFDerivAt (kernelConv ω ρ) L x ∧
      ∀ v, L v = ∫ y, (fderiv ℝ ρ y v) • coulombKernel ω (x - y) := by
  obtain ⟨L₁, h₁, e₁⟩ := hasFDerivAt_conv_kNear ω hρ hR hR₁ x
  obtain ⟨L₂, h₂, e₂⟩ := hasFDerivAt_conv_kFar ω hρ hint hint' x
  have hfun : kernelConv ω ρ = fun x => (∫ y, ρ y • kNear ω (x - y)) + ∫ y, ρ y • kFar ω (x - y) := by
    funext x
    rw [← integral_add (integrable_conv_kNear ω hint hR x) (integrable_conv_kFar ω hint x)]
    unfold kernelConv
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [← smul_add, kNear_add_kFar]
  refine ⟨L₁ + L₂, ?_, fun v => ?_⟩
  · rw [hfun]; exact h₁.add h₂
  · rw [show (L₁ + L₂) v = L₁ v + L₂ v from rfl, e₁, e₂, ← integral_add]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only
      rw [← smul_add, kNear_add_kFar]
    · exact Integrable.bdd_smul (f := fun y => kNear ω (x - y)) (φ := fun y => fderiv ℝ ρ y v)
        ((integrable_kNear ω).comp_sub_left x) (R₁ * ‖v‖)
        (integrable_fderiv_apply hint' v).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y =>
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hR₁ y) (norm_nonneg _)))
    · exact Integrable.smul_bdd (f := fun y => kFar ω (x - y)) (integrable_fderiv_apply hint' v) |ω|
        ((measurable_kFar ω).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun _ => norm_kFar_le ω _)

/-- A.I3.4: `K ∗ ρ` is differentiable for `ρ ∈ C¹` with `ρ, ∇ρ` bounded and integrable. -/
theorem differentiableAt_kernelConv (ω : ℝ) {ρ : Pos → ℝ} {R R₁ : ℝ} (hρ : ContDiff ℝ 1 ρ)
    (hint : Integrable ρ) (hint' : Integrable (fun y => fderiv ℝ ρ y))
    (hR : ∀ x, |ρ x| ≤ R) (hR₁ : ∀ x, ‖fderiv ℝ ρ x‖ ≤ R₁) (x : Pos) :
    DifferentiableAt ℝ (kernelConv ω ρ) x := by
  obtain ⟨L, hL, -⟩ := hasFDerivAt_kernelConv ω hρ hint hint' hR hR₁ x
  exact hL.differentiableAt

/-- A.I3.4 (I3, derivatives onto `ρ`): `∇(K∗ρ)(x) v = ∫ (∇ρ(y) v) K(x - y) dy`, i.e.
`∇(K∗ρ) = K ∗ ∇ρ`. -/
theorem fderiv_kernelConv_apply (ω : ℝ) {ρ : Pos → ℝ} {R R₁ : ℝ} (hρ : ContDiff ℝ 1 ρ)
    (hint : Integrable ρ) (hint' : Integrable (fun y => fderiv ℝ ρ y))
    (hR : ∀ x, |ρ x| ≤ R) (hR₁ : ∀ x, ‖fderiv ℝ ρ x‖ ≤ R₁) (x v : Pos) :
    fderiv ℝ (kernelConv ω ρ) x v = ∫ y, (fderiv ℝ ρ y v) • coulombKernel ω (x - y) := by
  obtain ⟨L, hL, e⟩ := hasFDerivAt_kernelConv ω hρ hint hint' hR hR₁ x
  rw [hL.fderiv, e]

end CoulombCutoff
