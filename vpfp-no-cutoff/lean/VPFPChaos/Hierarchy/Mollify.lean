module

public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Group E2 (part 1): smooth mollifiers on a finite-dimensional space

For a finite-dimensional real normed space `E` with its Haar (Lebesgue) measure, the normalised bump
`mollifier δ` of radius `δ > 0` is smooth, nonnegative, supported in the closed ball of radius `δ`,
has integral one, and satisfies the scaling identity `mollifier δ x = δ^{-d} mollifier 1 (δ⁻¹ • x)`
with `d = dim E`.

Main declarations: `bumpAt`, `mollifier`, `mollifier_scale`, `mollifier_hasCompactSupport`.
-/

@[expose] public section

namespace VPFPChaos.Hierarchy

open MeasureTheory Filter Topology Metric Set

section mollifier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- The bump function of radius `δ` centred at `0`: inner radius `δ/2`, outer radius `δ`. -/
noncomputable def bumpAt (δ : ℝ) (hδ : 0 < δ) : ContDiffBump (0 : E) where
  rIn := δ / 2
  rOut := δ
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

/-- The normalised bump (mollifier) of radius `δ`: nonnegative, smooth, integral one. -/
noncomputable def mollifier (δ : ℝ) (hδ : 0 < δ) : E → ℝ :=
  (bumpAt (E := E) δ hδ).normed volume

/-- The mollifier is nonnegative. -/
theorem mollifier_nonneg (δ : ℝ) (hδ : 0 < δ) (x : E) : 0 ≤ mollifier (E := E) δ hδ x :=
  (bumpAt (E := E) δ hδ).nonneg_normed x

/-- The mollifier is smooth. -/
theorem mollifier_contDiff (n : ℕ∞) (δ : ℝ) (hδ : 0 < δ) : ContDiff ℝ n (mollifier (E := E) δ hδ) :=
  (bumpAt (E := E) δ hδ).contDiff_normed

/-- The mollifier has integral one. -/
theorem mollifier_integral (δ : ℝ) (hδ : 0 < δ) :
    ∫ x, mollifier (E := E) δ hδ x = 1 :=
  (bumpAt (E := E) δ hδ).integral_normed

/-- The mollifier vanishes outside the closed ball of radius `δ`. -/
theorem mollifier_eq_zero (δ : ℝ) (hδ : 0 < δ) {x : E} (hx : δ ≤ ‖x‖) :
    mollifier (E := E) δ hδ x = 0 := by
  by_contra h
  have hmem : x ∈ Function.support (mollifier (E := E) δ hδ) := h
  rw [mollifier, (bumpAt (E := E) δ hδ).support_normed_eq] at hmem
  have h2 : ‖x‖ < (bumpAt (E := E) δ hδ).rOut := by
    simpa [Metric.mem_ball, dist_zero_right] using hmem
  have h3 : (bumpAt (E := E) δ hδ).rOut = δ := rfl
  linarith

/-- The mollifier has compact support. -/
theorem mollifier_hasCompactSupport (δ : ℝ) (hδ : 0 < δ) :
    HasCompactSupport (mollifier (E := E) δ hδ) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E) δ) fun x hx => by
    apply mollifier_eq_zero δ hδ
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hx.le

/-- Pointwise description of the unnormalised bump of radius `δ` through the unit one. -/
theorem bumpAt_apply (δ : ℝ) (hδ : 0 < δ) (x : E) :
    (bumpAt (E := E) δ hδ) x = (bumpAt (E := E) 1 one_pos) (δ⁻¹ • x) := by
  rw [ContDiffBump.apply, ContDiffBump.apply]
  have h1 : (bumpAt (E := E) δ hδ).rOut / (bumpAt (E := E) δ hδ).rIn
      = (bumpAt (E := E) 1 one_pos).rOut / (bumpAt (E := E) 1 one_pos).rIn := by
    simp only [bumpAt]
    field_simp
  have h2 : (bumpAt (E := E) δ hδ).rIn⁻¹ • (x - (0 : E))
      = (bumpAt (E := E) 1 one_pos).rIn⁻¹ • (δ⁻¹ • (x - (0 : E))) := by
    simp only [bumpAt]
    rw [smul_smul]
    congr 1
    field_simp
  rw [h1, h2]
  simp

/-- Scaling identity for the normalised mollifier. -/
theorem mollifier_scale (δ : ℝ) (hδ : 0 < δ) (x : E) :
    mollifier (E := E) δ hδ x
      = (δ ^ Module.finrank ℝ E)⁻¹ * mollifier (E := E) 1 one_pos (δ⁻¹ • x) := by
  have hint : ∫ y, (bumpAt (E := E) δ hδ) y = δ ^ Module.finrank ℝ E
      * ∫ y, (bumpAt (E := E) 1 one_pos) y := by
    have h := Measure.integral_comp_smul (μ := (volume : Measure E))
      (fun y => (bumpAt (E := E) 1 one_pos) y) δ⁻¹
    have hc : |((δ⁻¹) ^ Module.finrank ℝ E)⁻¹| = δ ^ Module.finrank ℝ E := by
      rw [abs_of_nonneg (by positivity), inv_pow, inv_inv]
    simp only [bumpAt_apply δ hδ]
    rw [h, smul_eq_mul, hc]
  unfold mollifier
  rw [ContDiffBump.normed_def, ContDiffBump.normed_def, hint, bumpAt_apply δ hδ x]
  have hI : (∫ y, (bumpAt (E := E) 1 one_pos) y) ≠ 0 := (bumpAt (E := E) 1 one_pos).integral_pos.ne'
  have hd : δ ^ Module.finrank ℝ E ≠ 0 := by positivity
  field_simp

/-- Derivative of the mollifier at scale `δ`, bounded by the unit one at the rescaled point. -/
theorem norm_fderiv_mollifier_le (δ : ℝ) (hδ : 0 < δ) (w : E) :
    ‖fderiv ℝ (mollifier (E := E) δ hδ) w‖
      ≤ (δ ^ Module.finrank ℝ E)⁻¹ * (δ⁻¹ * ‖fderiv ℝ (mollifier (E := E) 1 one_pos) (δ⁻¹ • w)‖) := by
  have hfun : mollifier (E := E) δ hδ = fun x => (δ ^ Module.finrank ℝ E)⁻¹ * mollifier (E := E) 1 one_pos (δ⁻¹ • x) :=
    funext (mollifier_scale δ hδ)
  have hρ : HasFDerivAt (mollifier (E := E) 1 one_pos) (fderiv ℝ (mollifier (E := E) 1 one_pos) (δ⁻¹ • w)) (δ⁻¹ • w) :=
    ((mollifier_contDiff (E := E) 1 1 one_pos).differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have hlin : HasFDerivAt (fun x : E => δ⁻¹ • x) (δ⁻¹ • ContinuousLinearMap.id ℝ E) w :=
    (hasFDerivAt_id w).const_smul δ⁻¹
  have hcomp := hρ.comp w hlin
  have hmul : HasFDerivAt (fun x : E => (δ ^ Module.finrank ℝ E)⁻¹ * mollifier (E := E) 1 one_pos (δ⁻¹ • x))
      ((δ ^ Module.finrank ℝ E)⁻¹ • ((fderiv ℝ (mollifier (E := E) 1 one_pos) (δ⁻¹ • w)).comp
        (δ⁻¹ • ContinuousLinearMap.id ℝ E))) w :=
    hcomp.const_mul _
  rw [hfun, hmul.fderiv, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h2 : ‖δ⁻¹ • ContinuousLinearMap.id ℝ E‖ ≤ δ⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ)]
    exact mul_le_of_le_one_right (inv_nonneg.2 hδ.le) ContinuousLinearMap.norm_id_le
  exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _) |>.trans (by rw [mul_comm])

/-- The unit mollifier has a bounded derivative. -/
theorem exists_bound_fderiv_mollifier_one :
    ∃ K : ℝ, ∀ u : E, ‖fderiv ℝ (mollifier (E := E) 1 one_pos) u‖ ≤ K := by
  have hc : Continuous (fderiv ℝ (mollifier (E := E) 1 one_pos)) :=
    (mollifier_contDiff (E := E) ⊤ 1 one_pos).continuous_fderiv (by simp)
  have hs : HasCompactSupport (fderiv ℝ (mollifier (E := E) 1 one_pos)) :=
    (mollifier_hasCompactSupport (E := E) 1 one_pos).fderiv ℝ
  exact hc.bounded_above_of_compact_support hs

/-- The weighted first moment of the derivative of the mollifier is bounded uniformly in the scale:
`∫ ‖w‖ ‖Dρ_δ(w)‖ dw ≤ ∫ ‖u‖ ‖Dρ_1(u)‖ du`. -/
theorem integral_weight_fderiv_mollifier_le (δ : ℝ) (hδ : 0 < δ) :
    ∫ w : E, ‖w‖ * ‖fderiv ℝ (mollifier (E := E) δ hδ) w‖
      ≤ ∫ u : E, ‖u‖ * ‖fderiv ℝ (mollifier (E := E) 1 one_pos) u‖ := by
  set f : E → ℝ := fun v => ‖v‖ * ‖fderiv ℝ (mollifier (E := E) 1 one_pos) v‖ with hfdef
  have hfc : Continuous f := by
    have := (mollifier_contDiff (E := E) ⊤ 1 one_pos).continuous_fderiv (by simp)
    exact (continuous_norm).mul (this.norm)
  have hfs : HasCompactSupport f := by
    have hs : HasCompactSupport (fderiv ℝ (mollifier (E := E) 1 one_pos)) :=
      (mollifier_hasCompactSupport (E := E) 1 one_pos).fderiv ℝ
    exact hs.norm.mul_left
  have hfi : Integrable f := hfc.integrable_of_hasCompactSupport hfs
  have hHi : Integrable (fun w : E => (δ ^ Module.finrank ℝ E)⁻¹ * f (δ⁻¹ • w)) := by
    exact (hfi.comp_smul (inv_ne_zero hδ.ne')).const_mul _
  have hpt : ∀ w : E, ‖w‖ * ‖fderiv ℝ (mollifier (E := E) δ hδ) w‖
      ≤ (δ ^ Module.finrank ℝ E)⁻¹ * f (δ⁻¹ • w) := by
    intro w
    have h1 := norm_fderiv_mollifier_le δ hδ w
    have h2 : f (δ⁻¹ • w) = δ⁻¹ * ‖w‖ * ‖fderiv ℝ (mollifier (E := E) 1 one_pos) (δ⁻¹ • w)‖ := by
      rw [hfdef]
      simp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ)]
    rw [h2]
    calc ‖w‖ * ‖fderiv ℝ (mollifier (E := E) δ hδ) w‖
        ≤ ‖w‖ * ((δ ^ Module.finrank ℝ E)⁻¹ * (δ⁻¹ * ‖fderiv ℝ (mollifier (E := E) 1 one_pos) (δ⁻¹ • w)‖)) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = (δ ^ Module.finrank ℝ E)⁻¹ * (δ⁻¹ * ‖w‖ * ‖fderiv ℝ (mollifier (E := E) 1 one_pos) (δ⁻¹ • w)‖) := by
          ring
  have hnn : ∀ w : E, 0 ≤ ‖w‖ * ‖fderiv ℝ (mollifier (E := E) δ hδ) w‖ :=
    fun w => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hmono := integral_mono_of_nonneg (Eventually.of_forall hnn) hHi (Eventually.of_forall hpt)
  refine hmono.trans (le_of_eq ?_)
  have hsc := Measure.integral_comp_smul (μ := (volume : Measure E)) f δ⁻¹
  rw [integral_const_mul, hsc]
  have hc : |(δ⁻¹ ^ Module.finrank ℝ E)⁻¹| = δ ^ Module.finrank ℝ E := by
    rw [abs_of_nonneg (by positivity), inv_pow, inv_inv]
  rw [hc, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- The weighted derivative `w ↦ ‖w‖ ‖Dρ_δ(w)‖` of the mollifier is continuous with compact support. -/
theorem integrable_weight_fderiv_mollifier (δ : ℝ) (hδ : 0 < δ) :
    Integrable (fun w : E => ‖w‖ * ‖fderiv ℝ (mollifier (E := E) δ hδ) w‖) := by
  have hc : Continuous (fun w : E => ‖w‖ * ‖fderiv ℝ (mollifier (E := E) δ hδ) w‖) :=
    continuous_norm.mul (((mollifier_contDiff (E := E) ⊤ δ hδ).continuous_fderiv (by simp)).norm)
  have hs : HasCompactSupport (fun w : E => ‖w‖ * ‖fderiv ℝ (mollifier (E := E) δ hδ) w‖) :=
    (mollifier_hasCompactSupport (E := E) δ hδ).fderiv ℝ |>.norm.mul_left
  exact hc.integrable_of_hasCompactSupport hs

/-- The commutator kernel of the mollifier at scale `δ`: `∫ g(y) Dρ_δ(z - y)[T y - T z] dy`. -/
noncomputable def commK (δ : ℝ) (hδ : 0 < δ) (T : E → E) (g : E → ℝ) (z : E) : ℝ :=
  ∫ y, g y * fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T y - T z)

/-- **DiPerna–Lions commutator, uniform `L¹` bound.** If `T` is `L`-Lipschitz and `g ∈ L¹`, then
`‖commK δ T g‖_{L¹} ≤ L C₁ ‖g‖_{L¹}` with `C₁ = ∫ ‖u‖ ‖Dρ_1(u)‖ du` independent of `δ`. -/
theorem integral_norm_commK_le (δ : ℝ) (hδ : 0 < δ) (T : E → E) {L : ℝ} (hL : 0 ≤ L)
    (hT : ∀ y z : E, ‖T y - T z‖ ≤ L * ‖y - z‖) {g : E → ℝ} (hgm : Measurable g) (hg : Integrable g) :
    ∫ z, ‖commK δ hδ T g z‖
      ≤ L * (∫ u : E, ‖u‖ * ‖fderiv ℝ (mollifier (E := E) 1 one_pos) u‖) * ∫ y, ‖g y‖ := by
  set M : E → ℝ := fun w => ‖w‖ * ‖fderiv ℝ (mollifier (E := E) δ hδ) w‖ with hMdef
  have hMi : Integrable M := integrable_weight_fderiv_mollifier δ hδ
  have hMc : Continuous M := continuous_norm.mul (((mollifier_contDiff (E := E) ⊤ δ hδ).continuous_fderiv (by simp)).norm)
  have hMnn : ∀ w, 0 ≤ M w := fun w => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  set F : E × E → ℝ := fun p => ‖g p.2‖ * (L * M (p.1 - p.2)) with hFdef
  have hFm : AEStronglyMeasurable F (volume.prod volume) := by
    refine ((hgm.norm.comp measurable_snd).mul (measurable_const.mul (hMc.measurable.comp (measurable_fst.sub measurable_snd)))).aestronglyMeasurable
  have hFi : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff' hFm]
    constructor
    · refine Eventually.of_forall fun y => ?_
      have hfun : (fun z => F (z, y)) = fun z => (‖g y‖ * L) * M (z - y) := by
        funext z
        simp only [hFdef]
        ring
      rw [hfun]
      exact (hMi.comp_sub_right y).const_mul _
    · have hval : ∀ y, ∫ z, ‖F (z, y)‖ = (L * ∫ w, M w) * ‖g y‖ := by
        intro y
        have hnorm : ∀ z, ‖F (z, y)‖ = ‖g y‖ * L * M (z - y) := fun z => by
          simp only [hFdef]
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg hL (hMnn _)))]
          ring
        simp_rw [hnorm]
        rw [integral_const_mul, integral_sub_right_eq_self M y]
        ring
      simp_rw [hval]
      exact (hg.norm.const_mul _)
  have hz := (integrable_prod_iff hFm).1 hFi
  have hpt : ∀ᵐ z ∂(volume : Measure E), ‖commK δ hδ T g z‖ ≤ ∫ y, F (z, y) := by
    filter_upwards [hz.1] with z hzi
    unfold commK
    refine norm_integral_le_of_norm_le hzi (ae_of_all _ fun y => ?_)
    simp only [hFdef]
    have hsub : ‖y - z‖ = ‖z - y‖ := norm_sub_rev y z
    calc ‖g y * fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T y - T z)‖
        = ‖g y‖ * ‖fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T y - T z)‖ := norm_mul _ _
      _ ≤ ‖g y‖ * (‖fderiv ℝ (mollifier (E := E) δ hδ) (z - y)‖ * ‖T y - T z‖) :=
          mul_le_mul_of_nonneg_left ((fderiv ℝ (mollifier (E := E) δ hδ) (z - y)).le_opNorm _) (norm_nonneg _)
      _ ≤ ‖g y‖ * (‖fderiv ℝ (mollifier (E := E) δ hδ) (z - y)‖ * (L * ‖y - z‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hT y z) (norm_nonneg _)) (norm_nonneg _)
      _ = ‖g y‖ * (L * M (z - y)) := by
          simp only [hMdef]
          rw [hsub]
          ring
  have hFz : Integrable (fun z => ∫ y, F (z, y)) := hFi.integral_prod_left
  have hFi' : Integrable (Function.uncurry fun z y => F (z, y)) (volume.prod volume) := hFi
  have hswap := integral_integral_swap hFi'
  have hF_eq : ∀ y, ∫ z, F (z, y) = (L * ∫ w, M w) * ‖g y‖ := by
    intro y
    have hnorm : ∀ z, F (z, y) = ‖g y‖ * L * M (z - y) := fun z => by
      simp only [hFdef]
      ring
    simp_rw [hnorm]
    rw [integral_const_mul, integral_sub_right_eq_self M y]
    ring
  have hM_le : ∫ w, M w ≤ ∫ u : E, ‖u‖ * ‖fderiv ℝ (mollifier (E := E) 1 one_pos) u‖ :=
    integral_weight_fderiv_mollifier_le δ hδ
  calc ∫ z, ‖commK δ hδ T g z‖ ≤ ∫ z, ∫ y, F (z, y) :=
        integral_mono_of_nonneg (Eventually.of_forall fun z => norm_nonneg _) hFz hpt
    _ = ∫ y, ∫ z, F (z, y) := hswap
    _ = (L * ∫ w, M w) * ∫ y, ‖g y‖ := by
        simp_rw [hF_eq]
        rw [integral_const_mul]
    _ ≤ (L * ∫ u : E, ‖u‖ * ‖fderiv ℝ (mollifier (E := E) 1 one_pos) u‖) * ∫ y, ‖g y‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le hL)
          (integral_nonneg fun _ => norm_nonneg _)

/-- A `C¹` function with compact support integrates its derivative in a constant direction to zero. -/
theorem integral_fderiv_const_eq_zero {χ : E → ℝ} (hχ : ContDiff ℝ 1 χ) (hs : HasCompactSupport χ) (c : E) :
    ∫ y, fderiv ℝ χ y c = 0 := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E))
    (f := fun _ : E => (1 : ℝ)) (g := χ) (v := c)
    (by simp) ?_ ?_ (fun x _ => differentiableAt_const _) (fun x _ => (hχ.differentiable (by norm_num)) x)
  · simpa using h
  · have hc : Continuous fun y => fderiv ℝ χ y c :=
      ((hχ.continuous_fderiv (by norm_num)).clm_apply continuous_const)
    simpa using Continuous.integrable_of_hasCompactSupport (μ := (volume : Measure E)) hc (hs.fderiv_apply ℝ c)
  · simpa using hχ.continuous.integrable_of_hasCompactSupport hs

/-- The mollifier is nonzero only on the closed ball: its derivative vanishes outside. -/
theorem fderiv_mollifier_eq_zero (δ : ℝ) (hδ : 0 < δ) {w : E} (hw : δ < ‖w‖) :
    fderiv ℝ (mollifier (E := E) δ hδ) w = 0 := by
  by_contra h
  have hmem : w ∈ Function.support (fderiv ℝ (mollifier (E := E) δ hδ)) := h
  have hts : tsupport (mollifier (E := E) δ hδ) ⊆ closedBall (0 : E) δ := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hx'
    apply hx
    apply mollifier_eq_zero δ hδ
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx'
    exact hx'.le
  have := hts (support_fderiv_subset ℝ hmem)
  simp only [Metric.mem_closedBall, dist_zero_right] at this
  linarith

/-- The derivative of `y ↦ ρ(z - y)` in direction `c`. -/
theorem fderiv_shift_mollifier (δ : ℝ) (hδ : 0 < δ) (z y c : E) :
    fderiv ℝ (fun y : E => mollifier (E := E) δ hδ (z - y)) y c
      = - fderiv ℝ (mollifier (E := E) δ hδ) (z - y) c := by
  have hρ : HasFDerivAt (mollifier (E := E) δ hδ) (fderiv ℝ (mollifier (E := E) δ hδ) (z - y)) (z - y) :=
    ((mollifier_contDiff (E := E) 1 δ hδ).differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have hsub : HasFDerivAt (fun y : E => z - y) (-ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).const_sub z
  have h : HasFDerivAt (fun y : E => mollifier (E := E) δ hδ (z - y))
      ((fderiv ℝ (mollifier (E := E) δ hδ) (z - y)).comp (-ContinuousLinearMap.id ℝ E)) y :=
    hρ.comp y hsub
  rw [h.fderiv]
  simp

/-- The shifted mollifier has compact support. -/
theorem hasCompactSupport_shift_mollifier (δ : ℝ) (hδ : 0 < δ) (z : E) :
    HasCompactSupport (fun y : E => mollifier (E := E) δ hδ (z - y)) := by
  have h := (mollifier_hasCompactSupport (E := E) δ hδ).comp_homeomorph (Homeomorph.subLeft z)
  exact h

/-- The shifted mollifier is smooth. -/
theorem contDiff_shift_mollifier (δ : ℝ) (hδ : 0 < δ) (z : E) :
    ContDiff ℝ 1 (fun y : E => mollifier (E := E) δ hδ (z - y)) :=
  ((mollifier_contDiff (E := E) 1 δ hδ)).comp (contDiff_const.sub contDiff_id)

/-- The shifted mollifier integrates its derivative in a constant direction to zero. -/
theorem integral_fderiv_mollifier_shift_const (δ : ℝ) (hδ : 0 < δ) (z c : E) :
    ∫ y : E, fderiv ℝ (mollifier (E := E) δ hδ) (z - y) c = 0 := by
  have e : ∀ y : E, fderiv ℝ (mollifier (E := E) δ hδ) (z - y) c
      = - fderiv ℝ (fun y : E => mollifier (E := E) δ hδ (z - y)) y c := fun y => by
    rw [fderiv_shift_mollifier]
    ring
  simp_rw [e]
  rw [integral_neg, integral_fderiv_const_eq_zero (contDiff_shift_mollifier δ hδ z)
    (hasCompactSupport_shift_mollifier δ hδ z) c]
  simp

/-- Divergence-free transport: `∫ Dχ(y)[T y] dy = 0` for the mollifier shifted to `z`. -/
theorem integral_fderiv_mollifier_shift_field {T : E → E}
    (hdiv : ∀ χ : E → ℝ, ContDiff ℝ 1 χ → HasCompactSupport χ → ∫ y, fderiv ℝ χ y (T y) = 0)
    (δ : ℝ) (hδ : 0 < δ) (z : E) :
    ∫ y : E, fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T y) = 0 := by
  have e : ∀ y : E, fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T y)
      = - fderiv ℝ (fun y : E => mollifier (E := E) δ hδ (z - y)) y (T y) := fun y => by
    rw [fderiv_shift_mollifier]
    ring
  simp_rw [e]
  rw [integral_neg, hdiv _ (contDiff_shift_mollifier δ hδ z) (hasCompactSupport_shift_mollifier δ hδ z)]
  simp

/-- The shifted derivative integrand `y ↦ Dρ(z - y)[T y - T z]` is continuous with compact support. -/
theorem commK_kernel_continuous {T : E → E} (hTc : Continuous T) (δ : ℝ) (hδ : 0 < δ) (z : E) :
    Continuous (fun y : E => fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T y - T z)) := by
  have hD : Continuous (fderiv ℝ (mollifier (E := E) δ hδ)) :=
    (mollifier_contDiff (E := E) 1 δ hδ).continuous_fderiv (by norm_num)
  exact (hD.comp (continuous_const.sub continuous_id)).clm_apply (hTc.sub continuous_const)

theorem commK_kernel_compact {T : E → E} (δ : ℝ) (hδ : 0 < δ) (z : E) :
    HasCompactSupport (fun y : E => fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T y - T z)) := by
  apply HasCompactSupport.intro (isCompact_closedBall z δ)
  intro y hy
  have hw : δ < ‖z - y‖ := by
    rw [norm_sub_rev]
    simp only [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
    exact hy
  simp [fderiv_mollifier_eq_zero δ hδ hw]

/-- Splitting the commutator for continuous data: the `g(z)` part vanishes (divergence free `T`). -/
theorem commK_eq_sub {T : E → E} (hTc : Continuous T)
    (hdiv : ∀ χ : E → ℝ, ContDiff ℝ 1 χ → HasCompactSupport χ → ∫ y, fderiv ℝ χ y (T y) = 0)
    (δ : ℝ) (hδ : 0 < δ) {g : E → ℝ} (hgc : Continuous g) (hgs : HasCompactSupport g) (z : E) :
    commK δ hδ T g z = ∫ y, (g y - g z) * fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T y - T z) := by
  set φ : E → E →L[ℝ] ℝ := fun _ => 0 with hφdef
  have hφc := commK_kernel_continuous hTc δ hδ z
  have hφs := commK_kernel_compact (T := T) δ hδ z
  have hφi : Integrable (fun y : E => fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T y - T z)) :=
    hφc.integrable_of_hasCompactSupport hφs
  have hgφ : Integrable (fun y : E => g y * fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T y - T z)) :=
    (hgc.mul hφc).integrable_of_hasCompactSupport (hgs.mul_right)
  have hzero : ∫ y : E, fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T y - T z) = 0 := by
    have e : (fun y : E => fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T y - T z))
        = fun y : E => fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T y)
          - fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T z) := by
      funext y
      rw [map_sub]
    have hA : Integrable (fun y : E => fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T y)) := by
      have hc : Continuous (fun y : E => fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T y)) := by
        have hD : Continuous (fderiv ℝ (mollifier (E := E) δ hδ)) :=
          (mollifier_contDiff (E := E) 1 δ hδ).continuous_fderiv (by norm_num)
        exact (hD.comp (continuous_const.sub continuous_id)).clm_apply hTc
      have hs : HasCompactSupport (fun y : E => fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T y)) := by
        apply HasCompactSupport.intro (isCompact_closedBall z δ)
        intro y hy
        have hw : δ < ‖z - y‖ := by
          rw [norm_sub_rev]
          simp only [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
          exact hy
        simp [fderiv_mollifier_eq_zero δ hδ hw]
      exact hc.integrable_of_hasCompactSupport hs
    have hB : Integrable (fun y : E => fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T z)) := by
      have hc : Continuous (fun y : E => fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T z)) := by
        have hD : Continuous (fderiv ℝ (mollifier (E := E) δ hδ)) :=
          (mollifier_contDiff (E := E) 1 δ hδ).continuous_fderiv (by norm_num)
        exact (hD.comp (continuous_const.sub continuous_id)).clm_apply continuous_const
      have hs : HasCompactSupport (fun y : E => fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T z)) := by
        apply HasCompactSupport.intro (isCompact_closedBall z δ)
        intro y hy
        have hw : δ < ‖z - y‖ := by
          rw [norm_sub_rev]
          simp only [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
          exact hy
        simp [fderiv_mollifier_eq_zero δ hδ hw]
      exact hc.integrable_of_hasCompactSupport hs
    rw [e, integral_sub hA hB, integral_fderiv_mollifier_shift_field hdiv δ hδ z,
      integral_fderiv_mollifier_shift_const δ hδ z (T z)]
    simp
  have hsplit : (fun y : E => (g y - g z) * fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T y - T z))
      = fun y : E => g y * fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T y - T z)
          - g z * fderiv ℝ (mollifier (E := E) δ hδ) (z - y) (T y - T z) := by
    funext y
    ring
  unfold commK
  rw [hsplit, integral_sub hgφ (hφi.const_mul (g z)), integral_const_mul, hzero]
  simp

end mollifier

end VPFPChaos.Hierarchy
end
