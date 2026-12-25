module

public import RieszChaos.ProofsB.BackwardAction
public import RieszChaos.ProofsB.BackwardGenerator
public import RieszChaos.ProofsB.MassPathLoss
public import RieszChaos.ProofsB.RowBound
public import RieszChaos.ProofsB.RowIntegrability
public import RieszChaos.ProofsB.KernelBridge
public import RieszChaos.ProofsB.BackwardFlowBounds
public import RieszChaos.Proofs.Mass
public import RieszChaos.Loss.PathLossBackwardDefs
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# m10 / d12: integration-by-parts centring identities for the path-loss field

Standalone verified identities used in the exact pointwise decomposition of
`pathLossTransportDerivative` (TeX 647--659, 2414--2418).  The main result is
`m10_H_separatelyCentred`: the pair kernel `H_s` of the paper's proof is
separately centred with respect to `vlasovMeasure f s`.
-/

@[expose] public section

open MeasureTheory Finset
open scoped InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

noncomputable section

/-! ## Elementary 1-D integration-by-parts helpers -/

lemma m10_inner_gradient (u : Pos → ℝ) (v a : Pos) :
    inner ℝ (gradient u v) a = fderiv ℝ u v a := by
  unfold gradient
  rw [InnerProductSpace.toDual_symm_apply]

lemma m10_fderiv_slice {F : Phase → ℝ} (hF : Differentiable ℝ F) (x v a : Pos) :
    fderiv ℝ (fun u : Pos => F (x, u)) v a = fderiv ℝ F (x, v) (0, a) := by
  have h := ((hF (x, v)).hasFDerivAt.comp v (hasFDerivAt_prodMk_right x v)).fderiv
  have e : (fun u : Pos => F (x, u)) = F ∘ (fun u : Pos => (x, u)) := rfl
  rw [e, h]
  simp

lemma m10_measurable_fderiv_apply {G : Phase → ℝ} {a : Pos → Pos} (ha : Measurable a) :
    Measurable (fun w : Phase => fderiv ℝ G w (0, a w.1)) := by
  have hΦ : Continuous (fun p : (Phase →L[ℝ] ℝ) × Phase => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact hΦ.measurable.comp (Measurable.prodMk (measurable_fderiv (𝕜 := ℝ) (f := G))
    (measurable_const.prodMk (ha.comp measurable_fst)))

lemma m10_integrable_of_le {g φ : Pos → ℝ} {M : ℝ} (hφ : Integrable φ)
    (hm : AEStronglyMeasurable g (volume : Measure Pos)) (hb : ∀ v, ‖g v‖ ≤ M * φ v) :
    Integrable g (volume : Measure Pos) :=
  (hφ.const_mul M).mono' hm (Filter.Eventually.of_forall fun v => hb v)

lemma m10_slice_ibp {φ u : Pos → ℝ} (a : Pos) (hφ : ∀ v, DifferentiableAt ℝ φ v)
    (hu : ∀ v, DifferentiableAt ℝ u v)
    (h1 : Integrable (fun v => fderiv ℝ φ v a * u v) (volume : Measure Pos))
    (h2 : Integrable (fun v => φ v * fderiv ℝ u v a) (volume : Measure Pos))
    (h3 : Integrable (fun v => φ v * u v) (volume : Measure Pos)) :
    ∫ v, φ v * fderiv ℝ u v a = -∫ v, fderiv ℝ φ v a * u v :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3 (fun v _ => hφ v)
    (fun v _ => hu v)

/-! ## Velocity integration by parts at `PathLossProfile` level -/

theorem m10_pl_ibp {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {q : Phase → ℝ} (hq : ContDiff ℝ 1 q) {C : ℝ}
    (hqb : ∀ z : Phase, |q z| ≤ C)
    (hqg : ∀ z : Phase, ‖gradient (fun v : Pos => q (z.1, v)) z.2‖ ≤ C)
    {a : Pos → Pos} (ha : Measurable a)
    (haI : Integrable (fun w : Phase => ‖a w.1‖) (vlasovMeasure f s)) :
    ∫ w, inner ℝ (gradient (fun v : Pos => q (w.1, v)) w.2) (a w.1)
        ∂(vlasovMeasure f s)
      = -∫ w, q w * inner ℝ (velocityScore f s w) (a w.1)
          ∂(vlasovMeasure f s) := by
  obtain ⟨B, hB0, hB⟩ := pl_velocityScore_bounded h
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hqb 0)
  have hcd : ContDiff ℝ 2 (f s) := h.contDiff_two s hs
  have hfc : Continuous (f s) := hcd.continuous
  have hfd : Continuous (fderiv ℝ (f s)) := hcd.continuous_fderiv (by norm_num)
  have hfdiff : Differentiable ℝ (f s) := hcd.differentiable (by norm_num)
  have hqdiff : Differentiable ℝ q := hq.differentiable (by simp)
  have hqc : Continuous q := hq.continuous
  have hfpos : ∀ w, 0 < f s w := fun w => h.positive s hs w
  have hDq : ∀ w : Phase, inner ℝ (gradient (fun v : Pos => q (w.1, v)) w.2) (a w.1)
      = fderiv ℝ q w (0, a w.1) := by
    intro w
    rw [m10_inner_gradient, m10_fderiv_slice hqdiff]
  have hψ : ∀ w : Phase, f s w * inner ℝ (velocityScore f s w) (a w.1)
      = fderiv ℝ (f s) w (0, a w.1) := fun w => pl_score_inner h hs w (a w.1)
  have hqa : ∀ w : Phase, ‖fderiv ℝ q w (0, a w.1)‖ ≤ C * ‖a w.1‖ := by
    intro w
    rw [← hDq w]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hqg w) (norm_nonneg _))
  have hψa : ∀ w : Phase, ‖inner ℝ (velocityScore f s w) (a w.1)‖ ≤ B * ‖a w.1‖ := fun w =>
    (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hB s hs w) (norm_nonneg _))
  have hDf : ∀ w : Phase, ‖fderiv ℝ (f s) w (0, a w.1)‖ ≤ f s w * (B * ‖a w.1‖) := by
    intro w
    rw [← hψ w, norm_mul, Real.norm_of_nonneg (hfpos w).le]
    exact mul_le_mul_of_nonneg_left (hψa w) (hfpos w).le
  have hm1 : Measurable (fun w : Phase => fderiv ℝ q w (0, a w.1)) :=
    m10_measurable_fderiv_apply ha
  have hm2 : Measurable (fun w : Phase => fderiv ℝ (f s) w (0, a w.1)) :=
    m10_measurable_fderiv_apply ha
  have hfa : Integrable (fun w : Phase => f s w * ‖a w.1‖) (volume : Measure Phase) := by
    have := (pl_vlasov_integrable h hs (fun w : Phase => ‖a w.1‖)).1 haI
    simpa [smul_eq_mul] using this
  have hG1 : Integrable (fun w : Phase => f s w * fderiv ℝ q w (0, a w.1))
      (volume : Measure Phase) := by
    refine (hfa.const_mul C).mono' (hfc.measurable.mul hm1).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hfpos w).le]
    calc f s w * ‖fderiv ℝ q w (0, a w.1)‖ ≤ f s w * (C * ‖a w.1‖) :=
          mul_le_mul_of_nonneg_left (hqa w) (hfpos w).le
      _ = C * (f s w * ‖a w.1‖) := by ring
  have hG2 : Integrable (fun w : Phase => q w * fderiv ℝ (f s) w (0, a w.1))
      (volume : Measure Phase) := by
    refine ((hfa.const_mul (C * B))).mono' (hqc.measurable.mul hm2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    calc |q w| * ‖fderiv ℝ (f s) w (0, a w.1)‖ ≤ C * (f s w * (B * ‖a w.1‖)) :=
          mul_le_mul (hqb w) (hDf w) (norm_nonneg _) hC0
      _ = C * B * (f s w * ‖a w.1‖) := by ring
  have hslice : ∀ x : Pos, ∫ v : Pos, f s (x, v) * fderiv ℝ q (x, v) (0, a x)
      = -∫ v : Pos, q (x, v) * fderiv ℝ (f s) (x, v) (0, a x) := by
    intro x
    have hpr : ∀ v : Pos, DifferentiableAt ℝ (fun u : Pos => ((x, u) : Phase)) v :=
      fun v => (differentiableAt_const x).prodMk differentiableAt_id
    have hφd : ∀ v : Pos, DifferentiableAt ℝ (fun u : Pos => f s (x, u)) v :=
      fun v => (hfdiff (x, v)).comp v (hpr v)
    have hud : ∀ v : Pos, DifferentiableAt ℝ (fun u : Pos => q (x, u)) v :=
      fun v => (hqdiff (x, v)).comp v (hpr v)
    have eq_q : ∀ v : Pos, fderiv ℝ q (x, v) (0, a x)
        = fderiv ℝ (fun u : Pos => q (x, u)) v (a x) :=
      fun v => (m10_fderiv_slice hqdiff x v (a x)).symm
    have eq_f : ∀ v : Pos, fderiv ℝ (f s) (x, v) (0, a x)
        = fderiv ℝ (fun u : Pos => f s (x, u)) v (a x) :=
      fun v => (m10_fderiv_slice hfdiff x v (a x)).symm
    have hφcd : ContDiff ℝ 2 (fun u : Pos => f s (x, u)) :=
      hcd.comp (contDiff_const.prodMk contDiff_id)
    have hucd : ContDiff ℝ 1 (fun u : Pos => q (x, u)) :=
      hq.comp (contDiff_const.prodMk contDiff_id)
    have hφI : Integrable (fun v : Pos => f s (x, v)) (volume : Measure Pos) :=
      h.classical.spatialDensity_integrable s hs x
    have hφc : Continuous (fun v : Pos => f s (x, v)) :=
      hfc.comp (continuous_const.prodMk continuous_id)
    have huc : Continuous (fun v : Pos => q (x, v)) :=
      hqc.comp (continuous_const.prodMk continuous_id)
    have hdφ_c : Continuous (fun v : Pos => fderiv ℝ (fun u : Pos => f s (x, u)) v (a x)) :=
      (hφcd.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hdu_c : Continuous (fun v : Pos => fderiv ℝ (fun u : Pos => q (x, u)) v (a x)) :=
      (hucd.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hdφ_bd : ∀ v : Pos, ‖fderiv ℝ (fun u : Pos => f s (x, u)) v (a x)‖
        ≤ f s (x, v) * (B * ‖a x‖) := by
      intro v
      rw [← eq_f v]
      exact hDf (x, v)
    have hdu_bd : ∀ v : Pos, ‖fderiv ℝ (fun u : Pos => q (x, u)) v (a x)‖ ≤ C * ‖a x‖ := by
      intro v
      rw [← eq_q v]
      exact hqa (x, v)
    have h1 : Integrable (fun v : Pos => fderiv ℝ (fun u : Pos => f s (x, u)) v (a x)
        * q (x, v)) (volume : Measure Pos) := by
      refine m10_integrable_of_le (M := C * (B * ‖a x‖)) hφI
        (hdφ_c.mul huc).aestronglyMeasurable (fun v => ?_)
      rw [norm_mul]
      calc ‖fderiv ℝ (fun u : Pos => f s (x, u)) v (a x)‖ * ‖q (x, v)‖
          ≤ (f s (x, v) * (B * ‖a x‖)) * C := by
            rw [Real.norm_eq_abs]
            exact mul_le_mul (hdφ_bd v) (hqb (x, v)) (norm_nonneg _)
              (mul_nonneg (hfpos _).le (mul_nonneg hB0 (norm_nonneg _)))
        _ = C * (B * ‖a x‖) * f s (x, v) := by ring
    have h2 : Integrable (fun v : Pos => f s (x, v)
        * fderiv ℝ (fun u : Pos => q (x, u)) v (a x)) (volume : Measure Pos) := by
      refine m10_integrable_of_le (M := C * ‖a x‖) hφI
        (hφc.mul hdu_c).aestronglyMeasurable (fun v => ?_)
      rw [norm_mul, Real.norm_of_nonneg (hfpos _).le]
      calc f s (x, v) * ‖fderiv ℝ (fun u : Pos => q (x, u)) v (a x)‖
          ≤ f s (x, v) * (C * ‖a x‖) := mul_le_mul_of_nonneg_left (hdu_bd v) (hfpos _).le
        _ = C * ‖a x‖ * f s (x, v) := by ring
    have h3 : Integrable (fun v : Pos => f s (x, v) * q (x, v)) (volume : Measure Pos) := by
      refine m10_integrable_of_le (M := C) hφI (hφc.mul huc).aestronglyMeasurable (fun v => ?_)
      rw [norm_mul, Real.norm_of_nonneg (hfpos _).le]
      calc f s (x, v) * ‖q (x, v)‖ ≤ f s (x, v) * C := by
            rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hqb _) (hfpos _).le
        _ = C * f s (x, v) := by ring
    have key := m10_slice_ibp (a x) hφd hud h1 h2 h3
    simp only [eq_q, eq_f]
    rw [key]
    congr 1
    congr 1
    funext v
    ring
  have hLHS : ∫ w : Phase, f s w * fderiv ℝ q w (0, a w.1)
      = ∫ x : Pos, ∫ v : Pos, f s (x, v) * fderiv ℝ q (x, v) (0, a x) := by
    rw [Measure.volume_eq_prod]
    exact integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hG1)
  have hRHS : ∫ w : Phase, q w * fderiv ℝ (f s) w (0, a w.1)
      = ∫ x : Pos, ∫ v : Pos, q (x, v) * fderiv ℝ (f s) (x, v) (0, a x) := by
    rw [Measure.volume_eq_prod]
    exact integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hG2)
  have hL : ∫ w, inner ℝ (gradient (fun v : Pos => q (w.1, v)) w.2) (a w.1)
      ∂(vlasovMeasure f s) = ∫ w : Phase, f s w * fderiv ℝ q w (0, a w.1) := by
    simp only [hDq]
    rw [pl_vlasov_integral h hs (fun w : Phase => fderiv ℝ q w (0, a w.1))]
    simp only [smul_eq_mul]
  have hR : ∫ w, q w * inner ℝ (velocityScore f s w) (a w.1) ∂(vlasovMeasure f s)
      = ∫ w : Phase, q w * fderiv ℝ (f s) w (0, a w.1) := by
    rw [pl_vlasov_integral h hs (fun w : Phase => q w * inner ℝ (velocityScore f s w) (a w.1))]
    congr 1
    funext w
    simp only [smul_eq_mul]
    rw [← hψ w]
    ring
  rw [hL, hR, hLHS, hRHS]
  calc ∫ x : Pos, ∫ v : Pos, f s (x, v) * fderiv ℝ q (x, v) (0, a x)
      = ∫ x : Pos, -∫ v : Pos, q (x, v) * fderiv ℝ (f s) (x, v) (0, a x) :=
        integral_congr_ae (Filter.Eventually.of_forall hslice)
    _ = -∫ x : Pos, ∫ v : Pos, q (x, v) * fderiv ℝ (f s) (x, v) (0, a x) := integral_neg _


/-! ## Force-kernel integrability and specialization to the linearised kernel -/

lemma m10_force_measurable_pos {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (z' : Phase) :
    Measurable (fun x : Pos => linearisedForceKernel 2 f s (x, (0 : Pos)) z') := by
  have hK : Measurable (fun x : Pos => rieszKernel 2 (x - position z')) :=
    (RieszChaos.Proofs.pr_rieszKernel_measurable 2).comp (measurable_id.sub_const _)
  have hE : Measurable (fun x : Pos => rieszField 2 f s x) := pl_field_measurable h hs
  have hsub : Measurable (fun x : Pos => rieszKernel 2 (x - z'.1) - rieszField 2 f s x) :=
    hK.sub hE
  simpa [linearisedForceKernel, position] using hsub

lemma m10_force_vlasov_integrable {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (z' : Phase) :
    Integrable (fun z : Phase => ‖linearisedForceKernel 2 f s z z'‖)
      (vlasovMeasure f s) := by
  rw [pl_vlasov_integrable h hs]
  obtain ⟨Cv, hCv0, hCv⟩ := pl_decay_value h
  have hW := pl_force_weight_integrable h hs (z'.1)
  have hv : Integrable (fun v : Pos => (1 + ‖v‖) ^ (-(4 : ℝ))) (volume : Measure Pos) :=
    integrable_one_add_norm (μ := (volume : Measure Pos)) (r := 4) (by simp; norm_num)
  let u : Pos → ℝ := fun v => (1 + ‖v‖) ^ (-(4 : ℝ))
  let w : Pos → ℝ := fun x =>
    Cv * 2 ^ 8 * (‖rieszKernel 2 (x - z'.1) - rieszField 2 f s x‖ * (1 + ‖x‖) ^ (-(4 : ℝ)))
  have hprod : Integrable (fun z : Phase => w z.1 * u z.2) (volume : Measure Phase) := by
    rw [Measure.volume_eq_prod]
    exact (hW.const_mul (Cv * 2 ^ 8)).mul_prod hv
  have hmeas_f : Measurable (fun z : Phase => f s z) :=
    (h.contDiff_two s hs).continuous.measurable
  have hmeas_force : Measurable (fun z : Phase => ‖linearisedForceKernel 2 f s z z'‖) := by
    have hcomp : Measurable (fun z : Phase =>
        linearisedForceKernel 2 f s (z.1, (0 : Pos)) z') :=
      (m10_force_measurable_pos h hs z').comp measurable_fst
    have hEq : (fun z : Phase => linearisedForceKernel 2 f s z z') =
        fun z : Phase => linearisedForceKernel 2 f s (z.1, (0 : Pos)) z' := by
      funext z
      simp [linearisedForceKernel, position]
    have hfun : (fun z : Phase => ‖linearisedForceKernel 2 f s z z'‖) =
        fun z : Phase => ‖linearisedForceKernel 2 f s (z.1, (0 : Pos)) z'‖ := by
      funext z
      exact congrArg norm (congrFun hEq z)
    rw [hfun]
    exact hcomp.norm
  refine hprod.mono' (hmeas_f.mul hmeas_force).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun z => ?_
  have hz := hCv s hs z
  have hjb := RieszChaos.Proofs.pr_jb_pow_bound z
  have hpos : 0 ≤ f s z := (h.positive s hs z).le
  have hforce0 : 0 ≤ ‖linearisedForceKernel 2 f s z z'‖ := norm_nonneg _
  rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpos hforce0)]
  have hforce_eq : ‖linearisedForceKernel 2 f s z z'‖ =
      ‖rieszKernel 2 (z.1 - z'.1) - rieszField 2 f s z.1‖ := by
    simp [linearisedForceKernel, position]
  rw [hforce_eq]
  have hf_nonneg : ‖f s z‖ = f s z := Real.norm_of_nonneg hpos
  have step1 : f s z * ‖rieszKernel 2 (z.1 - z'.1) - rieszField 2 f s z.1‖ ≤
      Cv * japaneseBracket z ^ (-(8 : ℝ)) *
        ‖rieszKernel 2 (z.1 - z'.1) - rieszField 2 f s z.1‖ := by
    rw [← hf_nonneg]
    exact mul_le_mul_of_nonneg_right hz hforce0
  have hCv0' : 0 ≤ Cv * 2 ^ 8 := mul_nonneg hCv0 (by norm_num)
  have hjbw : japaneseBracket z ^ (-(8 : ℝ)) ≤
      2 ^ 8 * ((1 + ‖z.1‖) ^ (-(4 : ℝ)) * (1 + ‖z.2‖) ^ (-(4 : ℝ))) := hjb
  have step2 : Cv * japaneseBracket z ^ (-(8 : ℝ)) *
        ‖rieszKernel 2 (z.1 - z'.1) - rieszField 2 f s z.1‖ ≤
      Cv * (2 ^ 8 * ((1 + ‖z.1‖) ^ (-(4 : ℝ)) * (1 + ‖z.2‖) ^ (-(4 : ℝ)))) *
        ‖rieszKernel 2 (z.1 - z'.1) - rieszField 2 f s z.1‖ := by
    gcongr
  calc f s z * ‖rieszKernel 2 (z.1 - z'.1) - rieszField 2 f s z.1‖
      ≤ Cv * japaneseBracket z ^ (-(8 : ℝ)) *
          ‖rieszKernel 2 (z.1 - z'.1) - rieszField 2 f s z.1‖ := step1
    _ ≤ Cv * (2 ^ 8 * ((1 + ‖z.1‖) ^ (-(4 : ℝ)) * (1 + ‖z.2‖) ^ (-(4 : ℝ)))) *
          ‖rieszKernel 2 (z.1 - z'.1) - rieszField 2 f s z.1‖ := step2
    _ = w z.1 * u z.2 := by
      simp only [w, u]
      ring


/-- Integration by parts for the physical linearised kernel:
`∫ ∂_v q(z) · (K(x-z'_x)-E_s(x)) dμ_s = -∫ q(z) T_s(z,z') dμ_s`. -/
theorem m10_pl_ibp_linearised {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) {q : Phase → ℝ} (hq : ContDiff ℝ 1 q)
    {C : ℝ} (hqb : ∀ z : Phase, |q z| ≤ C)
    (hqg : ∀ z : Phase, ‖gradient (fun v : Pos => q (z.1, v)) z.2‖ ≤ C)
    (z' : Phase) :
    ∫ z, fderiv ℝ q z (0, linearisedForceKernel 2 f s z z') ∂(vlasovMeasure f s)
      = -∫ z, q z * linearisedKernel 2 f s z z' ∂(vlasovMeasure f s) := by
  let a : Pos → Pos := fun x => linearisedForceKernel 2 f s (x, (0 : Pos)) z'
  have ha : Measurable a := m10_force_measurable_pos h hs z'
  have haI : Integrable (fun w : Phase => ‖a w.1‖) (vlasovMeasure f s) := by
    have hF := m10_force_vlasov_integrable h hs z'
    refine hF.congr (Filter.Eventually.of_forall fun w => ?_)
    rfl
  have hmain := m10_pl_ibp h hs hq hqb hqg ha haI
  have hfun : (fun w : Phase => inner ℝ (gradient (fun v : Pos => q (w.1, v)) w.2) (a w.1))
      = fun w : Phase => fderiv ℝ q w (0, linearisedForceKernel 2 f s w z') := by
    funext w
    rw [m10_inner_gradient, m10_fderiv_slice (hq.differentiable (by simp))]
    rfl
  have hfunR : (fun w : Phase => q w * inner ℝ (velocityScore f s w) (a w.1))
      = fun w : Phase => q w * linearisedKernel 2 f s w z' := by
    funext w
    rfl
  rw [hfun, hfunR] at hmain
  exact hmain


/-! ## Physical test, pair kernel `H_s`, and its elementary bounds -/

/-- The physical-time test `A_s(z) = a_s(Φ_{0,s} z)`. -/
noncomputable def m10A (a : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) :
    Phase → ℝ :=
  fun z => a s (Φ 0 s z)

/-- The fixed-frame adjoint action `C_s(w) = (T_s^* a_s)(Φ_{0,s} w)`. -/
noncomputable def m10C (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ)
    (a : ℝ → Phase → ℝ) (w : Phase) : ℝ :=
  bp_act f Φ s (a s) (Φ 0 s w)

/-- The first summand of the centred pair kernel `H_s`. -/
noncomputable def m10B (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ)
    (a : ℝ → Phase → ℝ) (z z' : Phase) : ℝ :=
  fderiv ℝ (m10A a Φ s) z (0, linearisedForceKernel 2 f s z z')

/-- The paper's separately centred pair kernel `H_s = B_s + C_s`. -/
noncomputable def m10H (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ)
    (a : ℝ → Phase → ℝ) (z z' : Phase) : ℝ :=
  m10B f Φ s a z z' + m10C f Φ s a z'

lemma m10A_contDiff {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame 2 T f Φ) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {a : ℝ → Phase → ℝ} {A : ℝ} (hA : IsCbOneBound (a s) A) :
    ContDiff ℝ 1 (m10A a Φ s) :=
  hA.2.1.comp (bp_flow_back_contDiff hframe hs)

lemma m10A_value_bound {Φ : ℝ → ℝ → Phase → Phase} {s : ℝ}
    {a : ℝ → Phase → ℝ} {A : ℝ} (hA : IsCbOneBound (a s) A) (z : Phase) :
    |m10A a Φ s z| ≤ A := by
  change |a s (Φ 0 s z)| ≤ A
  have h := hA.2.2 (Φ 0 s z)
  have hnn : 0 ≤ ‖fderiv ℝ (a s) (Φ 0 s z)‖ := norm_nonneg _
  linarith

lemma m10A_fderiv_bound {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ profileTimeInterval T, ∀ (a : ℝ → Phase → ℝ) (A : ℝ),
      IsCbOneBound (a s) A → ∀ z : Phase,
        ‖fderiv ℝ (m10A a Φ s) z‖ ≤ M * A := by
  obtain ⟨M, hM0, hM⟩ := bp_flow_back_fderiv_bound hbase hframe
  refine ⟨M, hM0, fun s hs a A hA z => ?_⟩
  have hA0 : 0 ≤ A := hA.1
  have hda : DifferentiableAt ℝ (a s) (Φ 0 s z) :=
    (hA.2.1.differentiable one_ne_zero) (Φ 0 s z)
  have hdΦ : DifferentiableAt ℝ (fun w : Phase => Φ 0 s w) z :=
    (bp_flow_back_contDiff hframe hs).differentiable one_ne_zero z
  have hcomp := (hda.hasFDerivAt.comp z hdΦ.hasFDerivAt)
  have hfderiv : fderiv ℝ (m10A a Φ s) z =
      (fderiv ℝ (a s) (Φ 0 s z)).comp (fderiv ℝ (fun w : Phase => Φ 0 s w) z) := by
    have hfun : m10A a Φ s = (a s) ∘ (fun w : Phase => Φ 0 s w) := rfl
    rw [hfun, hcomp.fderiv]
  rw [hfderiv]
  have hL : ‖fderiv ℝ (a s) (Φ 0 s z)‖ ≤ A := by
    have h := hA.2.2 (Φ 0 s z)
    have hnn : 0 ≤ |a s (Φ 0 s z)| := abs_nonneg _
    linarith
  have hM' : ‖fderiv ℝ (fun w : Phase => Φ 0 s w) z‖ ≤ M := hM s hs z
  calc ‖(fderiv ℝ (a s) (Φ 0 s z)).comp (fderiv ℝ (fun w : Phase => Φ 0 s w) z)‖
      ≤ ‖fderiv ℝ (a s) (Φ 0 s z)‖ * ‖fderiv ℝ (fun w : Phase => Φ 0 s w) z‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ A * M := mul_le_mul hL hM' (norm_nonneg _) hA0
    _ = M * A := mul_comm _ _

lemma m10_norm_gradient_eq (u : Pos → ℝ) (v : Pos) :
    ‖gradient u v‖ = ‖fderiv ℝ u v‖ := by
  unfold gradient
  exact (InnerProductSpace.toDual ℝ Pos).symm.norm_map _

lemma m10A_gradient_bound {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ profileTimeInterval T, ∀ (a : ℝ → Phase → ℝ) (A : ℝ),
      IsCbOneBound (a s) A → ∀ z : Phase,
        ‖gradient (fun v : Pos => m10A a Φ s (z.1, v)) z.2‖ ≤ M * A := by
  obtain ⟨M, hM0, hM⟩ := m10A_fderiv_bound hbase hframe
  refine ⟨M, hM0, fun s hs a A hA z => ?_⟩
  rw [m10_norm_gradient_eq]
  have hfd := hM s hs a A hA z
  have hdiff : Differentiable ℝ (m10A a Φ s) :=
    (m10A_contDiff hframe hs hA).differentiable one_ne_zero
  -- the slice derivative is the composition with `inr`, norm at most the full derivative
  have hcomp : fderiv ℝ (fun v : Pos => m10A a Φ s (z.1, v)) z.2 =
      (fderiv ℝ (m10A a Φ s) z).comp (ContinuousLinearMap.inr ℝ Pos Pos) := by
    apply ContinuousLinearMap.ext
    intro w
    simpa [ContinuousLinearMap.comp_apply] using m10_fderiv_slice hdiff z.1 z.2 w
  rw [hcomp]
  calc ‖(fderiv ℝ (m10A a Φ s) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)‖
      ≤ ‖fderiv ℝ (m10A a Φ s) z‖ * ‖(ContinuousLinearMap.inr ℝ Pos Pos : Pos →L[ℝ] Phase)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ (m10A a Φ s) z‖ * 1 := by
        gcongr
        exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun x => by
          simp [ContinuousLinearMap.inr])
    _ = ‖fderiv ℝ (m10A a Φ s) z‖ := mul_one _
    _ ≤ M * A := hfd


lemma m10C_bound {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T,
      ∀ (a : ℝ → Phase → ℝ) (A : ℝ), IsCbOneBound (a s) A →
        ∀ w : Phase, |m10C f Φ s a w| ≤ C * A := by
  obtain ⟨C, hC0, hC⟩ := pl_transposedKernel_action_bound_cbOne hbase hframe
  refine ⟨C, hC0, fun s hs a A hA w => ?_⟩
  simpa [m10C, bp_act] using hC s hs (a s) A hA (Φ 0 s w)

/-- First-variable centring identity: the first-variable integral of `B_s` is
`-C_s`. -/
theorem m10_first_mean_B {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {a : ℝ → Phase → ℝ} {A : ℝ}
    (hA : IsCbOneBound (a s) A) (z' : Phase) :
    ∫ z, m10B f Φ s a z z' ∂(vlasovMeasure f s) = - m10C f Φ s a z' := by
  obtain ⟨M, hM0, hM⟩ := m10A_gradient_bound hbase hframe
  let Bnd : ℝ := max 1 M
  have hBnd0 : 0 ≤ Bnd := le_trans (by norm_num) (le_max_left _ _)
  have hBnd1 : 1 ≤ Bnd := le_max_left _ _
  have hBndM : M ≤ Bnd := le_max_right _ _
  have hq := m10A_contDiff hframe hs hA
  have hqb : ∀ z : Phase, |m10A a Φ s z| ≤ Bnd * A := by
    intro z
    have hle := m10A_value_bound (Φ := Φ) (s := s) hA z
    have hA0 : 0 ≤ A := hA.1
    calc |m10A a Φ s z| ≤ A := hle
      _ = 1 * A := (one_mul A).symm
      _ ≤ Bnd * A := mul_le_mul_of_nonneg_right hBnd1 hA0
  have hqg : ∀ z : Phase,
      ‖gradient (fun v : Pos => m10A a Φ s (z.1, v)) z.2‖ ≤ Bnd * A := by
    intro z
    have hle := hM s hs a A hA z
    have hA0 : 0 ≤ A := hA.1
    calc ‖gradient (fun v : Pos => m10A a Φ s (z.1, v)) z.2‖ ≤ M * A := hle
      _ ≤ Bnd * A := mul_le_mul_of_nonneg_right hBndM hA0
  have hibp := m10_pl_ibp_linearised hbase hs hq hqb hqg z'
  have hBeq : (fun z : Phase => fderiv ℝ (m10A a Φ s) z
      (0, linearisedForceKernel 2 f s z z')) =
      fun z : Phase => m10B f Φ s a z z' := rfl
  rw [← hBeq, hibp]
  congr 1
  -- identify the remaining integral with `C_s(z')`
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := by
    refine ⟨le_rfl, ?_⟩
    linarith [hbase.hT]
  have hinv : Φ s 0 (Φ 0 s z') = z' :=
    hframe.characteristics.inverse hs h0 z'
  have hCeq : m10C f Φ s a z' =
      ∫ y : Phase, f s y * (linearisedKernel 2 f s y z' * a s (Φ 0 s y))
        ∂(volume : Measure Phase) := by
    unfold m10C bp_act
    rw [bp_kernelAct_eq_phys hbase hframe hs (a s) (Φ 0 s z')]
    congr 1
    funext y
    rw [hinv]
  rw [hCeq]
  rw [pl_vlasov_integral hbase hs (fun z : Phase =>
    m10A a Φ s z * linearisedKernel 2 f s z z')]
  congr 1
  funext z
  simp only [m10A, smul_eq_mul]
  ring


/-- Second-variable mean of the force kernel vanishes. -/
theorem m10_force_mean_second {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (z : Phase) :
    ∫ z' : Phase, linearisedForceKernel 2 f s z z' ∂(vlasovMeasure f s) = 0 := by
  let E : Pos := rieszField 2 f s (position z)
  have hK_int : Integrable (fun z' : Phase =>
      f s z' • rieszKernel 2 (position z - z'.1)) (volume : Measure Phase) :=
    pl_riesz_integrable hbase hs (position z)
  have hE_int : Integrable (fun z' : Phase => f s z' • E) (volume : Measure Phase) :=
    (hbase.classical.integrable s hs).smul_const E
  calc ∫ z' : Phase, linearisedForceKernel 2 f s z z' ∂(vlasovMeasure f s)
      = ∫ z' : Phase, f s z' •
          (rieszKernel 2 (position z - position z') - E) ∂(volume : Measure Phase) := by
        rw [pl_vlasov_integral hbase hs]
        rfl
    _ = ∫ z' : Phase, (f s z' • rieszKernel 2 (position z - z'.1) - f s z' • E)
          ∂(volume : Measure Phase) := by
        congr 1
        funext z'
        rw [smul_sub]
        simp [position]
    _ = (∫ z' : Phase, f s z' • rieszKernel 2 (position z - z'.1)
            ∂(volume : Measure Phase))
          - ∫ z' : Phase, f s z' • E ∂(volume : Measure Phase) := by
        rw [integral_sub hK_int hE_int]
    _ = rieszField 2 f s (position z) - (∫ z' : Phase, f s z') • E := by
        rw [pl_riesz_fubini hbase hs (position z), integral_smul_const]
    _ = E - (1 : ℝ) • E := by
        change E - (∫ z' : Phase, f s z') • E = E - (1 : ℝ) • E
        rw [pathLoss_integral_one_proof hbase hs]
    _ = 0 := by simp

/-- Second-variable mean of the physical linearised kernel vanishes. -/
theorem m10_linearisedKernel_mean_second {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {s : ℝ} (hs : s ∈ profileTimeInterval T) (z : Phase) :
    ∫ z' : Phase, linearisedKernel 2 f s z z' ∂(vlasovMeasure f s) = 0 := by
  have hforce : Integrable (fun z' : Phase => linearisedForceKernel 2 f s z z')
      (vlasovMeasure f s) := by
    have hF := pl_force_integrable hbase hs (position z)
    refine hF.congr (Filter.Eventually.of_forall fun z' => ?_)
    rfl
  calc ∫ z' : Phase, linearisedKernel 2 f s z z' ∂(vlasovMeasure f s)
      = ∫ z' : Phase,
          inner ℝ (velocityScore f s z) (linearisedForceKernel 2 f s z z')
            ∂(vlasovMeasure f s) := rfl
    _ = inner ℝ (velocityScore f s z)
          (∫ z' : Phase, linearisedForceKernel 2 f s z z'
            ∂(vlasovMeasure f s)) := integral_inner hforce _
    _ = 0 := by rw [m10_force_mean_second hbase hs z]; simp

/-- Second-variable mean of `B_s` vanishes (the force is centred). -/
theorem m10B_mean_second {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {a : ℝ → Phase → ℝ} {A : ℝ}
    (hA : IsCbOneBound (a s) A) (z : Phase) :
    ∫ z' : Phase, m10B f Φ s a z z' ∂(vlasovMeasure f s) = 0 := by
  let L : Pos →L[ℝ] ℝ :=
    (fderiv ℝ (m10A a Φ s) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)
  have hforce : Integrable (fun z' : Phase => linearisedForceKernel 2 f s z z')
      (vlasovMeasure f s) := by
    have hF := pl_force_integrable hbase hs (position z)
    refine hF.congr (Filter.Eventually.of_forall fun z' => ?_)
    rfl
  have hLin : ∀ z' : Phase,
      m10B f Φ s a z z' = L (linearisedForceKernel 2 f s z z') := by
    intro z'
    simp [m10B, L, ContinuousLinearMap.comp_apply]
  simp_rw [hLin]
  rw [ContinuousLinearMap.integral_comp_comm L hforce]
  rw [m10_force_mean_second hbase hs z]
  simp


/-- Physical-coordinate representation of `C_s` against `μ_s`. -/
lemma m10C_eq_phys_vlasov {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) (a : ℝ → Phase → ℝ) (w : Phase) :
    m10C f Φ s a w =
      ∫ y : Phase, linearisedKernel 2 f s y w * a s (Φ 0 s y)
        ∂(vlasovMeasure f s) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := by
    refine ⟨le_rfl, ?_⟩
    linarith [hbase.hT]
  have hinv : Φ s 0 (Φ 0 s w) = w := hframe.characteristics.inverse hs h0 w
  have hvol : m10C f Φ s a w =
      ∫ y : Phase, f s y * (linearisedKernel 2 f s y w * a s (Φ 0 s y))
        ∂(volume : Measure Phase) := by
    unfold m10C bp_act
    rw [bp_kernelAct_eq_phys hbase hframe hs (a s) (Φ 0 s w)]
    congr 1
    funext y
    rw [hinv]
  rw [hvol]
  rw [pl_vlasov_integral hbase hs
    (fun y : Phase => linearisedKernel 2 f s y w * a s (Φ 0 s y))]
  simp only [smul_eq_mul]

/-- Joint measurability of the physical linearised kernel. -/
lemma m10_linearisedKernel_joint_measurable {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Measurable (fun p : Phase × Phase => linearisedKernel 2 f s p.1 p.2) := by
  have hψ : Measurable (fun p : Phase × Phase => velocityScore f s p.1) :=
    (pl_velocityScore_continuous hbase hs).measurable.comp measurable_fst
  have hpos : Measurable (fun p : Phase × Phase => position p.1 - position p.2) := by
    have h1 : Continuous (fun p : Phase × Phase => position p.1) :=
      (continuous_fst.comp continuous_fst)
    have h2 : Continuous (fun p : Phase × Phase => position p.2) :=
      (continuous_fst.comp continuous_snd)
    exact (h1.sub h2).measurable
  have hK : Measurable (fun p : Phase × Phase => rieszKernel 2 (position p.1 - position p.2)) :=
    (RieszChaos.Proofs.pr_rieszKernel_measurable 2).comp hpos
  have hE : Measurable (fun p : Phase × Phase => rieszField 2 f s (position p.1)) :=
    (pl_field_continuous hbase hs).measurable.comp measurable_fst
  have hforce : Measurable (fun p : Phase × Phase =>
      rieszKernel 2 (position p.1 - position p.2) - rieszField 2 f s (position p.1)) :=
    hK.sub hE
  unfold linearisedKernel linearisedForceKernel
  exact Measurable.inner hψ hforce

lemma m10_vlasovMeasure_probability {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    IsProbabilityMeasure (vlasovMeasure f s) := by
  constructor
  rw [vlasovMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint : Integrable (f s) (volume : Measure Phase) := hbase.classical.integrable s hs
  have hnn : 0 ≤ᵐ[volume] f s :=
    Filter.Eventually.of_forall fun z => (hbase.positive s hs z).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, pathLoss_integral_one_proof hbase hs]
  simp

/-- Joint measurability of the physical linearised kernel with swapped arguments. -/
lemma m10C_continuous {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {a : ℝ → Phase → ℝ} {A : ℝ}
    (hA : IsCbOneBound (a s) A) :
    Continuous (fun w : Phase => m10C f Φ s a w) := by
  have hval : ∀ z : Phase, |a s z| ≤ A := by
    intro z
    have h := hA.2.2 z
    have hnn : 0 ≤ ‖fderiv ℝ (a s) z‖ := norm_nonneg _
    linarith
  have hgd : ∀ z : Phase, ‖fderiv ℝ (a s) z‖ ≤ A := by
    intro z
    have h := hA.2.2 z
    have hnn : 0 ≤ |a s z| := abs_nonneg _
    linarith
  have hcd : ContDiff ℝ 1 (bp_act f Φ s (a s)) :=
    bp_act_continuous_phase hbase hframe hs hA.2.1 hval hgd
  have hΦ : Continuous (fun w : Phase => Φ 0 s w) :=
    (bp_flow_back_contDiff hframe hs).continuous
  change Continuous ((fun z : Phase => bp_act f Φ s (a s) z) ∘
    fun w : Phase => Φ 0 s w)
  exact hcd.continuous.comp hΦ

lemma m10C_integrable {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {a : ℝ → Phase → ℝ} {A : ℝ}
    (hA : IsCbOneBound (a s) A) :
    Integrable (fun w : Phase => m10C f Φ s a w) (vlasovMeasure f s) := by
  haveI : IsProbabilityMeasure (vlasovMeasure f s) := m10_vlasovMeasure_probability hbase hs
  obtain ⟨C, hC0, hC⟩ := m10C_bound hbase hframe
  have hcont := m10C_continuous hbase hframe hs hA
  refine Integrable.of_bound hcont.aestronglyMeasurable
    (C * A) (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs]
  exact hC s hs a A hA w

lemma m10_linearisedKernel_joint_measurable_swap {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Measurable (fun p : Phase × Phase => linearisedKernel 2 f s p.2 p.1) := by
  have hψ : Measurable (fun p : Phase × Phase => velocityScore f s p.2) :=
    (pl_velocityScore_continuous hbase hs).measurable.comp measurable_snd
  have hpos : Measurable (fun p : Phase × Phase => position p.2 - position p.1) := by
    have h1 : Continuous (fun p : Phase × Phase => position p.2) :=
      continuous_fst.comp continuous_snd
    have h2 : Continuous (fun p : Phase × Phase => position p.1) :=
      continuous_fst.comp continuous_fst
    exact (h1.sub h2).measurable
  have hK : Measurable (fun p : Phase × Phase =>
      rieszKernel 2 (position p.2 - position p.1)) :=
    (RieszChaos.Proofs.pr_rieszKernel_measurable 2).comp hpos
  have hE : Measurable (fun p : Phase × Phase => rieszField 2 f s (position p.2)) :=
    (pl_field_continuous hbase hs).measurable.comp measurable_snd
  have hforce : Measurable (fun p : Phase × Phase =>
      rieszKernel 2 (position p.2 - position p.1) - rieszField 2 f s (position p.2)) :=
    hK.sub hE
  unfold linearisedKernel linearisedForceKernel
  exact Measurable.inner hψ hforce

/-- Uniform bound for the first-variable norm integral of the physical linearised kernel. -/
lemma m10_linearisedKernel_first_norm_bound {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ w : Phase,
      (∫ y : Phase, ‖linearisedKernel 2 f s y w‖ ∂(vlasovMeasure f s)) ≤ C := by
  obtain ⟨Cψ, hCψ0, hCψ⟩ := pl_velocityScore_bounded hbase
  obtain ⟨CE, hCE0, hCE⟩ := pl_field_bounded hbase
  obtain ⟨CK, hCK0, hCK⟩ := pl_riesz_row_value_bound hbase
  refine ⟨Cψ * (CK + CE), mul_nonneg hCψ0 (add_nonneg hCK0 hCE0), fun s hs w => ?_⟩
  haveI : IsProbabilityMeasure (vlasovMeasure f s) := m10_vlasovMeasure_probability hbase hs
  have hT_int : Integrable (fun y : Phase => linearisedKernel 2 f s y w)
      (vlasovMeasure f s) := pl_linearisedKernel_integrable hbase hs w
  have hK_meas : Measurable (fun y : Phase =>
      ‖rieszKernel 2 (position y - position w)‖) := by
    have hc : Continuous (fun y : Phase => position y - position w) :=
      continuous_fst.sub continuous_const
    exact ((RieszChaos.Proofs.pr_rieszKernel_measurable 2).comp hc.measurable).norm
  have hK_int : Integrable (fun y : Phase =>
      ‖rieszKernel 2 (position y - position w)‖) (vlasovMeasure f s) := by
    have hF := (pl_force_integrable hbase hs (position w)).norm
    have hconst : Integrable (fun _ : Phase => ‖rieszField 2 f s (position w)‖)
        (vlasovMeasure f s) := integrable_const _
    refine (hF.add hconst).mono' hK_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have hKeq : ‖rieszKernel 2 (position y - position w)‖ =
        ‖rieszKernel 2 (position w - position y)‖ := by
      rw [show position y - position w = -(position w - position y) by abel,
        rieszKernel_neg, norm_neg]
    calc ‖rieszKernel 2 (position y - position w)‖
        = ‖rieszKernel 2 (position w - position y)‖ := hKeq
      _ = ‖(rieszKernel 2 (position w - position y) - rieszField 2 f s (position w)) +
            rieszField 2 f s (position w)‖ := by abel_nf
      _ ≤ ‖rieszKernel 2 (position w - position y) - rieszField 2 f s (position w)‖ +
            ‖rieszField 2 f s (position w)‖ := norm_add_le _ _
  have hpoint : ∀ y : Phase, ‖linearisedKernel 2 f s y w‖ ≤
      Cψ * (‖rieszKernel 2 (position y - position w)‖ + CE) := by
    intro y
    unfold linearisedKernel
    calc ‖⟪velocityScore f s y, linearisedForceKernel 2 f s y w⟫_ℝ‖
        = |⟪velocityScore f s y, linearisedForceKernel 2 f s y w⟫_ℝ| := rfl
      _ ≤ ‖velocityScore f s y‖ * ‖linearisedForceKernel 2 f s y w‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ Cψ * (‖rieszKernel 2 (position y - position w)‖ + CE) := by
          refine mul_le_mul (hCψ s hs y) ?_ (norm_nonneg _) hCψ0
          unfold linearisedForceKernel
          calc ‖rieszKernel 2 (position y - position w) -
                rieszField 2 f s (position y)‖
              ≤ ‖rieszKernel 2 (position y - position w)‖ +
                  ‖rieszField 2 f s (position y)‖ := norm_sub_le _ _
            _ ≤ ‖rieszKernel 2 (position y - position w)‖ + CE := by
                gcongr; exact hCE s hs (position y)
  have hmajor : Integrable (fun y : Phase =>
      Cψ * (‖rieszKernel 2 (position y - position w)‖ + CE)) (vlasovMeasure f s) :=
    (hK_int.add (integrable_const (μ := vlasovMeasure f s) CE)).const_mul Cψ
  have hKint_eq : (∫ y : Phase, ‖rieszKernel 2 (position y - position w)‖
      ∂(vlasovMeasure f s)) =
      ∫ y : Phase, ‖f s y‖ * ‖rieszKernel 2 (position w - position y)‖
        ∂(volume : Measure Phase) := by
    rw [pl_vlasov_integral hbase hs
      (fun y : Phase => ‖rieszKernel 2 (position y - position w)‖)]
    congr 1
    funext y
    rw [smul_eq_mul, show position y - position w = -(position w - position y) by abel,
      rieszKernel_neg, norm_neg, Real.norm_eq_abs,
      abs_of_nonneg (hbase.positive s hs y).le]
  calc ∫ y : Phase, ‖linearisedKernel 2 f s y w‖ ∂(vlasovMeasure f s)
      ≤ ∫ y : Phase, Cψ * (‖rieszKernel 2 (position y - position w)‖ + CE)
          ∂(vlasovMeasure f s) := integral_mono hT_int.norm hmajor hpoint
    _ = Cψ * ((∫ y : Phase, ‖rieszKernel 2 (position y - position w)‖
            ∂(vlasovMeasure f s)) + CE) := by
        rw [integral_const_mul, integral_add hK_int (integrable_const CE),
          integral_const]
        simp
    _ ≤ Cψ * (CK + CE) := by
        refine mul_le_mul_of_nonneg_left ?_ hCψ0
        rw [hKint_eq]
        have h1 := hCK s hs (position w)
        linarith


/-- Second-variable mean of `C_s` vanishes under `μ_s`. -/
theorem m10C_mean_second {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {a : ℝ → Phase → ℝ} {A : ℝ}
    (hA : IsCbOneBound (a s) A) :
    ∫ w : Phase, m10C f Φ s a w ∂(vlasovMeasure f s) = 0 := by
  haveI : IsProbabilityMeasure (vlasovMeasure f s) := m10_vlasovMeasure_probability hbase hs
  simp_rw [m10C_eq_phys_vlasov hbase hframe hs a]
  let F : Phase → Phase → ℝ :=
    fun w y => linearisedKernel 2 f s y w * a s (Φ 0 s y)
  have hmeasA : Measurable (fun y : Phase => a s (Φ 0 s y)) :=
    hA.2.1.continuous.measurable.comp (bp_flow_back_contDiff hframe hs).continuous.measurable
  have hA_bound : ∀ y : Phase, |a s (Φ 0 s y)| ≤ A := by
    intro y
    have h := hA.2.2 (Φ 0 s y)
    have hnn : 0 ≤ ‖fderiv ℝ (a s) (Φ 0 s y)‖ := norm_nonneg _
    linarith
  have hA0 : 0 ≤ A := hA.1
  have hmeasT := m10_linearisedKernel_joint_measurable hbase hs
  have hmeasF : Measurable (Function.uncurry F) := by
    have hTcomp := m10_linearisedKernel_joint_measurable_swap hbase hs
    have hAcomp : Measurable (fun p : Phase × Phase => a s (Φ 0 s p.2)) :=
      hmeasA.comp measurable_snd
    exact hTcomp.mul hAcomp
  obtain ⟨Crow, hCrow0, hCrow⟩ := m10_linearisedKernel_first_norm_bound hbase
  have hF_int_y : ∀ w : Phase, Integrable (fun y : Phase => F w y)
      (vlasovMeasure f s) := by
    intro w
    have hT_int := pl_linearisedKernel_integrable hbase hs w
    refine hT_int.mul_bdd (c := A) hmeasA.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact hA_bound y
  have hnorm_int_bound : ∀ w : Phase,
      (∫ y : Phase, ‖F w y‖ ∂(vlasovMeasure f s)) ≤ A * Crow := by
    intro w
    have hT_int := pl_linearisedKernel_integrable hbase hs w
    have hbound : ∀ y : Phase, ‖F w y‖ ≤ A * ‖linearisedKernel 2 f s y w‖ := by
      intro y
      have h := hA_bound y
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have hT0 : 0 ≤ |linearisedKernel 2 f s y w| := abs_nonneg _
      nlinarith
    calc ∫ y : Phase, ‖F w y‖ ∂(vlasovMeasure f s)
        ≤ ∫ y : Phase, A * ‖linearisedKernel 2 f s y w‖
            ∂(vlasovMeasure f s) :=
          integral_mono (hF_int_y w).norm (hT_int.norm.const_mul A) hbound
      _ = A * (∫ y : Phase, ‖linearisedKernel 2 f s y w‖
            ∂(vlasovMeasure f s)) := integral_const_mul A _
      _ ≤ A * Crow := mul_le_mul_of_nonneg_left (hCrow s hs w) hA0
  have hmeas_int_s : StronglyMeasurable (fun w : Phase =>
      ∫ y : Phase, ‖Function.uncurry F (w, y)‖ ∂(vlasovMeasure f s)) :=
    hmeasF.norm.stronglyMeasurable.integral_prod_right'
  have hintF : Integrable (Function.uncurry F)
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
    rw [integrable_prod_iff hmeasF.aestronglyMeasurable]
    constructor
    · exact Filter.Eventually.of_forall hF_int_y
    · refine Integrable.mono' (integrable_const (μ := vlasovMeasure f s) (A * Crow))
        hmeas_int_s.measurable.aestronglyMeasurable ?_
      filter_upwards with w
      rw [Real.norm_eq_abs,
        abs_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
      simpa [Function.uncurry] using hnorm_int_bound w
  have hswap := integral_integral_swap (f := F) hintF
  rw [hswap]
  have hinner : ∀ y : Phase, (∫ w : Phase, F w y ∂(vlasovMeasure f s)) = 0 := by
    intro y
    simp only [F]
    rw [integral_mul_const, m10_linearisedKernel_mean_second hbase hs y]
    simp
  simp_rw [hinner]
  simp


lemma m10_force_measurable_second {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (z' : Phase) :
    Measurable (fun z : Phase => linearisedForceKernel 2 f s z z') := by
  have hcomp := (m10_force_measurable_pos h hs z').comp
    (measurable_fst : Measurable fun z : Phase => z.1)
  have hEq : (fun z : Phase => linearisedForceKernel 2 f s z z') =
      fun z : Phase => linearisedForceKernel 2 f s (z.1, (0 : Pos)) z' := by
    funext z
    rfl
  rw [hEq]
  exact hcomp

lemma m10B_integrable_first {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {a : ℝ → Phase → ℝ} {A : ℝ}
    (hA : IsCbOneBound (a s) A) (z' : Phase) :
    Integrable (fun z : Phase => m10B f Φ s a z z') (vlasovMeasure f s) := by
  obtain ⟨M, hM0, hM⟩ := m10A_fderiv_bound hbase hframe
  have hforce := m10_force_vlasov_integrable hbase hs z'
  have hmforce := m10_force_measurable_second hbase hs z'
  have hmfderiv : Measurable (fun z : Phase => fderiv ℝ (m10A a Φ s) z) :=
    measurable_fderiv ℝ (m10A a Φ s)
  have hmB : AEStronglyMeasurable (fun z : Phase => m10B f Φ s a z z')
      (vlasovMeasure f s) := by
    have hev : Continuous (fun p : (Phase →L[ℝ] ℝ) × Pos =>
        p.1 ((0 : Pos), p.2)) :=
      (continuous_fst.clm_apply
        (continuous_const.prodMk continuous_snd))
    have hmeas : Measurable (fun z : Phase =>
        (fderiv ℝ (m10A a Φ s) z, linearisedForceKernel 2 f s z z')) :=
      hmfderiv.prodMk hmforce
    exact (hev.measurable.comp hmeas).aestronglyMeasurable
  have hA0 : 0 ≤ A := hA.1
  have hMA : 0 ≤ M * A := mul_nonneg hM0 hA0
  refine (hforce.const_mul (M * A)).mono' hmB (Filter.Eventually.of_forall fun z => ?_)
  have hle : ‖m10B f Φ s a z z'‖ ≤
      ‖fderiv ℝ (m10A a Φ s) z‖ * ‖linearisedForceKernel 2 f s z z'‖ := by
    unfold m10B
    let dir : Phase := ((0 : Pos), linearisedForceKernel 2 f s z z')
    have hnorm : ‖dir‖ = ‖linearisedForceKernel 2 f s z z'‖ := by
      simp [dir, Prod.norm_def]
    calc ‖fderiv ℝ (m10A a Φ s) z dir‖
        ≤ ‖fderiv ℝ (m10A a Φ s) z‖ * ‖dir‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (m10A a Φ s) z‖ *
            ‖linearisedForceKernel 2 f s z z'‖ := by rw [hnorm]
  calc ‖m10B f Φ s a z z'‖
      ≤ ‖fderiv ℝ (m10A a Φ s) z‖ * ‖linearisedForceKernel 2 f s z z'‖ := hle
    _ ≤ (M * A) * ‖linearisedForceKernel 2 f s z z'‖ :=
        mul_le_mul_of_nonneg_right (hM s hs a A hA z) (norm_nonneg _)

lemma m10B_integrable_second {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {a : ℝ → Phase → ℝ} {A : ℝ}
    (hA : IsCbOneBound (a s) A) (z : Phase) :
    Integrable (fun z' : Phase => m10B f Φ s a z z') (vlasovMeasure f s) := by
  have hforce : Integrable (fun z' : Phase => linearisedForceKernel 2 f s z z')
      (vlasovMeasure f s) := by
    have hF := pl_force_integrable hbase hs (position z)
    refine hF.congr (Filter.Eventually.of_forall fun z' => ?_)
    rfl
  let L : Pos →L[ℝ] ℝ :=
    (fderiv ℝ (m10A a Φ s) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)
  have hLint : Integrable (fun z' : Phase => L (linearisedForceKernel 2 f s z z'))
      (vlasovMeasure f s) :=
    L.integrable_comp hforce
  refine hLint.congr (Filter.Eventually.of_forall fun z' => ?_)
  simp [m10B, L, ContinuousLinearMap.comp_apply]

/-- The paper's pair kernel `H_s` is separately centred with respect to
`vlasovMeasure f s`. -/
theorem m10_H_separatelyCentred {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : PathLossProfile T f) (hframe : IsVlasovFrame 2 T f Φ) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {a : ℝ → Phase → ℝ} {A : ℝ}
    (hA : IsCbOneBound (a s) A) :
    IsSeparatelyCentredKernel (vlasovMeasure f s) (m10H f Φ s a) := by
  haveI : IsProbabilityMeasure (vlasovMeasure f s) := m10_vlasovMeasure_probability hbase hs
  constructor
  · intro z
    have hBint := m10B_integrable_second hbase hframe hs hA z
    have hCint := m10C_integrable hbase hframe hs hA
    have hsum : ∫ z' : Phase, m10H f Φ s a z z' ∂(vlasovMeasure f s) =
        (∫ z' : Phase, m10B f Φ s a z z' ∂(vlasovMeasure f s)) +
          (∫ z' : Phase, m10C f Φ s a z' ∂(vlasovMeasure f s)) := by
      simp only [m10H]
      exact integral_add hBint hCint
    rw [hsum, m10B_mean_second hbase hframe hs hA z, m10C_mean_second hbase hframe hs hA]
    simp
  · intro z'
    have hBint := m10B_integrable_first hbase hframe hs hA z'
    have hCint : Integrable (fun _z : Phase => m10C f Φ s a z') (vlasovMeasure f s) :=
      integrable_const (μ := vlasovMeasure f s) (m10C f Φ s a z')
    have hsum : ∫ z : Phase, m10H f Φ s a z z' ∂(vlasovMeasure f s) =
        (∫ z : Phase, m10B f Φ s a z z' ∂(vlasovMeasure f s)) +
          (∫ z : Phase, m10C f Φ s a z' ∂(vlasovMeasure f s)) := by
      simp only [m10H]
      exact integral_add hBint hCint
    rw [hsum, m10_first_mean_B hbase hframe hs hA z']
    simp


/-- Uniform rapid-decay bound for the spatial density of a `PathLossProfile`. -/
lemma m10_spatialDensity_bound {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f) :
    ∃ Cρ : ℝ, 0 ≤ Cρ ∧ ∀ s ∈ profileTimeInterval T, ∀ x : Pos,
      0 ≤ spatialDensity f s x ∧
        spatialDensity f s x ≤ Cρ * (1 + ‖x‖) ^ (-(4 : ℝ)) := by
  obtain ⟨Cv, hCv0, hCv⟩ := pl_decay_value hbase
  let W : Pos → ℝ := fun v => (1 + ‖v‖) ^ (-(4 : ℝ))
  have hWint : Integrable W (volume : Measure Pos) :=
    integrable_one_add_norm (μ := (volume : Measure Pos)) (r := 4) (by simp; norm_num)
  let Cρ : ℝ := Cv * 2 ^ 8 * (∫ v : Pos, W v)
  have hCρ0 : 0 ≤ Cρ := by
    have hI0 : 0 ≤ ∫ v : Pos, W v := integral_nonneg fun v =>
      Real.rpow_nonneg (by positivity) _
    positivity
  refine ⟨Cρ, hCρ0, fun s hs x => ?_⟩
  have hslice : Integrable (fun v : Pos => f s (x, v)) (volume : Measure Pos) :=
    hbase.classical.spatialDensity_integrable s hs x
  have hnn : ∀ v : Pos, 0 ≤ f s (x, v) := fun v => (hbase.positive s hs (x, v)).le
  constructor
  · exact integral_nonneg fun v => hnn v
  have hbound : ∀ v : Pos, f s (x, v) ≤
      (Cv * 2 ^ 8 * (1 + ‖x‖) ^ (-(4 : ℝ))) * W v := by
    intro v
    have hdec := hCv s hs (x, v)
    have hjb := RieszChaos.Proofs.pr_jb_pow_bound (x, v)
    have hpos : 0 ≤ f s (x, v) := hnn v
    have hfnorm : ‖f s (x, v)‖ = f s (x, v) := Real.norm_of_nonneg hpos
    have hstep : f s (x, v) ≤ Cv * (2 ^ 8 * ((1 + ‖x‖) ^ (-(4 : ℝ)) *
        (1 + ‖v‖) ^ (-(4 : ℝ)))) := by
      calc f s (x, v) = ‖f s (x, v)‖ := hfnorm.symm
        _ ≤ Cv * japaneseBracket (x, v) ^ (-(8 : ℝ)) := hdec
        _ ≤ Cv * (2 ^ 8 * ((1 + ‖x‖) ^ (-(4 : ℝ)) *
              (1 + ‖v‖) ^ (-(4 : ℝ)))) := by
            gcongr
    calc f s (x, v) ≤ Cv * (2 ^ 8 * ((1 + ‖x‖) ^ (-(4 : ℝ)) *
          (1 + ‖v‖) ^ (-(4 : ℝ)))) := hstep
      _ = (Cv * 2 ^ 8 * (1 + ‖x‖) ^ (-(4 : ℝ))) * W v := by
          simp [W]; ring
  calc spatialDensity f s x = ∫ v : Pos, f s (x, v) := rfl
    _ ≤ ∫ v : Pos, (Cv * 2 ^ 8 * (1 + ‖x‖) ^ (-(4 : ℝ))) * W v :=
        integral_mono hslice (hWint.const_mul _) hbound
    _ = (Cv * 2 ^ 8 * (1 + ‖x‖) ^ (-(4 : ℝ))) * (∫ v : Pos, W v) :=
        integral_const_mul _ _
    _ = Cρ * (1 + ‖x‖) ^ (-(4 : ℝ)) := by
        simp [Cρ]; ring


lemma m10_spatialDensity_measurable {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Measurable (spatialDensity f s) := by
  have hf : StronglyMeasurable (f s) :=
    (hbase.contDiff_two s hs).continuous.stronglyMeasurable
  have h : StronglyMeasurable (fun x : Pos =>
      ∫ v : Pos, f s (x, v) ∂(volume : Measure Pos)) :=
    hf.integral_prod_right' (ν := (volume : Measure Pos))
  change Measurable (fun x : Pos => ∫ v : Pos, f s (x, v) ∂(volume : Measure Pos))
  exact h.measurable

lemma m10_spatialDensity_integrable {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    Integrable (spatialDensity f s) (volume : Measure Pos) := by
  obtain ⟨Cρ, hCρ0, hρ⟩ := m10_spatialDensity_bound hbase
  haveI : (volume : Measure Pos).IsAddHaarMeasure := inferInstance
  have hW : Integrable (fun x : Pos => (1 + ‖x‖) ^ (-(4 : ℝ)))
      (volume : Measure Pos) :=
    integrable_one_add_norm (μ := (volume : Measure Pos)) (r := 4) (by simp; norm_num)
  have hmeas := m10_spatialDensity_measurable hbase hs
  refine (hW.const_mul Cρ).mono' hmeas.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hρ s hs x).1]
  exact (hρ s hs x).2

lemma m10_spatialDensity_integral_one {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    ∫ x : Pos, spatialDensity f s x = 1 := by
  have hI : Integrable (f s) (volume : Measure Phase) := hbase.classical.integrable s hs
  have hI' : Integrable (fun z : Phase => f s z)
      ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    simpa only [Measure.volume_eq_prod] using hI
  have hprod := integral_prod (fun z : Phase => f s z) hI'
  calc ∫ x : Pos, spatialDensity f s x
      = ∫ x : Pos, ∫ v : Pos, f s (x, v) := rfl
    _ = ∫ z : Phase, f s z ∂((volume : Measure Pos).prod (volume : Measure Pos)) :=
        hprod.symm
    _ = ∫ z : Phase, f s z ∂(volume : Measure Phase) := by
        rw [Measure.volume_eq_prod]
    _ = 1 := pathLoss_integral_one_proof hbase hs

/-- The local ball integral of `|K|^p` in `Pos = ℝ³`. -/
noncomputable def m10KernelBall (p : ℝ) : ℝ :=
  ∫ u in Metric.ball (0 : Pos) 1, ‖rieszKernel 2 u‖ ^ p ∂(volume : Measure Pos)

lemma m10KernelBall_nonneg (p : ℝ) : 0 ≤ m10KernelBall p :=
  integral_nonneg fun u => Real.rpow_nonneg (norm_nonneg _) _

lemma m10_kernel_ball_integrableOn {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p < 3 / 2) :
    IntegrableOn (fun u : Pos => ‖rieszKernel 2 u‖ ^ p) (Metric.ball (0 : Pos) 1)
      (volume : Measure Pos) := by
  haveI : (volume : Measure Pos).IsAddHaarMeasure := inferInstance
  have hfin : Module.finrank ℝ Pos = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    rw [finrank_euclideanSpace]
    simp
  have hα : 2 * p < (Module.finrank ℝ Pos : ℝ) := by
    have hf3 : (Module.finrank ℝ Pos : ℝ) = 3 := by exact_mod_cast hfin
    rw [hf3]
    linarith
  have hmeas : AEStronglyMeasurable (fun u : Pos => ‖rieszKernel 2 u‖ ^ p)
      (volume : Measure Pos) :=
    (((RieszChaos.Proofs.pr_rieszKernel_measurable 2).norm).pow_const p).aestronglyMeasurable
  refine integrableOn_ball_of_norm_le_rpow (E := Pos) (F := ℝ) (f := fun u : Pos =>
    ‖rieszKernel 2 u‖ ^ p) (C := 1) (α := 2 * p) (r := 1) ?_ ?_ ?_ ?_
  · rw [hfin]; norm_num
  · exact hα
  · refine Filter.Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hK := bp_norm_rieszKernel_le u
    have hpow : ‖rieszKernel 2 u‖ ^ p ≤ (‖u‖ ^ (-2 : ℝ)) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) hK hp0
    calc ‖rieszKernel 2 u‖ ^ p ≤ (‖u‖ ^ (-2 : ℝ)) ^ p := hpow
      _ = ‖u‖ ^ (-(2 * p)) := by
          rw [← Real.rpow_mul (norm_nonneg u)]
          congr 1; ring
      _ = 1 * ‖u‖ ^ (-(2 * p)) := (one_mul _).symm
  · exact hmeas

lemma m10_kernel_ball_shift {p : ℝ} (x : Pos) :
    (∫ y in Metric.ball x 1, ‖rieszKernel 2 (x - y)‖ ^ p ∂(volume : Measure Pos)) =
      m10KernelBall p := by
  haveI : (volume : Measure Pos).IsAddHaarMeasure := inferInstance
  let f : Pos → ℝ := fun u => ‖rieszKernel 2 u‖ ^ p
  have hmp : MeasurePreserving (fun y : Pos => x - y) volume volume :=
    Measure.measurePreserving_sub_left volume x
  have emb : MeasurableEmbedding (fun y : Pos => x - y) :=
    (Homeomorph.subLeft x).measurableEmbedding
  have hpre : (fun y : Pos => x - y) ⁻¹' (Metric.ball (0 : Pos) 1) = Metric.ball x 1 := by
    ext y
    simp [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  have h := hmp.setIntegral_preimage_emb emb f (Metric.ball (0 : Pos) 1)
  rw [hpre] at h
  simpa [f, m10KernelBall] using h


/-- Integrability and integration of a position-only function against `μ_s`,
reduced to the spatial marginal `ρ_s`. -/
lemma m10_position_only {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) {G : Pos → ℝ} (hG : Measurable G)
    (hInt : Integrable (fun x : Pos => spatialDensity f s x * ‖G x‖)
      (volume : Measure Pos)) :
    Integrable (fun z : Phase => G (position z)) (vlasovMeasure f s) ∧
    (∫ z : Phase, G (position z) ∂(vlasovMeasure f s)) =
      ∫ x : Pos, spatialDensity f s x * G x ∂(volume : Measure Pos) := by
  have hslice : ∀ x : Pos, Integrable (fun v : Pos => f s (x, v))
      (volume : Measure Pos) := fun x => hbase.classical.spatialDensity_integrable s hs x
  have hf_meas : Measurable (f s) := (hbase.contDiff_two s hs).continuous.measurable
  have hm_fun : Measurable (fun z : Phase => f s z * G (position z)) :=
    hf_meas.mul (hG.comp measurable_fst)
  have hInt_prod : Integrable (fun z : Phase => f s z * G (position z))
      ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    rw [integrable_prod_iff hm_fun.aestronglyMeasurable]
    constructor
    · refine Filter.Eventually.of_forall fun x => ?_
      exact (hslice x).mul_const (G x)
    · have hnorm : (fun x : Pos => ∫ v : Pos,
            ‖f s (x, v) * G (position (x, v))‖ ∂(volume : Measure Pos)) =
          fun x : Pos => spatialDensity f s x * ‖G x‖ := by
        funext x
        have heq : (fun v : Pos => ‖f s (x, v) * G (position (x, v))‖) =
            fun v : Pos => f s (x, v) * ‖G x‖ := by
          funext v
          simp only [position]
          rw [norm_mul, Real.norm_of_nonneg (hbase.positive s hs (x, v)).le,
            Real.norm_eq_abs]
        rw [heq, integral_mul_const]
        unfold spatialDensity
        rw [mul_comm]
      rw [hnorm]
      exact hInt
  have hvol : Integrable (fun z : Phase => f s z • G (position z))
      (volume : Measure Phase) := by
    rw [Measure.volume_eq_prod]
    simpa [smul_eq_mul] using hInt_prod
  have hint_mu : Integrable (fun z : Phase => G (position z)) (vlasovMeasure f s) :=
    (pl_vlasov_integrable hbase hs (fun z : Phase => G (position z))).2 hvol
  constructor
  · exact hint_mu
  · rw [pl_vlasov_integral hbase hs (fun z : Phase => G (position z))]
    rw [Measure.volume_eq_prod]
    have hvol' : Integrable (fun z : Phase => f s z • G (position z))
        ((volume : Measure Pos).prod (volume : Measure Pos)) := by
      simpa [smul_eq_mul] using hInt_prod
    rw [integral_prod _ hvol']
    congr 1
    funext x
    simp only [smul_eq_mul, position]
    rw [integral_mul_const]
    unfold spatialDensity
    rw [mul_comm]



lemma m10_kernel_slice_ball_integrable {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p < 3 / 2) (x : Pos) {Cρ : ℝ}
    (hCρ0 : 0 ≤ Cρ)
    (hρ : ∀ y : Pos, 0 ≤ spatialDensity f s y ∧
      spatialDensity f s y ≤ Cρ * (1 + ‖y‖) ^ (-(4 : ℝ))) :
    IntegrableOn (fun y : Pos =>
      spatialDensity f s y * ‖rieszKernel 2 (x - y)‖ ^ p)
      (Metric.ball x 1) (volume : Measure Pos) := by
  haveI : (volume : Measure Pos).IsAddHaarMeasure := inferInstance
  have hρmeas := m10_spatialDensity_measurable hbase hs
  let B : Set Pos := Metric.ball x 1
  have hBmeas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hKmeas : Measurable (fun y : Pos => ‖rieszKernel 2 (x - y)‖ ^ p) :=
    (((RieszChaos.Proofs.pr_rieszKernel_measurable 2).comp
      (measurable_const.sub measurable_id)).norm).pow_const p
  have hKball0 : IntegrableOn (fun u : Pos => ‖rieszKernel 2 u‖ ^ p)
      (Metric.ball (0 : Pos) 1) (volume : Measure Pos) :=
    m10_kernel_ball_integrableOn hp0 hp2
  have hmp : MeasurePreserving (fun y : Pos => x - y) volume volume :=
    Measure.measurePreserving_sub_left volume x
  have emb : MeasurableEmbedding (fun y : Pos => x - y) :=
    (Homeomorph.subLeft x).measurableEmbedding
  have hpre : (fun y : Pos => x - y) ⁻¹' (Metric.ball (0 : Pos) 1) = B := by
    ext y
    simp [B, Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  have hKball : IntegrableOn (fun y : Pos => ‖rieszKernel 2 (x - y)‖ ^ p) B
      (volume : Measure Pos) := by
    have h := hmp.integrableOn_comp_preimage emb
      (f := fun u : Pos => ‖rieszKernel 2 u‖ ^ p)
      (s := Metric.ball (0 : Pos) 1)
    rw [hpre] at h
    exact h.2 hKball0
  have hbound : ∀ᵐ y : Pos ∂(volume : Measure Pos).restrict B,
      ‖spatialDensity f s y * ‖rieszKernel 2 (x - y)‖ ^ p‖ ≤
        Cρ * ‖rieszKernel 2 (x - y)‖ ^ p := by
    refine Filter.Eventually.of_forall (fun y => ?_)
    have hK0 : 0 ≤ ‖rieszKernel 2 (x - y)‖ ^ p :=
      Real.rpow_nonneg (norm_nonneg _) _
    have hρ0 : 0 ≤ spatialDensity f s y := (hρ y).1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hρ0 hK0)]
    have hW1 : (1 + ‖y‖) ^ (-(4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by norm_num)
    have hρle : spatialDensity f s y ≤ Cρ := by
      calc spatialDensity f s y ≤ Cρ * (1 + ‖y‖) ^ (-(4 : ℝ)) := (hρ y).2
        _ ≤ Cρ * 1 := mul_le_mul_of_nonneg_left hW1 hCρ0
        _ = Cρ := mul_one _
    exact mul_le_mul_of_nonneg_right hρle hK0
  change Integrable (fun y : Pos =>
    spatialDensity f s y * ‖rieszKernel 2 (x - y)‖ ^ p) ((volume : Measure Pos).restrict B)
  exact Integrable.mono' (hKball.const_mul Cρ)
    ((hρmeas.mul hKmeas).aestronglyMeasurable) hbound

lemma m10_kernel_slice_compl_integrable {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p < 3 / 2) (x : Pos) {Cρ : ℝ}
    (hCρ0 : 0 ≤ Cρ)
    (hρ : ∀ y : Pos, 0 ≤ spatialDensity f s y ∧
      spatialDensity f s y ≤ Cρ * (1 + ‖y‖) ^ (-(4 : ℝ))) :
    IntegrableOn (fun y : Pos =>
      spatialDensity f s y * ‖rieszKernel 2 (x - y)‖ ^ p)
      (Metric.ball x 1)ᶜ (volume : Measure Pos) := by
  have hρmeas := m10_spatialDensity_measurable hbase hs
  have hρint := m10_spatialDensity_integrable hbase hs
  let B : Set Pos := Metric.ball x 1
  have hBmeas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hKmeas : Measurable (fun y : Pos => ‖rieszKernel 2 (x - y)‖ ^ p) :=
    (((RieszChaos.Proofs.pr_rieszKernel_measurable 2).comp
      (measurable_const.sub measurable_id)).norm).pow_const p
  have hbound : ∀ᵐ y : Pos ∂(volume : Measure Pos).restrict Bᶜ,
      ‖spatialDensity f s y * ‖rieszKernel 2 (x - y)‖ ^ p‖ ≤
        spatialDensity f s y := by
    filter_upwards [ae_restrict_mem hBmeas.compl] with y hy
    have hdist : 1 ≤ ‖x - y‖ := by
      have hnot : ¬ dist y x < 1 := by simpa [B, Metric.mem_ball] using hy
      have h1 : 1 ≤ dist y x := le_of_not_gt hnot
      simpa [dist_eq_norm, norm_sub_rev] using h1
    have hK0 : 0 ≤ ‖rieszKernel 2 (x - y)‖ ^ p :=
      Real.rpow_nonneg (norm_nonneg _) _
    have hρ0 : 0 ≤ spatialDensity f s y := (hρ y).1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hρ0 hK0)]
    have hKn : ‖rieszKernel 2 (x - y)‖ ≤ 1 := by
      calc ‖rieszKernel 2 (x - y)‖ ≤ ‖x - y‖ ^ (-2 : ℝ) := bp_norm_rieszKernel_le _
        _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hdist (by norm_num)
    have hKp : ‖rieszKernel 2 (x - y)‖ ^ p ≤ 1 :=
      Real.rpow_le_one (norm_nonneg _) hKn hp0
    calc spatialDensity f s y * ‖rieszKernel 2 (x - y)‖ ^ p
        ≤ spatialDensity f s y * 1 := mul_le_mul_of_nonneg_left hKp hρ0
      _ = spatialDensity f s y := mul_one _
  change Integrable (fun y : Pos =>
    spatialDensity f s y * ‖rieszKernel 2 (x - y)‖ ^ p) ((volume : Measure Pos).restrict Bᶜ)
  exact Integrable.mono' (hρint.integrableOn (s := Bᶜ))
    ((hρmeas.mul hKmeas).aestronglyMeasurable) hbound

end

end RieszChaos.ProofsB
