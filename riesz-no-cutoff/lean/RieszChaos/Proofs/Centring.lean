module

public import RieszChaos.Proofs.Mass
public import RieszChaos.Setting.Linearised
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Separate centring of the linearised kernels (task 2)

Helpers for the centring of the physical kernels with respect to `f_t dz`:
conversion of the density integral, the Fubini identity
`∫ f_t(z') K(x - x') dz' = E_t(x)` (with integrability from `field_integrable`),
and the mean in the second variable `z'` (TeX 176–180, 380–382).
-/

@[expose] public section

namespace RieszChaos.Proofs

open MeasureTheory Topology Set
open scoped InnerProduct InnerProductSpace

/-- Measurability of the density `ofReal (f_t z)`. -/
theorem pr_density_measurable {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (fun z : Phase => ENNReal.ofReal (f t z)) :=
  ((h.schwartz.contDiff t ht).continuous.measurable).ennreal_ofReal

/-- Integrals against `f_t dz` are integrals of `f_t • g` (Lebesgue). -/
theorem pr_vlasov_integral {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (g : Phase → E) :
    ∫ z, g z ∂(vlasovMeasure f t) = ∫ z, f t z • g z ∂(volume : Measure Phase) := by
  unfold vlasovMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (pr_density_measurable h ht)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top) g]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (h.positive t ht z).le]

/-- Integrability with respect to `f_t dz` is integrability of `f_t • g`. -/
theorem pr_vlasov_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : Phase → E) :
    Integrable g (vlasovMeasure f t) ↔ Integrable (fun z => f t z • g z) (volume : Measure Phase) := by
  unfold vlasovMeasure
  rw [integrable_withDensity_iff_integrable_smul' (pr_density_measurable h ht)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  have e : (fun z => (ENNReal.ofReal (f t z)).toReal • g z) = fun z => f t z • g z :=
    funext fun z => by rw [ENNReal.toReal_ofReal (h.positive t ht z).le]
  rw [e]

/-- Measurability of the (total) Riesz kernel. -/
theorem pr_rieszKernel_measurable (α : ℝ) : Measurable (rieszKernel α) := by
  unfold rieszKernel
  exact Measurable.ite (measurableSet_singleton (0 : Pos))
    measurable_const
    ((measurable_norm.pow_const _).smul measurable_id)

/-- The spatial density is nonnegative. -/
theorem pr_spatialDensity_nonneg {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (y : Pos) :
    0 ≤ spatialDensity f t y :=
  integral_nonneg fun v => (h.positive t ht (y, v)).le

/-- Integrability of `z' ↦ f_t(z') K(x - x')` on phase space, from the integrability of the
Riesz convolution `field_integrable` (Tonelli on the velocity variable). -/
theorem pr_riesz_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    Integrable (fun z : Phase => f t z • rieszKernel α (x - z.1)) (volume : Measure Phase) := by
  have hF : Measurable (fun z : Phase => f t z • rieszKernel α (x - z.1)) :=
    ((h.schwartz.contDiff t ht).continuous.measurable).smul
      ((pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst))
  rw [Measure.volume_eq_prod, integrable_prod_iff hF.aestronglyMeasurable]
  constructor
  · exact Filter.Eventually.of_forall fun y =>
      (h.classical.spatialDensity_integrable t ht y).smul_const (rieszKernel α (x - y))
  · have hfield := (h.classical.field_integrable t ht x).norm
    refine hfield.congr (Filter.Eventually.of_forall fun y => ?_)
    have hρ := pr_spatialDensity_nonneg h ht y
    calc ‖spatialDensity f t y • rieszKernel α (x - y)‖
        = spatialDensity f t y * ‖rieszKernel α (x - y)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hρ]
      _ = ∫ v : Pos, ‖f t (y, v) • rieszKernel α (x - y)‖ := by
          rw [spatialDensity, ← integral_mul_const]
          congr 1
          funext v
          rw [norm_smul, Real.norm_of_nonneg (h.positive t ht (y, v)).le]

/-- Fubini identity: `∫ f_t(z') K(x - x'_1) dz' = E_t(x)` (TeX 90, 176–180). -/
theorem pr_riesz_fubini {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    ∫ z : Phase, f t z • rieszKernel α (x - z.1) = rieszField α f t x := by
  have hint := pr_riesz_integrable h ht x
  rw [Measure.volume_eq_prod, integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hint)]
  unfold rieszField
  congr 1
  funext y
  show ∫ v : Pos, f t (y, v) • rieszKernel α (x - y) = spatialDensity f t y • rieszKernel α (x - y)
  rw [spatialDensity, integral_smul_const]

/-- Mean in the second variable of the physical linearised kernel: the `z'` integral
against `f_t dz'` vanishes (TeX 176–180, definition `E_t = K * ρ_t`). -/
theorem pr_linearised_mean_second {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    ∫ z' : Phase, (rieszKernel α (x - z'.1) - rieszField α f t x) ∂(vlasovMeasure f t) = 0 := by
  have hK : Integrable (fun z' : Phase => rieszKernel α (x - z'.1) - rieszField α f t x)
      (vlasovMeasure f t) := by
    rw [pr_vlasov_integrable h ht]
    have e : (fun z' : Phase => f t z' • (rieszKernel α (x - z'.1) - rieszField α f t x)) =
        fun z' => f t z' • rieszKernel α (x - z'.1) - f t z' • rieszField α f t x := by
      funext z'; rw [smul_sub]
    rw [e]
    exact (pr_riesz_integrable h ht x).sub ((h.classical.integrable t ht).smul_const _)
  rw [pr_vlasov_integral h ht]
  have e : (fun z' : Phase => f t z' • (rieszKernel α (x - z'.1) - rieszField α f t x)) =
      fun z' => f t z' • rieszKernel α (x - z'.1) - f t z' • rieszField α f t x := by
    funext z'; rw [smul_sub]
  rw [e, integral_sub (pr_riesz_integrable h ht x) ((h.classical.integrable t ht).smul_const _),
    pr_riesz_fubini h ht x, integral_smul_const, pr_mass_one h t ht, one_smul, sub_self]

/-- `⟨z⟩^{-8} ≤ 2^8 (1+‖x‖)^{-4} (1+‖v‖)^{-4}` for `z = (x,v)`. -/
theorem pr_jb_pow_bound (z : Phase) :
    japaneseBracket z ^ (-(8 : ℝ)) ≤
      2 ^ 8 * ((1 + ‖z.1‖) ^ (-(4 : ℝ)) * (1 + ‖z.2‖) ^ (-(4 : ℝ))) := by
  have hs := pr_jb_ge z
  have hs1 := pr_jb_one_le z
  set s := japaneseBracket z with hsdef
  have hsp : 0 < s := by linarith
  have ha : 0 < 1 + ‖z.1‖ := by positivity
  have hb : 0 < 1 + ‖z.2‖ := by positivity
  have h1 : 1 + ‖z.1‖ ≤ 2 * s := by
    have := norm_snd_le z; have := norm_fst_le z; have := norm_nonneg z
    have : ‖z.1‖ ≤ ‖z‖ := norm_fst_le z
    linarith
  have h2 : 1 + ‖z.2‖ ≤ 2 * s := by
    have : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
    have := norm_nonneg z
    linarith
  have hab : (1 + ‖z.1‖) * (1 + ‖z.2‖) ≤ (2 * s) * (2 * s) :=
    mul_le_mul h1 h2 hb.le (by linarith)
  have hP : 0 < ((1 + ‖z.1‖) * (1 + ‖z.2‖)) ^ 4 := by positivity
  have hQ : ((1 + ‖z.1‖) * (1 + ‖z.2‖)) ^ 4 ≤ 2 ^ 8 * s ^ 8 := by
    have := pow_le_pow_left₀ (by positivity) hab 4
    calc ((1 + ‖z.1‖) * (1 + ‖z.2‖)) ^ 4 ≤ ((2 * s) * (2 * s)) ^ 4 := this
      _ = 2 ^ 8 * s ^ 8 := by ring
  rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num, pr_rpow_neg_nat hsp 8,
    show (-(4 : ℝ)) = -((4 : ℕ) : ℝ) by norm_num, pr_rpow_neg_nat ha 4,
    pr_rpow_neg_nat hb 4]
  have hinv := inv_anti₀ hP hQ
  have e1 : (s ^ 8)⁻¹ = 2 ^ 8 * (2 ^ 8 * s ^ 8)⁻¹ := by
    field_simp
  have e2 : ((1 + ‖z.1‖) ^ 4)⁻¹ * ((1 + ‖z.2‖) ^ 4)⁻¹ =
      (((1 + ‖z.1‖) * (1 + ‖z.2‖)) ^ 4)⁻¹ := by
    rw [mul_pow, mul_inv]
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left hinv (by norm_num)

/-- Score identity: `f_t(z) ⟪ψ_t(z), w⟫ = ∂_v f_t(z)[w]`, i.e. `f_t ψ_t = ∇_v f_t`
(TeX 111–112, `ψ_t = ∇_v log f_t` with `f_t > 0`). -/
theorem pr_score_inner {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) (w : Pos) :
    f t z * ⟪velocityScore f t z, w⟫_ℝ = fderiv ℝ (f t) z (0, w) := by
  have hne : f t z ≠ 0 := (h.positive t ht z).ne'
  have hd : Differentiable ℝ (f t) := (h.schwartz.contDiff t ht).differentiable (by simp)
  have hφ : HasFDerivAt (fun u : Pos => (z.1, u)) (ContinuousLinearMap.inr ℝ Pos Pos) z.2 :=
    hasFDerivAt_prodMk_right z.1 z.2
  have hg : HasFDerivAt (fun u : Pos => f t (z.1, u))
      ((fderiv ℝ (f t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 :=
    (hd (z.1, z.2)).hasFDerivAt.comp z.2 hφ
  have hlog := hg.log (by simpa using hne)
  have hval : velocityScore f t z =
      (InnerProductSpace.toDual ℝ Pos).symm (fderiv ℝ (fun u : Pos => Real.log (f t (z.1, u))) z.2) := by
    unfold velocityScore gradient
    rw [if_neg hne]
  rw [hval, InnerProductSpace.toDual_symm_apply, hlog.fderiv]
  change f t z * ((f t z)⁻¹ * fderiv ℝ (f t) z (0, w)) = fderiv ℝ (f t) z (0, w)
  field_simp

/-- Pointwise bound `‖K(y)‖ ≤ ‖y‖^{-α}` for the Riesz kernel (TeX 75). -/
theorem pr_norm_riesz_le {α : ℝ} (hα : IsRieszExponent α) (y : Pos) :
    ‖rieszKernel α y‖ ≤ ‖y‖ ^ (-α) := by
  obtain ⟨h1, _⟩ := hα
  by_cases hy : y = 0
  · subst hy
    simp [rieszKernel, Real.zero_rpow (by linarith : -α ≠ 0)]
  · have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    unfold rieszKernel
    rw [if_neg hy, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have e : -(1 + α) + 1 = -α := by ring
    exact le_of_eq (by rw [← Real.rpow_add_one hn, e])

/-- Weighted local integrability of the Riesz kernel: `x ↦ ‖K(x - w)‖ (1+‖x‖)^{-4}` is
integrable on `Pos` (the singularity is locally integrable since `α < 3`). -/
theorem pr_kernel_weight_integrable {α : ℝ} (hα : IsRieszExponent α) (w : Pos) :
    Integrable (fun x : Pos => ‖rieszKernel α (x - w)‖ * (1 + ‖x‖) ^ (-(4 : ℝ))) := by
  set q : Pos → ℝ := Set.indicator (Metric.ball (0 : Pos) 1)
    (fun y => ‖rieszKernel α y‖) with hq
  have hqI : Integrable q := by
    have hloc : IntegrableOn (rieszKernel α) (Metric.ball (0 : Pos) 1) := by
      refine MeasureTheory.integrableOn_ball_of_norm_le_rpow (μ := volume) (f := rieszKernel α)
        (C := 1) (by simp) (by simp; exact hα.2) ?_ ?_
      · exact Filter.Eventually.of_forall fun y => by
          simpa using pr_norm_riesz_le hα y
      · exact (pr_rieszKernel_measurable α).aestronglyMeasurable
    exact (integrable_indicator_iff measurableSet_ball).2 hloc.norm
  have hshift := hqI.comp_sub_right w
  have hq4 : Integrable (fun x : Pos => (1 + ‖x‖) ^ (-(4 : ℝ))) := by
    have := integrable_one_add_norm (μ := (volume : Measure Pos)) (r := 4) (by simp; norm_num)
    exact this
  refine Integrable.mono' (hshift.add hq4) ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact ((pr_rieszKernel_measurable α).comp (measurable_id.sub_const w)).norm.aestronglyMeasurable.mul
      ((measurable_const.add measurable_norm).pow_const _).aestronglyMeasurable
  · have hP0 : 0 ≤ (1 + ‖x‖) ^ (-(4 : ℝ)) := Real.rpow_nonneg (by positivity) _
    have hP1 : (1 + ‖x‖) ^ (-(4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by norm_num)
    show ‖‖rieszKernel α (x - w)‖ * (1 + ‖x‖) ^ (-(4 : ℝ))‖ ≤
      q (x - w) + (1 + ‖x‖) ^ (-(4 : ℝ))
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hP0)]
    by_cases hy : ‖x - w‖ < 1
    · have hmem : (x - w) ∈ Metric.ball (0 : Pos) 1 := by
        rw [Metric.mem_ball, dist_zero_right]; exact hy
      have hqv : q (x - w) = ‖rieszKernel α (x - w)‖ := by
        rw [hq, Set.indicator_of_mem hmem]
      rw [hqv]
      have := mul_le_of_le_one_right (norm_nonneg (rieszKernel α (x - w))) hP1
      linarith
    · push_neg at hy
      have hnm : (x - w) ∉ Metric.ball (0 : Pos) 1 := by
        rw [Metric.mem_ball, dist_zero_right]; exact not_lt.2 hy
      have hq0 : q (x - w) = 0 := by
        rw [hq, Set.indicator_of_notMem hnm]
      rw [hq0]
      have hK1 : ‖rieszKernel α (x - w)‖ ≤ 1 :=
        (pr_norm_riesz_le hα (x - w)).trans
          (Real.rpow_le_one_of_one_le_of_nonpos hy (by linarith [hα.1]))
      have := mul_le_of_le_one_left hP0 hK1
      linarith

/-- Phase-space integrability of `‖G(x)‖ (1+‖x‖)^{-4} (1+‖v‖)^{-4}`, from the weighted
integrability of `G` in `x` and `∫ (1+‖v‖)^{-4} < ∞` in `v`. -/
theorem pr_phase_weight_integrable {G : Pos → Pos}
    (hG : Integrable (fun x : Pos => ‖G x‖ * (1 + ‖x‖) ^ (-(4 : ℝ)))) :
    Integrable (fun z : Phase => ‖G z.1‖ * (1 + ‖z.1‖) ^ (-(4 : ℝ)) * (1 + ‖z.2‖) ^ (-(4 : ℝ))) := by
  have hv : Integrable (fun v : Pos => (1 + ‖v‖) ^ (-(4 : ℝ))) (volume : Measure Pos) :=
    integrable_one_add_norm (μ := (volume : Measure Pos)) (r := 4) (by simp; norm_num)
  rw [Measure.volume_eq_prod]
  exact hG.mul_prod hv

/-- Domination: a measurable `φ` with `|φ z| ≤ M ‖G(x)‖ ⟨z⟩^{-8}` is integrable on phase
space (TeX 111–112 decay of `f_t` and `∇_v f_t`). -/
theorem pr_integrable_of_G_bound {G : Pos → Pos}
    (hG : Integrable (fun x : Pos => ‖G x‖ * (1 + ‖x‖) ^ (-(4 : ℝ))))
    {φ : Phase → ℝ} (hφm : AEStronglyMeasurable φ (volume : Measure Phase))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z : Phase, ‖φ z‖ ≤ M * ‖G z.1‖ * japaneseBracket z ^ (-(8 : ℝ))) :
    Integrable φ (volume : Measure Phase) := by
  have hI := (pr_phase_weight_integrable hG).const_mul (2 ^ 8 * M)
  refine hI.mono' hφm (Filter.Eventually.of_forall fun z => ?_)
  have hz := pr_jb_pow_bound z
  have hG0 : 0 ≤ M * ‖G z.1‖ := mul_nonneg hM0 (norm_nonneg _)
  calc ‖φ z‖ ≤ M * ‖G z.1‖ * japaneseBracket z ^ (-(8 : ℝ)) := hM z
    _ ≤ M * ‖G z.1‖ * (2 ^ 8 * ((1 + ‖z.1‖) ^ (-(4 : ℝ)) * (1 + ‖z.2‖) ^ (-(4 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hz hG0
    _ = 2 ^ 8 * M * (‖G z.1‖ * (1 + ‖z.1‖) ^ (-(4 : ℝ)) * (1 + ‖z.2‖) ^ (-(4 : ℝ))) := by ring

/-- Expansion of a continuous linear functional on `Pos` in the standard basis. -/
theorem pr_clm_expand (L : Pos →L[ℝ] ℝ) (w : Pos) :
    L w = ∑ i : Fin 3, w i * L (EuclideanSpace.single i 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
    smul_eq_mul]

/-- Pointwise score identity expanded in the standard velocity basis:
`f_t(z) ⟪ψ_t(z), G(x)⟫ = ∑_i G_i(x) ∂_{v_i} f_t(z)`. -/
theorem pr_velocity_pointwise {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (G : Pos → Pos) (z : Phase) :
    f t z * ⟪velocityScore f t z, G z.1⟫_ℝ =
      ∑ i : Fin 3, (G z.1) i * fderiv ℝ (f t) z (0, EuclideanSpace.single i 1) := by
  rw [pr_score_inner h ht z (G z.1)]
  exact pr_clm_expand ((fderiv ℝ (f t) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) (G z.1)

/-- Velocity centring: for a position-dependent coefficient `G(x)` with the weighted
integrability of `G`, `∫ ⟪ψ_t(z), G(x)⟫ f_t dz = 0` (TeX 176–180, 380–382). -/
theorem pr_velocity_centring {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {G : Pos → Pos} (hGm : Measurable G)
    (hG : Integrable (fun x : Pos => ‖G x‖ * (1 + ‖x‖) ^ (-(4 : ℝ)))) :
    ∫ z : Phase, ⟪velocityScore f t z, G z.1⟫_ℝ ∂(vlasovMeasure f t) = 0 := by
  rw [pr_vlasov_integral h ht]
  simp_rw [smul_eq_mul]
  have hD : Differentiable ℝ (f t) := (h.schwartz.contDiff t ht).differentiable (by simp)
  have hcD : Continuous (fderiv ℝ (f t)) :=
    (h.schwartz.contDiff t ht).continuous_fderiv (by simp)
  obtain ⟨C, hC0, hCf⟩ := pr_decay_value h
  obtain ⟨C1, hC10, hC1⟩ := pr_decay_fderiv h
  have hmG : ∀ i : Fin 3, Measurable (fun z : Phase => (G z.1) i) := fun i =>
    (EuclideanSpace.proj i : Pos →L[ℝ] ℝ).continuous.measurable.comp (hGm.comp measurable_fst)
  have hint1 : ∀ i : Fin 3, Integrable (fun z : Phase => (G z.1) i * f t z) := by
    intro i
    refine pr_integrable_of_G_bound (M := C) hG ?_ hC0 ?_
    · exact ((hmG i).mul (h.schwartz.contDiff t ht).continuous.measurable).aestronglyMeasurable
    · intro z
      have h1 : ‖(G z.1) i‖ ≤ ‖G z.1‖ := PiLp.norm_apply_le _ _
      calc ‖(G z.1) i * f t z‖ = ‖(G z.1) i‖ * ‖f t z‖ := norm_mul _ _
        _ ≤ ‖G z.1‖ * (C * japaneseBracket z ^ (-(8 : ℝ))) :=
            mul_le_mul h1 (hCf t ht z) (norm_nonneg _) (norm_nonneg _)
        _ = C * ‖G z.1‖ * japaneseBracket z ^ (-(8 : ℝ)) := by ring
  have hint2 : ∀ i : Fin 3, Integrable (fun z : Phase =>
      (G z.1) i * fderiv ℝ (f t) z (0, EuclideanSpace.single i 1)) := by
    intro i
    set K := ‖((0 : Pos), (EuclideanSpace.single i (1 : ℝ) : Pos))‖ with hKdef
    refine pr_integrable_of_G_bound (M := C1 * K) hG ?_ (mul_nonneg hC10 (norm_nonneg _)) ?_
    · exact ((hmG i).mul ((hcD.clm_apply continuous_const).measurable)).aestronglyMeasurable
    · intro z
      have h1 : ‖(G z.1) i‖ ≤ ‖G z.1‖ := PiLp.norm_apply_le _ _
      have h2 : ‖fderiv ℝ (f t) z (0, EuclideanSpace.single i 1)‖ ≤
          (C1 * japaneseBracket z ^ (-(8 : ℝ))) * K := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        exact mul_le_mul (hC1 t ht z) le_rfl (norm_nonneg _)
          (mul_nonneg hC10 (Real.rpow_nonneg (le_trans zero_le_one (pr_jb_one_le z)) _))
      calc ‖(G z.1) i * fderiv ℝ (f t) z (0, EuclideanSpace.single i 1)‖
          = ‖(G z.1) i‖ * ‖fderiv ℝ (f t) z (0, EuclideanSpace.single i 1)‖ := norm_mul _ _
        _ ≤ ‖G z.1‖ * ((C1 * japaneseBracket z ^ (-(8 : ℝ))) * K) :=
            mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
        _ = C1 * K * ‖G z.1‖ * japaneseBracket z ^ (-(8 : ℝ)) := by ring
  simp_rw [pr_velocity_pointwise h ht G]
  rw [integral_finsetSum _ (fun i _ => hint2 i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact pr_integral_coeff_lineDeriv (c := fun z => (G z.1) i) (F := f t)
    (dir := (0, EuclideanSpace.single i 1)) hD (fun z s => by simp) (hint1 i) (hint2 i)

/-- The physical field `E_t` is measurable on `Pos`. -/
theorem pr_field_measurable {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (fun x : Pos => rieszField α f t x) :=
  ((pr_field_continuous h ht).comp
    (continuous_id.prodMk continuous_const : Continuous fun x : Pos => (x, (0 : Pos)))).measurable

/-- The field `E_t` is bounded on `Pos` (from the uniform bounded-Lipschitz field). -/
theorem pr_field_bounded {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos, ‖rieszField α f t x‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := h.field_boundedLipschitz.bounded
  exact ⟨C, hC0, fun t ht x => hC t ht (x, 0)⟩

/-- Integrability of `z' ↦ K(x - x'_1) - E_t(x)` against `f_t dz'`. -/
theorem pr_force_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    Integrable (fun z' : Phase => rieszKernel α (x - z'.1) - rieszField α f t x)
      (vlasovMeasure f t) := by
  rw [pr_vlasov_integrable h ht]
  have e : (fun z' : Phase => f t z' • (rieszKernel α (x - z'.1) - rieszField α f t x)) =
      fun z' => f t z' • rieszKernel α (x - z'.1) - f t z' • rieszField α f t x := by
    funext z'; rw [smul_sub]
  rw [e]
  exact (pr_riesz_integrable h ht x).sub ((h.classical.integrable t ht).smul_const _)

/-- Weighted integrability of `x ↦ ‖K(x - w) - E_t(x)‖ (1+‖x‖)^{-4}`. -/
theorem pr_force_weight_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f)
    (hα : IsRieszExponent α) {t : ℝ} (ht : t ∈ profileTimeInterval T) (w : Pos) :
    Integrable (fun x : Pos =>
      ‖rieszKernel α (x - w) - rieszField α f t x‖ * (1 + ‖x‖) ^ (-(4 : ℝ))) := by
  obtain ⟨C, hC0, hC⟩ := pr_field_bounded h
  have hv : Integrable (fun x : Pos => (1 + ‖x‖) ^ (-(4 : ℝ))) (volume : Measure Pos) :=
    integrable_one_add_norm (μ := (volume : Measure Pos)) (r := 4) (by simp; norm_num)
  have hI := (pr_kernel_weight_integrable hα w).add (hv.const_mul C)
  refine hI.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · refine ((((pr_rieszKernel_measurable α).comp (measurable_id.sub_const w)).sub
      (pr_field_measurable h ht)).norm.mul ?_).aestronglyMeasurable
    exact (measurable_const.add measurable_norm).pow_const _
  · have hP0 : 0 ≤ (1 + ‖x‖) ^ (-(4 : ℝ)) := Real.rpow_nonneg (by positivity) _
    have hE := hC t ht x
    have hK := norm_sub_le (rieszKernel α (x - w)) (rieszField α f t x)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hP0)]
    show ‖rieszKernel α (x - w) - rieszField α f t x‖ * (1 + ‖x‖) ^ (-(4 : ℝ)) ≤
      ‖rieszKernel α (x - w)‖ * (1 + ‖x‖) ^ (-(4 : ℝ)) + C * (1 + ‖x‖) ^ (-(4 : ℝ))
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hP0
/-- **Physical centring (Phase 3, frozen statement proved).** Under `eq:base`, the physical
linearised kernel `T_t` is separately centred with respect to `f_t dz`
(TeX 176–180, 380–382). -/
theorem linearisedKernel_separatelyCentred_proof {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : BaseProfile α T f) (hα : IsRieszExponent α) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    IsSeparatelyCentredKernel (vlasovMeasure f t) (linearisedKernel α f t) := by
  refine ⟨fun z => ?_, fun z' => ?_⟩
  · show ∫ z' : Phase, ⟪velocityScore f t z,
        rieszKernel α (z.1 - z'.1) - rieszField α f t z.1⟫_ℝ ∂(vlasovMeasure f t) = 0
    rw [integral_inner (pr_force_integrable h ht z.1), pr_linearised_mean_second h ht z.1,
      inner_zero_right]
  · show ∫ z : Phase, ⟪velocityScore f t z,
        rieszKernel α (z.1 - z'.1) - rieszField α f t z.1⟫_ℝ ∂(vlasovMeasure f t) = 0
    have hGm : Measurable (fun x : Pos => rieszKernel α (x - z'.1) - rieszField α f t x) :=
      ((pr_rieszKernel_measurable α).comp (measurable_id.sub_const _)).sub
        (pr_field_measurable h ht)
    exact pr_velocity_centring h ht hGm (pr_force_weight_integrable h hα ht z'.1)

/-- The regularised kernel `K^R` is measurable for `R > 0` (TeX 389–393). -/
theorem pr_regKernel_measurable {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ}
    (hR : 0 < R) : Measurable (regularisedKernel α χ R) := by
  have hc : Continuous (fun x : Pos => χ (‖x‖ / R)) :=
    hχ.contDiffOn.continuousOn.comp_continuous (continuous_norm.div_const R)
      (fun x => Set.mem_Ici.2 (div_nonneg (norm_nonneg _) hR.le))
  have hfun : regularisedKernel α χ R = fun x => (1 - χ (‖x‖ / R)) • rieszKernel α x :=
    funext fun x => regularisedKernel_of_pos hR x
  rw [hfun]
  exact (measurable_const.sub hc.measurable).smul (pr_rieszKernel_measurable α)

/-- The regularised kernel is bounded by `R^{-α}` (TeX 389–393): it vanishes on `|x| ≤ R`
and `0 ≤ 1 - χ ≤ 1` with `‖K(x)‖ ≤ |x|^{-α} ≤ R^{-α}` for `|x| ≥ R`. -/
theorem pr_regKernel_bound {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) (x : Pos) : ‖regularisedKernel α χ R x‖ ≤ R ^ (-α) := by
  rw [regularisedKernel_of_pos hR]
  by_cases hx : ‖x‖ ≤ R
  · have h1 : χ (‖x‖ / R) = 1 :=
      hχ.eq_one _ (div_nonneg (norm_nonneg _) hR.le) ((div_le_one hR).2 hx)
    rw [h1, sub_self, zero_smul, norm_zero]
    exact Real.rpow_nonneg hR.le _
  · push_neg at hx
    have hr0 : 0 ≤ ‖x‖ / R := div_nonneg (norm_nonneg _) hR.le
    have hle1 : χ (‖x‖ / R) ≤ 1 := by
      have := hχ.mono (le_refl (0 : ℝ)) hr0
      rwa [hχ.eq_one 0 le_rfl zero_le_one] at this
    have hge0 : 0 ≤ χ (‖x‖ / R) := by
      by_cases hr2 : 2 ≤ ‖x‖ / R
      · rw [hχ.eq_zero _ hr2]
      · have := hχ.mono hr0 (not_le.1 hr2).le
        rwa [hχ.eq_zero 2 le_rfl] at this
    have hK : ‖rieszKernel α x‖ ≤ ‖x‖ ^ (-α) := pr_norm_riesz_le hα x
    have hRx : ‖x‖ ^ (-α) ≤ R ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hR hx.le (by linarith [hα.1])
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    calc (1 - χ (‖x‖ / R)) * ‖rieszKernel α x‖ ≤ 1 * ‖rieszKernel α x‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ R ^ (-α) := by rw [one_mul]; exact hK.trans hRx

/-- The spatial density `ρ_t` of `f_t` has total mass one (TeX 88–92). -/
theorem pr_spatialDensity_integral {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ∫ y : Pos, spatialDensity f t y = 1 := by
  have hI := h.classical.integrable t ht
  have hint : Integrable (f t) ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    rw [← Measure.volume_eq_prod]; exact hI
  rw [← pr_mass_one h t ht]
  unfold spatialDensity
  rw [Measure.volume_eq_prod, integral_prod _ hint]

/-- Integrability of `z ↦ f_t(z) G(x - x'_1)` for bounded measurable `G`. -/
theorem pr_bounded_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {G : Pos → Pos} (hGm : Measurable G) {M : ℝ}
    (hGb : ∀ y, ‖G y‖ ≤ M) (x : Pos) :
    Integrable (fun z : Phase => f t z • G (x - z.1)) (volume : Measure Phase) := by
  refine Integrable.mono' ((h.classical.integrable t ht).norm.const_mul M) ?_
    (Filter.Eventually.of_forall fun z => ?_)
  · exact ((h.schwartz.contDiff t ht).continuous.measurable.smul
      (hGm.comp (measurable_const.sub measurable_fst))).aestronglyMeasurable
  · rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left (hGb _) (norm_nonneg _)).trans_eq (mul_comm _ _)

/-- Fubini for a bounded kernel: `∫ f_t(z') G(x - x'_1) dz' = ∫ ρ_t(y) G(x - y) dy`. -/
theorem pr_fubini_bounded {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {G : Pos → Pos} (hGm : Measurable G) {M : ℝ}
    (hGb : ∀ y, ‖G y‖ ≤ M) (x : Pos) :
    ∫ z : Phase, f t z • G (x - z.1) = ∫ y : Pos, spatialDensity f t y • G (x - y) := by
  have hF := pr_bounded_integrable h ht hGm hGb x
  have hF' : Integrable (fun z : Phase => f t z • G (x - z.1))
      ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    rw [← Measure.volume_eq_prod]; exact hF
  rw [Measure.volume_eq_prod, integral_prod _ hF']
  congr 1
  funext y
  simp only [spatialDensity]
  exact integral_smul_const _ _

/-- The parametric kernel field `x ↦ ∫ ρ_t(y) G(x - y) dy` is measurable (TeX 389–393). -/
theorem pr_kernel_field_measurable {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {G : Pos → Pos} (hGm : Measurable G) :
    Measurable (fun x : Pos => ∫ y : Pos, spatialDensity f t y • G (x - y)) := by
  have hρ : StronglyMeasurable (fun y : Pos => spatialDensity f t y) :=
    (((h.schwartz.contDiff t ht).continuous.stronglyMeasurable :
      StronglyMeasurable (f t)) : StronglyMeasurable (fun z : Pos × Pos => f t z)).integral_prod_right'
  have hF : StronglyMeasurable (fun p : Pos × Pos => spatialDensity f t p.2 • G (p.1 - p.2)) :=
    (hρ.comp_measurable measurable_snd).smul
      (hGm.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable
  exact (hF.integral_prod_right').measurable

/-- The spatial density `ρ_t` is integrable on `Pos` (from integrability of `f_t`). -/
theorem pr_spatialDensity_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Integrable (spatialDensity f t) (volume : Measure Pos) := by
  have hint : Integrable (f t) ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    rw [← Measure.volume_eq_prod]; exact h.classical.integrable t ht
  have hF := ((integrable_prod_iff hint.aestronglyMeasurable).1 hint).2
  refine hF.congr (Filter.Eventually.of_forall fun y => ?_)
  show ∫ v : Pos, ‖f t (y, v)‖ = spatialDensity f t y
  exact integral_congr_ae (Filter.Eventually.of_forall fun v =>
    Real.norm_of_nonneg (h.positive t ht (y, v)).le)

/-- A bounded kernel `G` gives a bounded field `‖∫ ρ_t(y) G(x - y) dy‖ ≤ M`. -/
theorem pr_kernel_field_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {G : Pos → Pos} {M : ℝ}
    (hGb : ∀ y, ‖G y‖ ≤ M) (x : Pos) :
    ‖∫ y : Pos, spatialDensity f t y • G (x - y)‖ ≤ M := by
  have hρI : Integrable (spatialDensity f t) (volume : Measure Pos) :=
    pr_spatialDensity_integrable h ht
  calc ‖∫ y : Pos, spatialDensity f t y • G (x - y)‖
      ≤ ∫ y : Pos, M * spatialDensity f t y :=
        norm_integral_le_of_norm_le (hρI.const_mul M)
          (Filter.Eventually.of_forall fun y => by
            rw [norm_smul, Real.norm_of_nonneg (pr_spatialDensity_nonneg h ht y)]
            exact (mul_le_mul_of_nonneg_left (hGb _)
              (pr_spatialDensity_nonneg h ht y)).trans_eq (mul_comm _ _))
    _ = M := by rw [integral_const_mul, pr_spatialDensity_integral h ht, mul_one]

/-- Weighted integrability of a bounded measurable `G` on `Pos`. -/
theorem pr_bounded_weight_integrable {G : Pos → Pos} (hGm : Measurable G) {M : ℝ}
    (hGb : ∀ x, ‖G x‖ ≤ M) :
    Integrable (fun x : Pos => ‖G x‖ * (1 + ‖x‖) ^ (-(4 : ℝ))) := by
  have hv : Integrable (fun x : Pos => (1 + ‖x‖) ^ (-(4 : ℝ))) (volume : Measure Pos) :=
    integrable_one_add_norm (μ := (volume : Measure Pos)) (r := 4) (by simp; norm_num)
  refine (hv.const_mul M).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (hGm.norm.mul ((measurable_const.add measurable_norm).pow_const _)).aestronglyMeasurable
  · have hP0 : 0 ≤ (1 + ‖x‖) ^ (-(4 : ℝ)) := Real.rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hP0)]
    exact mul_le_mul_of_nonneg_right (hGb x) hP0

/-- Integrability of `z' ↦ G(x - x'_1) - E_G(x)` against `f_t dz'`. -/
theorem pr_mean_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {G : Pos → Pos} (hGm : Measurable G) {M : ℝ}
    (hGb : ∀ y, ‖G y‖ ≤ M) (x : Pos) :
    Integrable (fun z' : Phase => G (x - z'.1) - ∫ y : Pos, spatialDensity f t y • G (x - y))
      (vlasovMeasure f t) := by
  rw [pr_vlasov_integrable h ht]
  have e : (fun z' : Phase => f t z' • (G (x - z'.1) - ∫ y : Pos, spatialDensity f t y • G (x - y))) =
      fun z' => f t z' • G (x - z'.1) - f t z' • ∫ y : Pos, spatialDensity f t y • G (x - y) := by
    funext z'; rw [smul_sub]
  rw [e]
  exact (pr_bounded_integrable h ht hGm hGb x).sub ((h.classical.integrable t ht).smul_const _)

/-- Separate centring in `z'` for a bounded kernel `G`: `∫ (G(x - x') - E_G(x)) f_t dz' = 0`. -/
theorem pr_mean_second_bounded {α T : ℝ} {f : ℝ → Phase → ℝ} (h : BaseProfile α T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {G : Pos → Pos} (hGm : Measurable G) {M : ℝ}
    (hGb : ∀ y, ‖G y‖ ≤ M) (x : Pos) :
    ∫ z' : Phase, (G (x - z'.1) - ∫ y : Pos, spatialDensity f t y • G (x - y))
      ∂(vlasovMeasure f t) = 0 := by
  rw [pr_vlasov_integral h ht]
  simp_rw [smul_sub]
  rw [integral_sub (pr_bounded_integrable h ht hGm hGb x)
    ((h.classical.integrable t ht).smul_const _),
    pr_fubini_bounded h ht hGm hGb x, integral_smul_const, pr_mass_one h t ht, one_smul, sub_self]

/-- **Regularised physical centring (frozen statement proved).** Under `eq:base`, the
regularised kernel `T_t^R` is separately centred with respect to `f_t dz`, with its own
centring field `E_t^R = K^R * ρ_t` (TeX 389–393). -/
theorem regularisedLinearisedKernel_separatelyCentred_proof {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : BaseProfile α T f) (hα : IsRieszExponent α) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    IsSeparatelyCentredKernel (vlasovMeasure f t)
      (regularisedLinearisedKernel α χ R f t) := by
  have hKm := pr_regKernel_measurable (α := α) hχ hR
  have hKb : ∀ y, ‖regularisedKernel α χ R y‖ ≤ R ^ (-α) := pr_regKernel_bound hα hχ hR
  have hM0 : 0 ≤ R ^ (-α) := Real.rpow_nonneg hR.le _
  refine ⟨fun z => ?_, fun z' => ?_⟩
  · show ∫ z' : Phase, ⟪velocityScore f t z,
        regularisedKernel α χ R (z.1 - z'.1) -
          ∫ y : Pos, spatialDensity f t y • regularisedKernel α χ R (z.1 - y)⟫_ℝ
        ∂(vlasovMeasure f t) = 0
    rw [integral_inner (pr_mean_integrable h ht hKm hKb z.1),
      pr_mean_second_bounded h ht hKm hKb z.1, inner_zero_right]
  · show ∫ z : Phase, ⟪velocityScore f t z,
        regularisedKernel α χ R (z.1 - z'.1) - regularisedRieszField α χ R f t z.1⟫_ℝ
        ∂(vlasovMeasure f t) = 0
    have hGm : Measurable (fun x : Pos =>
        regularisedKernel α χ R (x - z'.1) - regularisedRieszField α χ R f t x) :=
      (hKm.comp (measurable_id.sub_const _)).sub (pr_kernel_field_measurable h ht hKm)
    have hGb : ∀ x : Pos, ‖regularisedKernel α χ R (x - z'.1) -
        regularisedRieszField α χ R f t x‖ ≤ R ^ (-α) + R ^ (-α) := fun x =>
      (norm_sub_le _ _).trans (add_le_add (hKb _) (pr_kernel_field_bound h ht hKb x))
    exact pr_velocity_centring h ht hGm (pr_bounded_weight_integrable hGm hGb)

/-- **Fixed-frame centring (frozen statement proved).** In the fixed initial Vlasov frame, the
pulled-back kernel is separately centred with respect to `f_0 dz`, by the measure-preserving
characteristics and the physical centring (TeX 168–180, 380–382). -/
theorem pulledBackKernel_separatelyCentred_proof {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    (hcentred : ∀ t ∈ profileTimeInterval T,
      IsSeparatelyCentredKernel (vlasovMeasure f t) (linearisedKernel α f t))
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    IsSeparatelyCentredKernel (vlasovMeasure f 0) (pulledBackKernel α f Φ t) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T :=
    Set.mem_Icc.2 ⟨le_rfl, (Set.mem_Icc.1 ht).1.trans (Set.mem_Icc.1 ht).2⟩
  have hid := hframe.characteristics.identity
  have hcomp := hframe.characteristics.composition
  have hleft : ∀ z, Φ 0 t (Φ t 0 z) = z := fun z => by
    rw [hcomp 0 h0 t ht 0 h0 z, hid 0 h0 z]
  have hright : ∀ w, Φ t 0 (Φ 0 t w) = w := fun w => by
    rw [hcomp t ht 0 h0 t ht w, hid t ht w]
  have hrange : Set.range (Φ t 0) = Set.univ :=
    Set.eq_univ_of_forall fun w => ⟨Φ 0 t w, hright w⟩
  have emb : MeasurableEmbedding (Φ t 0) :=
    MeasurableEmbedding.of_measurable_inverse (hframe.pushes_measure t ht).measurable
      (by rw [hrange]; exact MeasurableSet.univ)
      (hframe.pushes_measure_backward t ht).measurable hleft
  have hpm := hframe.pushes_measure t ht
  refine ⟨fun z => ?_, fun z' => ?_⟩
  · show ∫ z', linearisedKernel α f t (Φ t 0 z) (Φ t 0 z') ∂(vlasovMeasure f 0) = 0
    have e : ∫ x, linearisedKernel α f t (Φ t 0 z) (Φ t 0 x) ∂(vlasovMeasure f 0) =
        ∫ y, linearisedKernel α f t (Φ t 0 z) y ∂(vlasovMeasure f t) :=
      hpm.integral_comp emb (fun w => linearisedKernel α f t (Φ t 0 z) w)
    rw [e]
    exact (hcentred t ht).1 (Φ t 0 z)
  · show ∫ z, linearisedKernel α f t (Φ t 0 z) (Φ t 0 z') ∂(vlasovMeasure f 0) = 0
    have e : ∫ x, linearisedKernel α f t (Φ t 0 x) (Φ t 0 z') ∂(vlasovMeasure f 0) =
        ∫ y, linearisedKernel α f t y (Φ t 0 z') ∂(vlasovMeasure f t) :=
      hpm.integral_comp emb (fun w => linearisedKernel α f t w (Φ t 0 z'))
    rw [e]
    exact (hcentred t ht).2 (Φ t 0 z')

end RieszChaos.Proofs
