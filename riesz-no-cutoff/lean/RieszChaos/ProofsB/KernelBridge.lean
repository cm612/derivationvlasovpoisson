module

public import RieszChaos.ProofsB.MassPathLoss
public import RieszChaos.Proofs.Centring

/-!
# Finite-order bridge lemmas for the pulled-back kernel generator

`RieszChaos/Proofs/Centring.lean` proves the measure-theoretic and
Riesz-convolution identities under the all-order `BaseProfile`.  The frozen
node `exists_backwardTest_terminal` is stated under `PathLossProfile`,
whose rapid decay is only through derivative order two.  This file ports
the basic bridge lemmas to `PathLossProfile`.
-/

@[expose] public section

open MeasureTheory Topology Set
open scoped InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

/-- Measurability of the density `ofReal (f_t z)` at the
`PathLossProfile` level. -/
theorem pl_density_measurable {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (fun z : Phase => ENNReal.ofReal (f t z)) :=
  ((h.contDiff_two t ht).continuous.measurable).ennreal_ofReal

/-- Measurability of the physical field `E_t` on `Pos` at the
`PathLossProfile` level. -/
theorem pl_field_measurable {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (fun x : Pos => rieszField 2 f t x) :=
  ((pl_field_continuous h ht).comp (Continuous.prodMk continuous_id (continuous_const (y := (0 : Pos))))).measurable

/-- Integrals against `f_t dz` are integrals of `f_t • g` (Lebesgue), at
the `PathLossProfile` level. -/
theorem pl_vlasov_integral {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (g : Phase → E) :
    ∫ z, g z ∂(vlasovMeasure f t) = ∫ z, f t z • g z ∂(volume : Measure Phase) := by
  unfold vlasovMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (pl_density_measurable h ht)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top) g]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (h.positive t ht z).le]

/-- Integrability with respect to `f_t dz` is integrability of `f_t • g`,
at the `PathLossProfile` level. -/
theorem pl_vlasov_integrable {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : Phase → E) :
    Integrable g (vlasovMeasure f t) ↔
      Integrable (fun z => f t z • g z) (volume : Measure Phase) := by
  unfold vlasovMeasure
  rw [integrable_withDensity_iff_integrable_smul' (pl_density_measurable h ht)
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  have e : (fun z => (ENNReal.ofReal (f t z)).toReal • g z) =
      fun z => f t z • g z :=
    funext fun z => by rw [ENNReal.toReal_ofReal (h.positive t ht z).le]
  rw [e]

/-- Integrability of `z' ↦ f_t(z') K(x - x'_1)` on phase space at the
`PathLossProfile` level. -/
theorem pl_riesz_integrable {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    Integrable (fun z : Phase => f t z • rieszKernel 2 (x - z.1)) (volume : Measure Phase) := by
  have hF : Measurable (fun z : Phase => f t z • rieszKernel 2 (x - z.1)) :=
    ((h.contDiff_two t ht).continuous.measurable).smul
      ((pr_rieszKernel_measurable 2).comp (measurable_const.sub measurable_fst))
  rw [Measure.volume_eq_prod, integrable_prod_iff hF.aestronglyMeasurable]
  constructor
  · exact Filter.Eventually.of_forall fun y =>
      (h.classical.spatialDensity_integrable t ht y).smul_const (rieszKernel 2 (x - y))
  · have hfield := (h.classical.field_integrable t ht x).norm
    refine hfield.congr (Filter.Eventually.of_forall fun y => ?_)
    have hρ : 0 ≤ spatialDensity f t y :=
      integral_nonneg fun v => (h.positive t ht (y, v)).le
    calc ‖spatialDensity f t y • rieszKernel 2 (x - y)‖
        = spatialDensity f t y * ‖rieszKernel 2 (x - y)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hρ]
      _ = ∫ v : Pos, ‖f t (y, v) • rieszKernel 2 (x - y)‖ := by
          rw [spatialDensity, ← integral_mul_const]
          congr 1
          funext v
          rw [norm_smul, Real.norm_of_nonneg (h.positive t ht (y, v)).le]

/-- Fubini identity `∫ f_t(z') K(x - x'_1) dz' = E_t(x)` at the
`PathLossProfile` level. -/
theorem pl_riesz_fubini {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    ∫ z : Phase, f t z • rieszKernel 2 (x - z.1) = rieszField 2 f t x := by
  have hint := pl_riesz_integrable h ht x
  rw [Measure.volume_eq_prod, integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hint)]
  unfold rieszField
  congr 1
  funext y
  show ∫ v : Pos, f t (y, v) • rieszKernel 2 (x - y) = spatialDensity f t y • rieszKernel 2 (x - y)
  rw [spatialDensity, integral_smul_const]

/-- The physical field `E_t` is uniformly bounded at the
`PathLossProfile` level. -/
theorem pl_field_bounded {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ x : Pos, ‖rieszField 2 f t x‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := h.field_boundedLipschitz.bounded
  exact ⟨C, hC0, fun t ht x => hC t ht (x, 0)⟩

/-- Integrability of `z' ↦ K(x - x'_1) - E_t(x)` against `f_t dz'` at
the `PathLossProfile` level. -/
theorem pl_force_integrable {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (x : Pos) :
    Integrable (fun z' : Phase => rieszKernel 2 (x - z'.1) - rieszField 2 f t x)
      (vlasovMeasure f t) := by
  rw [pl_vlasov_integrable h ht]
  have e : (fun z' : Phase => f t z' • (rieszKernel 2 (x - z'.1) - rieszField 2 f t x)) =
      fun z' => f t z' • rieszKernel 2 (x - z'.1) - f t z' • rieszField 2 f t x := by
    funext z'; rw [smul_sub]
  rw [e]
  exact (pl_riesz_integrable h ht x).sub ((h.classical.integrable t ht).smul_const _)

/-- Score identity at the `PathLossProfile` level:
`f_t(z) ⟪ψ_t(z), w⟫ = ∂_v f_t(z)[w]`. -/
theorem pl_score_inner {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (z : Phase) (w : Pos) :
    f t z * ⟪velocityScore f t z, w⟫_ℝ = fderiv ℝ (f t) z (0, w) := by
  have hne : f t z ≠ 0 := (h.positive t ht z).ne'
  have hd : Differentiable ℝ (f t) := (h.contDiff_two t ht).differentiable (by norm_num)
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

/-- Weighted integrability of `x ↦ ‖K(x - w) - E_t(x)‖ (1+‖x‖)^{-4}` at
the `PathLossProfile` level. -/
theorem pl_force_weight_integrable {T : ℝ} {f : ℝ → Phase → ℝ} (h : PathLossProfile T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (w : Pos) :
    Integrable (fun x : Pos =>
      ‖rieszKernel 2 (x - w) - rieszField 2 f t x‖ * (1 + ‖x‖) ^ (-(4 : ℝ))) := by
  have hα : IsRieszExponent 2 := by norm_num [IsRieszExponent]
  obtain ⟨C, hC0, hC⟩ := pl_field_bounded h
  have hv : Integrable (fun x : Pos => (1 + ‖x‖) ^ (-(4 : ℝ))) (volume : Measure Pos) :=
    integrable_one_add_norm (μ := (volume : Measure Pos)) (r := 4) (by simp; norm_num)
  have hI := (pr_kernel_weight_integrable hα w).add (hv.const_mul C)
  have hpow_meas : Measurable (fun x : Pos => (1 + ‖x‖) ^ (-(4 : ℝ))) :=
    (measurable_const.add (measurable_norm : Measurable fun x : Pos => ‖x‖)).pow_const _
  refine hI.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · refine ((((pr_rieszKernel_measurable 2).comp (measurable_id.sub_const w)).sub
      (pl_field_measurable h ht)).norm.mul hpow_meas).aestronglyMeasurable
  · have hP0 : 0 ≤ (1 + ‖x‖) ^ (-(4 : ℝ)) := Real.rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hP0)]
    calc ‖rieszKernel 2 (x - w) - rieszField 2 f t x‖ * (1 + ‖x‖) ^ (-(4 : ℝ))
        ≤ (‖rieszKernel 2 (x - w)‖ + ‖rieszField 2 f t x‖) * (1 + ‖x‖) ^ (-(4 : ℝ)) := by
          gcongr; exact norm_sub_le _ _
      _ ≤ (‖rieszKernel 2 (x - w)‖ + C) * (1 + ‖x‖) ^ (-(4 : ℝ)) := by
          gcongr; exact hC t ht x
      _ = ‖rieszKernel 2 (x - w)‖ * (1 + ‖x‖) ^ (-(4 : ℝ)) +
            C * (1 + ‖x‖) ^ (-(4 : ℝ)) := by ring

end RieszChaos.ProofsB
