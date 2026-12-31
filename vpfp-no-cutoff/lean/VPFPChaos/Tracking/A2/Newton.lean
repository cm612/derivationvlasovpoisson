module

public import VPFPChaos.Tracking.A2.L2Norm
public import VPFPChaos.Tracking.A1.RadialBasic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# A2: the polar formula and the Newton identity for the Coulomb kernel

We prove the polar-coordinate formula on `ℝ³` from Mathlib's sphere-times-ray
homeomorphism, and deduce the distributional Newton identity
`∫ x, kC x · ∇ψ(x) = -4π ψ(0)` for smooth compactly supported `ψ`.
This is the analytic input for the `L²` bound of the second Riesz operator.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A2

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal
open VPFPChaos.Tracking.A1

/-- A compactly supported function has its support in a ball of positive radius. -/
lemma trkA2_support_ball {ψ : Pos → ℝ} (hψs : HasCompactSupport ψ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ tsupport ψ, ‖x‖ < R := by
  obtain ⟨R0, hR0⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Pos)).mp
    hψs.isCompact.isBounded
  refine ⟨max R0 0 + 1, by positivity, fun x hx => ?_⟩
  have hxle : ‖x‖ ≤ R0 := by
    simpa [mem_closedBall, dist_zero_right] using hR0 hx
  have h1 : R0 ≤ max R0 0 := le_max_left _ _
  linarith

/-- Polar-coordinate formula in its `volumeIoiPow` form. -/
lemma trkA2_integral_polar_subtype (G : Pos → ℝ) (hG : Integrable G (volume : Measure Pos)) :
    ∫ x : Pos, G x =
      ∫ ω : Metric.sphere (0 : Pos) 1,
        (∫ r : Set.Ioi (0 : ℝ), G ((r : ℝ) • (ω : Pos))
          ∂(Measure.volumeIoiPow 2)) ∂((volume : Measure Pos).toSphere) := by
  have hcomp : ∫ x : Pos, G x =
      ∫ x : ({0}ᶜ : Set Pos), G x ∂(Measure.comap Subtype.val (volume : Measure Pos)) := by
    rw [MeasureTheory.integral_subtype_comap (measurableSet_singleton 0).compl G]
    exact (MeasureTheory.restrict_compl_singleton (μ := (volume : Measure Pos)) 0).symm ▸ rfl
  rw [hcomp]
  let h := homeomorphUnitSphereProd Pos
  have hfin : Module.finrank ℝ Pos = 3 := by
    simp [finrank_euclideanSpace, Fintype.card_fin]
  have hmp : MeasurePreserving h (Measure.comap Subtype.val (volume : Measure Pos))
      ((volume : Measure Pos).toSphere.prod (Measure.volumeIoiPow 2)) := by
    have := Measure.measurePreserving_homeomorphUnitSphereProd (μ := (volume : Measure Pos))
    simpa [hfin, h] using this
  let g : (Metric.sphere (0 : Pos) 1 × Set.Ioi (0 : ℝ)) → ℝ :=
    fun p => G ((p.2 : ℝ) • (p.1 : Pos))
  have h1 : ∫ x : ({0}ᶜ : Set Pos), G x ∂(Measure.comap Subtype.val (volume : Measure Pos)) =
      ∫ p : Metric.sphere (0 : Pos) 1 × Set.Ioi (0 : ℝ), g p
        ∂((volume : Measure Pos).toSphere.prod (Measure.volumeIoiPow 2)) := by
    have := hmp.integral_comp (Homeomorph.measurableEmbedding h) g
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    have hu : h.symm (h u) = u := h.symm_apply_apply u
    have hcoe := homeomorphUnitSphereProd_symm_apply_coe Pos (h u)
    simp only [g, h]
    rw [← hcoe]
    exact congrArg G (congrArg Subtype.val hu.symm)
  rw [h1]
  have hint : Integrable g ((volume : Measure Pos).toSphere.prod (Measure.volumeIoiPow 2)) := by
    have hGsub : Integrable (fun x : ({0}ᶜ : Set Pos) => G x)
        (Measure.comap Subtype.val (volume : Measure Pos)) := by
      change Integrable (G ∘ Subtype.val) (Measure.comap Subtype.val (volume : Measure Pos))
      rw [← MeasureTheory.integrableOn_iff_comap_subtypeVal (measurableSet_singleton 0).compl]
      exact hG.integrableOn
    rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding h) (g := g)]
    refine hGsub.congr (Filter.Eventually.of_forall fun u => ?_)
    have hu : h.symm (h u) = u := h.symm_apply_apply u
    have hcoe := homeomorphUnitSphereProd_symm_apply_coe Pos (h u)
    simp only [g, Function.comp_apply]
    rw [← hcoe]
    exact congrArg G (congrArg Subtype.val hu.symm)
  rw [integral_prod g hint]

/-- Polar-coordinate formula with the radial density `r²` on the ambient ray. -/
lemma trkA2_integral_polar (G : Pos → ℝ) (hG : Integrable G (volume : Measure Pos)) :
    ∫ x : Pos, G x =
      ∫ ω : Metric.sphere (0 : Pos) 1,
        (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * G (r • (ω : Pos))) ∂((volume : Measure Pos).toSphere) := by
  rw [trkA2_integral_polar_subtype G hG]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  have hmeasden : Measurable (fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal ((r : ℝ) ^ 2)) :=
    ENNReal.measurable_ofReal.comp (measurable_subtypeVal.pow_const 2)
  have hfinden : ∀ᵐ r : Set.Ioi (0 : ℝ) ∂(Measure.comap Subtype.val (volume : Measure ℝ)),
      ENNReal.ofReal ((r : ℝ) ^ 2) < ⊤ :=
    Filter.Eventually.of_forall fun r => by simp [ENNReal.ofReal_lt_top]
  have hdens : Measure.volumeIoiPow 2 =
      (Measure.comap Subtype.val (volume : Measure ℝ)).withDensity
        (fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal ((r : ℝ) ^ 2)) := rfl
  have hL := integral_withDensity_eq_integral_toReal_smul (E := ℝ)
    (μ := Measure.comap Subtype.val (volume : Measure ℝ)) (f := fun r : Set.Ioi (0 : ℝ) =>
      ENNReal.ofReal ((r : ℝ) ^ 2)) hmeasden hfinden
      (fun r : Set.Ioi (0 : ℝ) => G ((r : ℝ) • (ω : Pos)))
  rw [hdens, hL]
  rw [MeasureTheory.integral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => (ENNReal.ofReal (r ^ 2)).toReal • G (r • (ω : Pos)))]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 ≤ r := le_of_lt hr
  simp [ENNReal.toReal_ofReal (pow_nonneg hr0 2), smul_eq_mul]

/-- The radial derivative of `ψ` along a ray is the derivative of `r ↦ ψ (r • ω)`. -/
lemma trkA2_hasDerivAt_ray {ψ : Pos → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (ω : Metric.sphere (0 : Pos) 1) (r : ℝ) :
    HasDerivAt (fun r : ℝ => ψ (r • (ω : Pos))) (fderiv ℝ ψ (r • (ω : Pos)) (ω : Pos)) r := by
  have hlin : HasDerivAt (fun r : ℝ => r • (ω : Pos)) (1 • (ω : Pos)) r := by
    simpa using (hasDerivAt_id r).smul_const (ω : Pos)
  have h1 : HasFDerivAt ψ (fderiv ℝ ψ (r • (ω : Pos))) (r • (ω : Pos)) :=
    (hψ.differentiable one_ne_zero (r • (ω : Pos))).hasFDerivAt
  have h2 := h1.comp_hasDerivAt r hlin
  simpa [Function.comp_def] using h2

/-- `kC (r • ω) = r⁻² • ω` for `r > 0` and unit `ω`. -/
lemma trkA2_kC_smul_sphere {r : ℝ} (hr : 0 < r) (ω : Metric.sphere (0 : Pos) 1) :
    kC (r • (ω : Pos)) = (r ^ 2)⁻¹ • (ω : Pos) := by
  have hω : ‖(ω : Pos)‖ = 1 := by simpa using ω.property
  have hnorm : ‖r • (ω : Pos)‖ = r := by
    rw [norm_smul, hω, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have hx : r • (ω : Pos) = r • ω := rfl
  unfold kC
  rw [hnorm, hx, smul_smul]
  congr 1
  field_simp [hr.ne']

/-- The integrand of the Newton identity is integrable for `C¹` compactly supported `ψ`. -/
lemma trkA2_newtonIntegrand_integrable {ψ : Pos → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψs : HasCompactSupport ψ) :
    Integrable (fun x : Pos => ∑ i : Fin 3, (kC x) i *
      fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin 3) ℝ i)) (volume : Measure Pos) := by
  obtain ⟨R, hR0, hR⟩ := trkA2_support_ball hψs
  have hψd_cont : Continuous (fun x : Pos => fderiv ℝ ψ x) :=
    hψ.continuous_fderiv (by norm_num)
  obtain ⟨C, hC⟩ := hψd_cont.bounded_above_of_compact_support (hψs.fderiv (𝕜 := ℝ))
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (by simpa using hC 0)
  have hGzero : ∀ x : Pos, x ∉ ball (0 : Pos) R →
      (∑ i : Fin 3, (kC x) i * fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin 3) ℝ i)) = 0 := by
    intro x hx
    have hxnorm : R ≤ ‖x‖ := by simpa [mem_ball, dist_zero_right] using le_of_not_gt (by
      intro h; exact hx (by simpa [mem_ball, dist_zero_right] using h))
    have hxnot : x ∉ tsupport ψ := fun hmem => by
      have := hR x hmem
      linarith
    have hf0 : fderiv ℝ ψ x = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hxnot
    simp [hf0]
  refine (MeasureTheory.integrableOn_iff_integrable_of_support_subset
    (s := ball (0 : Pos) R) (fun x hx => by
      by_contra hmem
      exact hx (hGzero x hmem))).mp ?_
  have hpw : ∀ x : Pos, ‖∑ i : Fin 3, (kC x) i *
      fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin 3) ℝ i)‖ ≤
      (12 * C) * ‖x‖ ^ (-(2 : ℝ)) := by
    intro x
    have htri : ‖∑ i : Fin 3, (kC x) i *
        fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin 3) ℝ i)‖ ≤
        ∑ i : Fin 3, ‖(kC x) i * fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin 3) ℝ i)‖ :=
      norm_sum_le _ _
    have hterm : ∀ i : Fin 3, ‖(kC x) i * fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin 3) ℝ i)‖ ≤
        C * ‖x‖ ^ (-(2 : ℝ)) := by
      intro i
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |(kC x) i| ≤ ‖kC x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (kC x) i
      have h2 : |fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin 3) ℝ i)| ≤ C := by
        rw [← Real.norm_eq_abs]
        calc ‖fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin 3) ℝ i)‖
            ≤ ‖fderiv ℝ ψ x‖ * ‖EuclideanSpace.basisFun (Fin 3) ℝ i‖ :=
              (fderiv ℝ ψ x).le_opNorm _
          _ = ‖fderiv ℝ ψ x‖ := by simp
          _ ≤ C := hC x
      have hkC : ‖kC x‖ = ‖x‖ ^ (-(2 : ℝ)) := trkA2_kC_norm x
      calc |(kC x) i| * |fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin 3) ℝ i)|
          ≤ ‖kC x‖ * C := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
        _ = C * ‖x‖ ^ (-(2 : ℝ)) := by rw [hkC]; ring
    calc ‖∑ i : Fin 3, (kC x) i *
          fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin 3) ℝ i)‖
        ≤ ∑ _i : Fin 3, C * ‖x‖ ^ (-(2 : ℝ)) := htri.trans (Finset.sum_le_sum fun i _ => hterm i)
      _ = (3 * C) * ‖x‖ ^ (-(2 : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          ring
      _ ≤ (12 * C) * ‖x‖ ^ (-(2 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
          nlinarith [hC0]
  have hbase0 : IntegrableOn (fun x : Pos => ‖x‖ ^ (-(2 : ℝ))) (ball (0 : Pos) R) :=
    integrableOn_rpow_norm_ball (s := 2) (by norm_num) hR0
  have hbase : IntegrableOn (fun x : Pos => (12 * C) * ‖x‖ ^ (-(2 : ℝ))) (ball (0 : Pos) R) :=
    hbase0.const_mul (12 * C)
  have hmeas : AEStronglyMeasurable (fun x : Pos => ∑ i : Fin 3, (kC x) i *
      fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin 3) ℝ i)) (volume.restrict (ball 0 R)) := by
    have hmeas_kC : Measurable (fun x : Pos => kC x) := by
      have h := measurable_coulombKernel 1
      convert h using 1
      funext x
      exact (trkA2_coulombKernel_one x).symm
    have hmeas_G : Measurable (fun x : Pos => ∑ i : Fin 3, (kC x) i *
        fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin 3) ℝ i)) := by
      refine Finset.measurable_sum _ fun i _ => ?_
      have hki : Measurable (fun x : Pos => (kC x) i) :=
        ((trkA2_coord i).continuous.measurable).comp hmeas_kC
      have hfi : Measurable (fun x : Pos =>
          fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin 3) ℝ i)) :=
        (hψd_cont.clm_apply continuous_const).measurable
      exact hki.mul hfi
    exact hmeas_G.aestronglyMeasurable
  exact hbase.mono' hmeas (Filter.Eventually.of_forall fun x => hpw x)


/-- The Newton identity: for smooth compactly supported `ψ`,
`∫ kC · ∇ψ = -4π ψ(0)`. -/
theorem trkA2_newtonIdentity {ψ : Pos → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψs : HasCompactSupport ψ) :
    ∫ x : Pos, ∑ i : Fin 3, (kC x) i *
        fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin 3) ℝ i)
      = -(4 * Real.pi) * ψ 0 := by
  set G : Pos → ℝ := fun x => ∑ i : Fin 3, (kC x) i *
    fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin 3) ℝ i) with hGdef
  have hGint : Integrable G (volume : Measure Pos) :=
    trkA2_newtonIntegrand_integrable hψ hψs
  rw [trkA2_integral_polar G hGint]
  have hray : ∀ ω : Metric.sphere (0 : Pos) 1,
      (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * G (r • (ω : Pos)))
        = -ψ 0 := by
    intro ω
    have hωnorm : ‖(ω : Pos)‖ = 1 := by simpa using ω.property
    -- the integrand equals the ray derivative for r > 0
    have hpt : ∀ r ∈ Set.Ioi (0 : ℝ), r ^ 2 * G (r • (ω : Pos)) =
        fderiv ℝ ψ (r • (ω : Pos)) (ω : Pos) := by
      intro r hr
      have hr0 : 0 < r := hr
      have hkC : kC (r • (ω : Pos)) = (r ^ 2)⁻¹ • (ω : Pos) :=
        trkA2_kC_smul_sphere hr0 ω
      have hcoord : ∀ i : Fin 3, (kC (r • (ω : Pos))) i = (r ^ 2)⁻¹ * (ω : Pos) i := by
        intro i
        rw [hkC]
        simp [PiLp.smul_apply]
      have hsum : (∑ i : Fin 3, (ω : Pos) i *
          fderiv ℝ ψ (r • (ω : Pos)) (EuclideanSpace.basisFun (Fin 3) ℝ i))
          = fderiv ℝ ψ (r • (ω : Pos)) (ω : Pos) := by
        have hb : (ω : Pos) = ∑ i : Fin 3, ((ω : Pos) i) •
            EuclideanSpace.basisFun (Fin 3) ℝ i := (trkA2_basis_sum (ω : Pos)).symm
        calc (∑ i : Fin 3, (ω : Pos) i *
            fderiv ℝ ψ (r • (ω : Pos)) (EuclideanSpace.basisFun (Fin 3) ℝ i))
            = ∑ i : Fin 3, fderiv ℝ ψ (r • (ω : Pos))
                (((ω : Pos) i) • EuclideanSpace.basisFun (Fin 3) ℝ i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [map_smul, smul_eq_mul]
          _ = fderiv ℝ ψ (r • (ω : Pos))
                (∑ i : Fin 3, ((ω : Pos) i) • EuclideanSpace.basisFun (Fin 3) ℝ i) := by
              rw [map_sum]
          _ = fderiv ℝ ψ (r • (ω : Pos)) (ω : Pos) := by
              exact congrArg (fderiv ℝ ψ (r • (ω : Pos))) hb.symm
      simp only [hGdef]
      have hsum' : (∑ i : Fin 3, (kC (r • (ω : Pos))) i *
          fderiv ℝ ψ (r • (ω : Pos)) (EuclideanSpace.basisFun (Fin 3) ℝ i))
          = (r ^ 2)⁻¹ * ∑ i : Fin 3, (ω : Pos) i *
            fderiv ℝ ψ (r • (ω : Pos)) (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hcoord i]
        ring
      rw [hsum', hsum]
      field_simp [hr0.ne']
    -- replace the integrand by the ray derivative on Ioi 0
    rw [setIntegral_congr_fun measurableSet_Ioi
      (fun r hr => hpt r hr)]
    -- apply FTC on [0, R] for a ball containing the support
    obtain ⟨R, hR0, hR⟩ := trkA2_support_ball hψs
    have hzero : ∀ r : ℝ, R < r → fderiv ℝ ψ (r • (ω : Pos)) (ω : Pos) = 0 := by
      intro r hr
      have hrpos : 0 < r := lt_trans hR0 hr
      have hnorm : ‖r • (ω : Pos)‖ = r := by
        rw [norm_smul, hωnorm, mul_one, Real.norm_eq_abs, abs_of_pos hrpos]
      have hnot : r • (ω : Pos) ∉ tsupport ψ := by
        intro hmem
        have := hR _ hmem
        linarith
      simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) hnot]
    rw [trkA1_integral_Ioi_eq_interval hR0.le hzero]
    have hcont : ContinuousOn (fun r : ℝ => ψ (r • (ω : Pos))) (Icc 0 R) :=
      (hψ.continuous.comp (continuous_id.smul continuous_const)).continuousOn
    have hFcont : Continuous (fun r : ℝ =>
        fderiv ℝ ψ (r • (ω : Pos)) (ω : Pos)) :=
      (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const |>.comp
        (continuous_id.smul continuous_const)
    have hderiv : ∀ r ∈ Ioo (0 : ℝ) R,
        HasDerivAt (fun r : ℝ => ψ (r • (ω : Pos)))
          (fderiv ℝ ψ (r • (ω : Pos)) (ω : Pos)) r :=
      fun r _ => trkA2_hasDerivAt_ray hψ ω r
    have hint : IntervalIntegrable (fun r : ℝ =>
        fderiv ℝ ψ (r • (ω : Pos)) (ω : Pos)) volume 0 R :=
      hFcont.intervalIntegrable 0 R
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR0.le hcont hderiv hint]
    have hRzero : ψ (R • (ω : Pos)) = 0 := by
      have hnorm : ‖R • (ω : Pos)‖ = R := by
        rw [norm_smul, hωnorm, mul_one, Real.norm_eq_abs, abs_of_pos hR0]
      have hnot : R • (ω : Pos) ∉ tsupport ψ := by
        intro hmem
        have := hR _ hmem
        linarith
      exact image_eq_zero_of_notMem_tsupport hnot
    simp [hRzero, zero_smul]
  simp_rw [hray]
  -- integrate the constant over the sphere
  rw [MeasureTheory.integral_const]
  have hvol : (volume : Measure Pos).real (ball (0 : Pos) 1) = 4 * Real.pi / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  have hsphere : ((volume : Measure Pos).toSphere).real univ = 4 * Real.pi := by
    rw [Measure.toSphere_real_apply_univ]
    rw [hvol]
    have hfin : Module.finrank ℝ Pos = 3 := finrank_euclideanSpace_fin
    rw [hfin]
    norm_num
    ring
  rw [hsphere]
  simp [smul_eq_mul]

end VPFPChaos.Tracking.A2

