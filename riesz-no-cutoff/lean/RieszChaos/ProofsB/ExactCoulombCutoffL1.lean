module

public import RieszChaos.Soft.ExactCoulombDefs
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Analysis.Convolution
public import RieszChaos.ProofsB.CoefficientPos

/-!
# Cutoff `L¹` estimates and the first-integral bound for Section 8

Reusable cutoff/integration infrastructure for `Soft/ExactCoulomb.lean`:

* `tailBallR_eq`: the three-dimensional scaling `∫_{|h|≤2d} |K| = d * C`;
* `exactCoulomb_cutoff_l1_bound`: `∫∫ |T_s - T_s^d| dμ0 dμ0 ≤ C d` uniformly
  in `N ≥ 1`, `s ∈ [0,T0]` (the paper's `‖K - K^d‖₁ ≲ d` in the fixed frame);
* `abs_kernelPairing_le_of_lintegral` and
  `exactCoulomb_kernelPairing_diff_bound`: pairing bound from `Pkernel_bounded`;
* `exactCoulomb_first_integral_bound_proof`: complete proof of the frozen
  target (3) `exactCoulomb_first_integral_bound`;
* two-scale (`a ≤ d`) Schur row/column `L¹` bounds for
  `regularisedPulledBackKernel a - regularisedPulledBackKernel d` used by the
  projection reduction in `ProjectionL2.lean`.

Import exception: the definitions of `ExactCoulombSetup`, `Pkernel` fields,
etc. live in the statement file `RieszChaos.Soft.ExactCoulomb` without a
separate definitions module, so this proof file imports it (no open theorem
statement is used in any proof; `#print axioms` reports standard axioms only).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Pointwise Topology InnerProduct InnerProductSpace RealInnerProductSpace
open RieszChaos

namespace RieszChaos.ProofsB

/-! ## Tail of the Coulomb kernel near the origin -/

lemma norm_rieszKernel_two (y : Pos) : ‖rieszKernel 2 y‖ = ‖y‖ ^ (-2 : ℝ) := by
  by_cases hy : y = 0
  · subst hy
    simp [rieszKernel_zero, Real.zero_rpow (by norm_num : (-2 : ℝ) ≠ 0)]
  · exact norm_rieszKernel 2 hy

lemma integrable_rieszKernel_two_ball (r : ℝ) :
    IntegrableOn (fun h : Pos => ‖rieszKernel 2 h‖) (Metric.ball (0 : Pos) r) volume := by
  refine integrableOn_ball_of_norm_le_rpow (μ := (volume : Measure Pos))
    (f := fun h : Pos => ‖rieszKernel 2 h‖) (C := 1) (α := 2) (r := r) ?_ ?_ ?_ ?_
  · simp
  · norm_num
  · exact Filter.Eventually.of_forall fun h => by
      rw [norm_norm, norm_rieszKernel_two]
      simp
  · exact ((RieszChaos.Proofs.pr_rieszKernel_measurable 2).norm).aestronglyMeasurable

noncomputable def tailBallR (R : ℝ) : ℝ :=
  ∫ h in Metric.ball (0 : Pos) (2 * R), ‖rieszKernel 2 h‖

lemma tailBallR_nonneg (R : ℝ) : 0 ≤ tailBallR R := by
  unfold tailBallR
  exact setIntegral_nonneg Metric.isOpen_ball.measurableSet (fun h _ => norm_nonneg _)

noncomputable def tailBall (R : ℝ) : ENNReal :=
  ∫⁻ h in Metric.ball (0 : Pos) (2 * R), ENNReal.ofReal ‖rieszKernel 2 h‖

lemma tailBall_eq_ofReal (R : ℝ) : tailBall R = ENNReal.ofReal (tailBallR R) := by
  unfold tailBall tailBallR
  rw [← ofReal_integral_eq_lintegral_ofReal
    (μ := volume.restrict (Metric.ball (0 : Pos) (2 * R)))
    (f := fun h : Pos => ‖rieszKernel 2 h‖)
    ((integrable_rieszKernel_two_ball (2 * R)))]
  exact Filter.Eventually.of_forall fun h => norm_nonneg _

lemma tailBallR_eq (R : ℝ) (hR : 0 < R) :
    tailBallR R = R * ∫ u in Metric.ball (0 : Pos) 2, ‖rieszKernel 2 u‖ := by
  unfold tailBallR
  have hsmul : R • Metric.ball (0 : Pos) 2 = Metric.ball (0 : Pos) (2 * R) := by
    rw [smul_ball hR.ne' (0 : Pos) 2, smul_zero, Real.norm_eq_abs, abs_of_nonneg hR.le]
    ring_nf
  rw [← hsmul]
  have hscale := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure Pos))
    (f := fun u : Pos => ‖rieszKernel 2 u‖) (s := Metric.ball (0 : Pos) 2) (R := R) hR
  have hleft : (∫ x in Metric.ball (0 : Pos) 2, ‖rieszKernel 2 (R • x)‖) =
      R ^ (-2 : ℝ) * ∫ x in Metric.ball (0 : Pos) 2, ‖rieszKernel 2 x‖ := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
    intro x _
    change ‖rieszKernel 2 (R • x)‖ = R ^ (-2 : ℝ) * ‖rieszKernel 2 x‖
    rw [norm_rieszKernel_two, norm_rieszKernel_two, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR.le,
      Real.mul_rpow hR.le (norm_nonneg x)]
  have hfin : Module.finrank ℝ Pos = 3 := finrank_euclideanSpace_fin
  rw [hscale, hfin] at hleft
  simp only [smul_eq_mul] at hleft
  have hne : R ≠ 0 := hR.ne'
  have hpow : R ^ (-2 : ℝ) = (R ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hR.le, Real.rpow_natCast]
  rw [hpow] at hleft
  have hR3 : (R ^ 3)⁻¹ = (R ^ 2)⁻¹ * R⁻¹ := by field_simp [hne]
  rw [hR3] at hleft
  have hcancel : ∫ x in Metric.ball (0 : Pos) 2, ‖rieszKernel 2 x‖ =
      R⁻¹ * ∫ x in R • Metric.ball (0 : Pos) 2, ‖rieszKernel 2 x‖ := by
    have := congrArg (fun t => (R ^ 2) * t) hleft
    field_simp [hne] at this ⊢
    linarith [this]
  rw [hcancel]
  field_simp [hne]

/-! ## Measure and density facts for `SoftProfileCoulomb` -/

lemma soft_isProbabilityMeasure_zero {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) :
    IsProbabilityMeasure (vlasovMeasure f 0) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  have hint : Integrable (f 0) (volume : Measure Phase) := hf.classical.integrable 0 h0
  have hnn : 0 ≤ᵐ[volume] f 0 := Filter.Eventually.of_forall fun z => le_of_lt (hf.positive z)
  constructor
  rw [vlasovMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  rw [hf.initial_mass_one]
  simp

lemma soft_isProbabilityMeasure {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {s : ℝ} (hs : s ∈ softTimeInterval T0) :
    IsProbabilityMeasure (vlasovMeasure f s) := by
  have h0 : IsProbabilityMeasure (vlasovMeasure f 0) := soft_isProbabilityMeasure_zero hf hT0
  have hmap : vlasovMeasure f s = Measure.map (Φ s 0) (vlasovMeasure f 0) :=
    (hΦ.pushes_measure s hs).map_eq.symm
  rw [hmap]
  infer_instance

lemma soft_integral_density_eq_one {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {s : ℝ} (hs : s ∈ softTimeInterval T0) :
    ∫ z : Phase, f s z ∂(volume : Measure Phase) = 1 := by
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure hf hT0 hΦ hs
  have hmass : (vlasovMeasure f s) Set.univ = 1 := measure_univ
  rw [vlasovMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hmass
  have hint : Integrable (f s) (volume : Measure Phase) := hf.classical.integrable s hs
  have hnn : 0 ≤ᵐ[volume] f s :=
    Filter.Eventually.of_forall fun z =>
      le_of_lt (RieszChaos.ProofsB.SoftProfileCoulomb.positive_at hf hs z)
  have hof : ENNReal.ofReal (∫ z : Phase, f s z ∂(volume : Measure Phase)) =
      ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
    simpa using hmass
  have hnonneg : 0 ≤ ∫ z : Phase, f s z ∂(volume : Measure Phase) :=
    integral_nonneg_of_ae hnn
  exact (ENNReal.ofReal_eq_ofReal_iff hnonneg zero_le_one).mp hof

lemma soft_spatialDensity_integral_eq_one {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {s : ℝ} (hs : s ∈ softTimeInterval T0) :
    ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1 := by
  have hmass := soft_integral_density_eq_one hf hT0 hΦ hs
  have hint : Integrable (f s) (volume : Measure Phase) := hf.classical.integrable s hs
  have hprod : ∫ z : Phase, f s z ∂(volume : Measure Phase) =
      ∫ x : Pos, ∫ v : Pos, f s (x, v) ∂(volume : Measure Pos) ∂(volume : Measure Pos) := by
    rw [Measure.volume_eq_prod (Pos) (Pos)]
    exact integral_prod (fun p : Pos × Pos => f s p) hint
  have hfun : (fun x : Pos => spatialDensity f s x) =
      (fun x : Pos => ∫ v : Pos, f s (x, v) ∂(volume : Measure Pos)) := by
    funext x
    rfl
  rw [hfun]
  rw [hprod] at hmass
  exact hmass


/-! ## Pointwise cutoff kernel bound -/

lemma norm_regularisedKernel_two_sub_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {d : ℝ} (hd : 0 < d) (h : Pos) :
    ‖regularisedKernel 2 χ d h - rieszKernel 2 h‖ ≤
      Set.indicator (Metric.ball (0 : Pos) (2 * d)) (fun y => ‖rieszKernel 2 y‖) h := by
  by_cases hmem : h ∈ Metric.ball (0 : Pos) (2 * d)
  · rw [Set.indicator_of_mem hmem]
    rw [regularisedKernel_of_pos hd]
    have hsplit : (1 - χ (‖h‖ / d)) • rieszKernel 2 h - rieszKernel 2 h =
        -(χ (‖h‖ / d) • rieszKernel 2 h) := by
      rw [sub_smul, one_smul]; abel
    rw [hsplit, norm_neg, norm_smul, Real.norm_eq_abs]
    have hr : 0 ≤ ‖h‖ / d := div_nonneg (norm_nonneg _) hd.le
    obtain ⟨h0, h1⟩ := hχ.mem_Icc hr
    rw [abs_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  · rw [Set.indicator_of_notMem hmem]
    have hn : 2 * d ≤ ‖h‖ := by
      by_contra hcon
      apply hmem
      rw [Metric.mem_ball, dist_zero_right]
      exact not_le.mp hcon
    have hc : χ (‖h‖ / d) = 0 := by
      apply hχ.eq_zero
      rw [le_div_iff₀ hd]
      linarith
    rw [regularisedKernel_of_pos hd, hc, sub_zero, one_smul, sub_self, norm_zero]

lemma integrable_rieszKernel_two_ball_indicator (r : ℝ) :
    Integrable (Set.indicator (Metric.ball (0 : Pos) r) (fun y => ‖rieszKernel 2 y‖))
      (volume : Measure Pos) := by
  exact (integrable_indicator_iff Metric.isOpen_ball.measurableSet).2
    (integrable_rieszKernel_two_ball r)

lemma continuous_one_add_norm_sq_rpow_neg_two :
    Continuous (fun y : Pos => (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) := by
  have hcont : Continuous (fun y : Pos => 1 + ‖y‖ ^ 2) :=
    continuous_const.add (continuous_norm.pow 2)
  have hpos : ∀ y : Pos, 0 < 1 + ‖y‖ ^ 2 := fun y => by positivity
  have hinv : Continuous (fun y : Pos => ((1 + ‖y‖ ^ 2)⁻¹) ^ 2) :=
    (hcont.inv₀ (fun y => (hpos y).ne')).pow 2
  convert hinv using 1
  funext y
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hpos y).le,
    Real.rpow_natCast, inv_pow]

lemma one_add_sub_sq_rpow_neg_two_integrable (x : Pos) :
    Integrable (fun y : Pos => (1 + ‖x - y‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) := by
  have hbase : Integrable (fun z : Pos => (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) (volume : Measure Pos) :=
    integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)
  have hmp := Measure.measurePreserving_sub_left (volume : Measure Pos) x
  have hmeas : AEStronglyMeasurable (fun y : Pos => (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) volume :=
    continuous_one_add_norm_sq_rpow_neg_two.aestronglyMeasurable
  have h := (hmp.integrable_comp (f := fun y : Pos => x - y)
    (g := fun y : Pos => (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) hmeas).mpr hbase
  simpa [Function.comp_def] using h

lemma integrable_weighted_riesz_sub_left (x : Pos) :
    Integrable (fun y : Pos => (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) * ‖rieszKernel 2 (x - y)‖)
      (volume : Measure Pos) := by
  have hbase := integrable_weighted_rieszKernel_two x
  have hmp := Measure.measurePreserving_sub_left (volume : Measure Pos) x
  have hmeas : AEStronglyMeasurable
      (fun z : Pos => (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * ‖rieszKernel 2 (x - z)‖) volume := by
    have h1 : Measurable (fun z : Pos => (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) :=
      continuous_one_add_norm_sq_rpow_neg_two.measurable
    have h2 : Measurable (fun z : Pos => ‖rieszKernel 2 (x - z)‖) :=
      (RieszChaos.ProofsB.measurable_rieszKernel 2).norm.comp (measurable_const.sub measurable_id)
    exact (h1.mul h2).aestronglyMeasurable
  have hcomp : Integrable
      ((fun z : Pos => (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * ‖rieszKernel 2 (x - z)‖) ∘
        (fun y : Pos => x - y)) volume := by
    simpa [Function.comp_def, sub_sub_cancel] using hbase
  exact (hmp.integrable_comp (f := fun y : Pos => x - y) hmeas).mp hcomp

lemma integrable_spatialDensity_mul_riesz_sub {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {s : ℝ} (hs : s ∈ softTimeInterval T0) (x : Pos) :
    Integrable (fun y : Pos => spatialDensity f s y • rieszKernel 2 (x - y))
      (volume : Measure Pos) := by
  obtain ⟨Cρ, hCρ0, hρb⟩ := soft_spatialDensity_bound hf.regularity
  have hmaj : Integrable
      (fun y : Pos => Cρ * ((1 + ‖y‖ ^ 2) ^ (-2 : ℝ) * ‖rieszKernel 2 (x - y)‖))
      (volume : Measure Pos) :=
    (integrable_weighted_riesz_sub_left x).const_mul Cρ
  have hmeas_rho : Measurable (spatialDensity f s) :=
    (soft_spatialDensity_continuous hf hs).measurable
  have hmeas : AEStronglyMeasurable
      (fun y : Pos => spatialDensity f s y • rieszKernel 2 (x - y)) volume := by
    have h2 : Measurable (fun y : Pos => rieszKernel 2 (x - y)) :=
      (RieszChaos.ProofsB.measurable_rieszKernel 2).comp (measurable_const.sub measurable_id)
    exact (hmeas_rho.smul h2).aestronglyMeasurable
  refine hmaj.mono' hmeas ?_
  exact Filter.Eventually.of_forall fun y => by
    rw [norm_smul, Real.norm_eq_abs]
    have hb := hρb s hs y
    calc |spatialDensity f s y| * ‖rieszKernel 2 (x - y)‖
        ≤ (Cρ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) * ‖rieszKernel 2 (x - y)‖ :=
          mul_le_mul_of_nonneg_right hb (norm_nonneg _)
      _ = Cρ * ((1 + ‖y‖ ^ 2) ^ (-2 : ℝ) * ‖rieszKernel 2 (x - y)‖) := by ring

lemma integrable_spatialDensity_mul_regularisedKernel_sub {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {d : ℝ} (hd : 0 < d)
    (hf : SoftProfileCoulomb T0 f) {s : ℝ} (hs : s ∈ softTimeInterval T0) (x : Pos) :
    Integrable (fun y : Pos => spatialDensity f s y • regularisedKernel 2 χ d (x - y))
      (volume : Measure Pos) := by
  obtain ⟨Cρ, hCρ0, hρb⟩ := soft_spatialDensity_bound hf.regularity
  have hKcont : Continuous (regularisedKernel 2 χ d) :=
    continuous_regularisedKernel_two hχ hd
  have hKbd : ∀ y : Pos, ‖regularisedKernel 2 χ d (x - y)‖ ≤ d ^ (-2 : ℝ) :=
    fun y => norm_regularisedKernel_le hχ hd.le (x - y)
  have hmaj : Integrable
      (fun y : Pos => Cρ * d ^ (-2 : ℝ) * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ))
      (volume : Measure Pos) :=
    (integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)).const_mul _
  have hmeas_rho : Measurable (spatialDensity f s) :=
    (soft_spatialDensity_continuous hf hs).measurable
  have hmeas : AEStronglyMeasurable
      (fun y : Pos => spatialDensity f s y • regularisedKernel 2 χ d (x - y)) volume := by
    have h2 : Measurable (fun y : Pos => regularisedKernel 2 χ d (x - y)) :=
      hKcont.measurable.comp (measurable_const.sub measurable_id)
    exact (hmeas_rho.smul h2).aestronglyMeasurable
  refine hmaj.mono' hmeas ?_
  exact Filter.Eventually.of_forall fun y => by
    rw [norm_smul, Real.norm_eq_abs]
    have hb := hρb s hs y
    calc |spatialDensity f s y| * ‖regularisedKernel 2 χ d (x - y)‖
        ≤ (Cρ * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ)) * d ^ (-2 : ℝ) :=
          mul_le_mul hb (hKbd y) (norm_nonneg _)
            (mul_nonneg hCρ0 (Real.rpow_nonneg (by positivity) _))
      _ = Cρ * d ^ (-2 : ℝ) * (1 + ‖y‖ ^ 2) ^ (-2 : ℝ) := by ring

lemma regularisedRieszField_sub_rieszField_eq_integral {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (hf : SoftProfileCoulomb T0 f)
    {s d : ℝ} (hs : s ∈ softTimeInterval T0) (hd : 0 < d) (x : Pos) :
    regularisedRieszField 2 χ d f s x - rieszField 2 f s x =
      ∫ y : Pos, spatialDensity f s y •
        (regularisedKernel 2 χ d (x - y) - rieszKernel 2 (x - y))
        ∂(volume : Measure Pos) := by
  have hreg := integrable_spatialDensity_mul_regularisedKernel_sub hχ hd hf hs x
  have hex := integrable_spatialDensity_mul_riesz_sub hf hs x
  unfold regularisedRieszField rieszField
  rw [← integral_sub hreg hex]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change spatialDensity f s y • regularisedKernel 2 χ d (x - y) -
      spatialDensity f s y • rieszKernel 2 (x - y) =
    spatialDensity f s y • (regularisedKernel 2 χ d (x - y) - rieszKernel 2 (x - y))
  rw [smul_sub]

lemma integrable_rieszKernel_cutoff_diff_shift {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {d : ℝ} (hd : 0 < d) (x : Pos) :
    Integrable (fun y : Pos =>
      ‖regularisedKernel 2 χ d (x - y) - rieszKernel 2 (x - y)‖) (volume : Measure Pos) := by
  have hbase := integrable_rieszKernel_two_ball_indicator (2 * d)
  have hg : Integrable (fun z : Pos =>
      ‖regularisedKernel 2 χ d z - rieszKernel 2 z‖) (volume : Measure Pos) := by
    refine hbase.mono' ?_ ?_
    · have h1 : Measurable (regularisedKernel 2 χ d) :=
        (continuous_regularisedKernel_two hχ hd).measurable
      have h2 : Measurable (rieszKernel 2) :=
        RieszChaos.Proofs.pr_rieszKernel_measurable 2
      exact (h1.sub h2).norm.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun z => by
        rw [norm_norm]
        exact norm_regularisedKernel_two_sub_le hχ hd z
  have hmp := Measure.measurePreserving_sub_left (volume : Measure Pos) x
  have hmeas : AEStronglyMeasurable
      (fun z : Pos => ‖regularisedKernel 2 χ d z - rieszKernel 2 z‖) volume := by
    have h1 : Measurable (regularisedKernel 2 χ d) :=
      (continuous_regularisedKernel_two hχ hd).measurable
    have h2 : Measurable (rieszKernel 2) := RieszChaos.Proofs.pr_rieszKernel_measurable 2
    exact (h1.sub h2).norm.aestronglyMeasurable
  have h := (hmp.integrable_comp (f := fun y : Pos => x - y) hmeas).mpr hg
  simpa [Function.comp_def] using h

lemma integral_rieszKernel_cutoff_diff_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {d : ℝ} (hd : 0 < d) :
    ∫ z : Pos, ‖regularisedKernel 2 χ d z - rieszKernel 2 z‖ ∂(volume : Measure Pos) ≤
      tailBallR d := by
  have hpt : ∀ z : Pos, ‖regularisedKernel 2 χ d z - rieszKernel 2 z‖ ≤
      Set.indicator (Metric.ball (0 : Pos) (2 * d)) (fun y => ‖rieszKernel 2 y‖) z :=
    fun z => norm_regularisedKernel_two_sub_le hχ hd z
  have hbase := integrable_rieszKernel_two_ball_indicator (2 * d)
  have hnn : 0 ≤ᵐ[volume] (fun z : Pos =>
      ‖regularisedKernel 2 χ d z - rieszKernel 2 z‖) :=
    Filter.Eventually.of_forall fun z => norm_nonneg _
  have hle := integral_mono_of_nonneg hnn hbase (Filter.Eventually.of_forall hpt)
  rw [integral_indicator Metric.isOpen_ball.measurableSet] at hle
  exact hle

lemma norm_regularisedRieszField_sub_rieszField_le {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (hf : SoftProfileCoulomb T0 f)
    {s d Cρ : ℝ} (hs : s ∈ softTimeInterval T0) (hd : 0 < d) (hCρ0 : 0 ≤ Cρ)
    (hρb : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ) (x : Pos) :
    ‖regularisedRieszField 2 χ d f s x - rieszField 2 f s x‖ ≤
      Cρ * tailBallR d := by
  rw [regularisedRieszField_sub_rieszField_eq_integral hχ hf hs hd x]
  have hKdiff_int_y : Integrable
      (fun y : Pos => ‖regularisedKernel 2 χ d (x - y) - rieszKernel 2 (x - y)‖)
      (volume : Measure Pos) :=
    integrable_rieszKernel_cutoff_diff_shift hχ hd x
  have hmaj_int : Integrable
      (fun y : Pos => Cρ * ‖regularisedKernel 2 χ d (x - y) - rieszKernel 2 (x - y)‖)
      (volume : Measure Pos) := hKdiff_int_y.const_mul Cρ
  have hstep1 : ‖∫ y : Pos, spatialDensity f s y •
        (regularisedKernel 2 χ d (x - y) - rieszKernel 2 (x - y))
        ∂(volume : Measure Pos)‖ ≤
      ∫ y : Pos, Cρ * ‖regularisedKernel 2 χ d (x - y) - rieszKernel 2 (x - y)‖
        ∂(volume : Measure Pos) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun y => norm_nonneg _) hmaj_int ?_
    exact Filter.Eventually.of_forall fun y => by
      change ‖spatialDensity f s y •
        (regularisedKernel 2 χ d (x - y) - rieszKernel 2 (x - y))‖ ≤
        Cρ * ‖regularisedKernel 2 χ d (x - y) - rieszKernel 2 (x - y)‖
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hρb y) (norm_nonneg _)
  have hstep2 : (∫ y : Pos, Cρ * ‖regularisedKernel 2 χ d (x - y) - rieszKernel 2 (x - y)‖
        ∂(volume : Measure Pos)) =
      Cρ * ∫ y : Pos, ‖regularisedKernel 2 χ d (x - y) - rieszKernel 2 (x - y)‖
        ∂(volume : Measure Pos) := by
    rw [integral_const_mul]
  have hstep3 : (∫ y : Pos, ‖regularisedKernel 2 χ d (x - y) - rieszKernel 2 (x - y)‖
        ∂(volume : Measure Pos)) =
      ∫ z : Pos, ‖regularisedKernel 2 χ d z - rieszKernel 2 z‖ ∂(volume : Measure Pos) := by
    rw [← integral_sub_left_eq_self
      (fun z : Pos => ‖regularisedKernel 2 χ d z - rieszKernel 2 z‖) (volume : Measure Pos) x]
  rw [hstep2, hstep3] at hstep1
  exact hstep1.trans (mul_le_mul_of_nonneg_left
    (integral_rieszKernel_cutoff_diff_le hχ hd) hCρ0)


/-! ## Converting `vlasovMeasure` integrals to density integrals -/

lemma vlasovMeasure_density_measurable {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {s : ℝ} (hs : s ∈ softTimeInterval T0) :
    Measurable (fun z : Phase => ENNReal.ofReal (f s z)) :=
  ENNReal.measurable_ofReal.comp (hf.regularity.slice_contDiff s hs).continuous.measurable

lemma lintegral_vlasovMeasure_eq {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {s : ℝ} (hs : s ∈ softTimeInterval T0)
    {G : Phase → ENNReal} (hG : Measurable G) :
    ∫⁻ z : Phase, G z ∂(vlasovMeasure f s) =
      ∫⁻ z : Phase, ENNReal.ofReal (f s z) * G z ∂(volume : Measure Phase) := by
  unfold vlasovMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ (vlasovMeasure_density_measurable hf hs) hG]
  rfl

lemma lintegral_density_mul_position {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {s : ℝ} (hs : s ∈ softTimeInterval T0)
    {G : Pos → ENNReal} (hG : Measurable G) :
    ∫⁻ z : Phase, ENNReal.ofReal (f s z) * G z.1 ∂(volume : Measure Phase) =
      ∫⁻ x : Pos, ENNReal.ofReal (spatialDensity f s x) * G x ∂(volume : Measure Pos) := by
  have hcont : Continuous (f s) := (hf.regularity.slice_contDiff s hs).continuous
  have hpos : ∀ z : Phase, 0 ≤ f s z := fun z =>
    le_of_lt (RieszChaos.ProofsB.SoftProfileCoulomb.positive_at hf hs z)
  have hslice : ∀ x : Pos, Integrable (fun v : Pos => f s (x, v)) (volume : Measure Pos) :=
    fun x => hf.classical.spatialDensity_integrable s hs x
  have hmeas_inner : Measurable (fun p : Phase =>
      ENNReal.ofReal (f s p) * G p.1) :=
    (ENNReal.measurable_ofReal.comp hcont.measurable).mul (hG.comp measurable_fst)
  rw [Measure.volume_eq_prod (Pos) (Pos)]
  rw [lintegral_prod _ hmeas_inner.aemeasurable]
  refine lintegral_congr fun x => ?_
  have hm : Measurable (fun v : Pos => ENNReal.ofReal (f s (x, v))) :=
    ENNReal.measurable_ofReal.comp
      (hcont.measurable.comp (measurable_const.prodMk measurable_id))
  have hinner : ∫⁻ v : Pos, ENNReal.ofReal (f s (x, v)) * G x ∂(volume : Measure Pos) =
      ENNReal.ofReal (spatialDensity f s x) * G x := by
    rw [lintegral_mul_const _ hm]
    congr 1
    rw [spatialDensity]
    exact (ofReal_integral_eq_lintegral_ofReal (hslice x)
      (Filter.Eventually.of_forall fun v => hpos (x, v))).symm
  exact hinner

lemma measurable_lintegral_pair {f : ℝ → Phase → ℝ} {s : ℝ}
    (hρ : Measurable (spatialDensity f s))
    {G : Pos → Pos → ENNReal} (hG : Measurable (Function.uncurry G)) :
    Measurable (fun x : Pos => ∫⁻ x' : Pos,
      ENNReal.ofReal (spatialDensity f s x') * G x x' ∂(volume : Measure Pos)) := by
  have hmeas : Measurable (Function.uncurry (fun x x' : Pos =>
      ENNReal.ofReal (spatialDensity f s x') * G x x')) := by
    have h1 : Measurable (fun p : Pos × Pos => ENNReal.ofReal (spatialDensity f s p.2)) :=
      (ENNReal.measurable_ofReal.comp hρ).comp measurable_snd
    exact h1.mul hG
  exact hmeas.lintegral_prod_right

lemma lintegral_vlasov_pair_eq {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {s : ℝ} (hs : s ∈ softTimeInterval T0)
    {G : Pos → Pos → ENNReal} (hG : Measurable (Function.uncurry G)) :
    ∫⁻ z : Phase, ∫⁻ z' : Phase, G z.1 z'.1
        ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) =
      ∫⁻ x : Pos, ENNReal.ofReal (spatialDensity f s x) *
        (∫⁻ x' : Pos, ENNReal.ofReal (spatialDensity f s x') * G x x'
          ∂(volume : Measure Pos)) ∂(volume : Measure Pos) := by
  have hρ : Measurable (spatialDensity f s) :=
    (soft_spatialDensity_continuous hf hs).measurable
  have hinner_meas : Measurable (fun x : Pos => ∫⁻ x' : Pos,
      ENNReal.ofReal (spatialDensity f s x') * G x x' ∂(volume : Measure Pos)) :=
    measurable_lintegral_pair hρ hG
  have hfixed : ∀ a : Pos, Measurable (fun b : Pos => G a b) := fun a =>
    hG.comp (measurable_const.prodMk measurable_id)
  have hslice_meas : ∀ z : Phase, Measurable (fun z' : Phase => G z.1 z'.1) :=
    fun z => (hfixed z.1).comp measurable_fst
  have hFmeas : Measurable (fun z : Phase =>
      ∫⁻ z' : Phase, G z.1 z'.1 ∂(vlasovMeasure f s)) := by
    have hEq : (fun z : Phase => ∫⁻ z' : Phase, G z.1 z'.1 ∂(vlasovMeasure f s)) =
        (fun z : Phase => ∫⁻ x' : Pos,
          ENNReal.ofReal (spatialDensity f s x') * G z.1 x'
          ∂(volume : Measure Pos)) := by
      funext z
      exact (lintegral_vlasovMeasure_eq hf hs (hslice_meas z)).trans
        (lintegral_density_mul_position hf hs (hfixed z.1))
    rw [hEq]
    exact hinner_meas.comp measurable_fst
  rw [lintegral_vlasovMeasure_eq hf hs hFmeas]
  calc ∫⁻ z : Phase, ENNReal.ofReal (f s z) *
        (∫⁻ z' : Phase, G z.1 z'.1 ∂(vlasovMeasure f s))
        ∂(volume : Measure Phase)
      = ∫⁻ z : Phase, ENNReal.ofReal (f s z) *
          (∫⁻ x' : Pos, ENNReal.ofReal (spatialDensity f s x') * G z.1 x'
            ∂(volume : Measure Pos)) ∂(volume : Measure Phase) := by
        refine lintegral_congr fun z => ?_
        congr 1
        exact (lintegral_vlasovMeasure_eq hf hs (hslice_meas z)).trans
          (lintegral_density_mul_position hf hs (hfixed z.1))
    _ = ∫⁻ x : Pos, ENNReal.ofReal (spatialDensity f s x) *
          (∫⁻ x' : Pos, ENNReal.ofReal (spatialDensity f s x') * G x x'
            ∂(volume : Measure Pos)) ∂(volume : Measure Pos) :=
        lintegral_density_mul_position hf hs hinner_meas


lemma soft_spatialDensity_integrable {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {s : ℝ} (hs : s ∈ softTimeInterval T0) :
    Integrable (spatialDensity f s) (volume : Measure Pos) :=
  (hf.classical.integrable s hs).integral_prod_left

lemma soft_spatialDensity_nonneg {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {s : ℝ} (hs : s ∈ softTimeInterval T0) (x : Pos) :
    0 ≤ spatialDensity f s x :=
  integral_nonneg fun v => le_of_lt (RieszChaos.ProofsB.SoftProfileCoulomb.positive_at hf hs (x, v))

lemma lintegral_riesz_kernel_cutoff_diff_pair_le {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (hf : SoftProfileCoulomb T0 f)
    {s d Cρ : ℝ} (hs : s ∈ softTimeInterval T0) (hd : 0 < d) (hCρ0 : 0 ≤ Cρ)
    (hρb : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ)
    (hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1) :
    ∫⁻ z : Phase, ∫⁻ z' : Phase,
        ENNReal.ofReal ‖rieszKernel 2 (position z - position z') -
          regularisedKernel 2 χ d (position z - position z')‖
        ∂(vlasovMeasure f s) ∂(vlasovMeasure f s)
      ≤ ENNReal.ofReal (Cρ * tailBallR d) := by
  let Φ : Pos → ENNReal := fun h =>
    ENNReal.ofReal ‖rieszKernel 2 h - regularisedKernel 2 χ d h‖
  have hKm : Measurable (rieszKernel 2) := RieszChaos.Proofs.pr_rieszKernel_measurable 2
  have hKdm : Measurable (regularisedKernel 2 χ d) :=
    (continuous_regularisedKernel_two hχ hd).measurable
  have hsubm : Measurable (fun p : Pos × Pos => p.1 - p.2) :=
    measurable_fst.sub measurable_snd
  have hGmeas : Measurable (Function.uncurry (fun x x' : Pos => Φ (x - x'))) := by
    change Measurable (fun p : Pos × Pos => Φ (p.1 - p.2))
    have h : Measurable (fun p : Pos × Pos => ‖rieszKernel 2 (p.1 - p.2) -
        regularisedKernel 2 χ d (p.1 - p.2)‖) :=
      (((hKm.sub hKdm).comp hsubm).norm)
    exact ENNReal.measurable_ofReal.comp h
  have hrewrite := lintegral_vlasov_pair_eq hf hs hGmeas
  change (∫⁻ z : Phase, ∫⁻ z' : Phase, Φ (z.1 - z'.1)
      ∂(vlasovMeasure f s) ∂(vlasovMeasure f s)) ≤ ENNReal.ofReal (Cρ * tailBallR d)
  rw [hrewrite]
  have hρnn : ∀ x : Pos, 0 ≤ spatialDensity f s x :=
    fun x => soft_spatialDensity_nonneg hf hs x
  -- pointwise cutoff bound for Φ
  have hΦle : ∀ h : Pos, Φ h ≤
      Set.indicator (Metric.ball (0 : Pos) (2 * d)) (fun y => ENNReal.ofReal ‖rieszKernel 2 y‖) h := by
    intro h
    by_cases hmem : h ∈ Metric.ball (0 : Pos) (2 * d)
    · rw [Set.indicator_of_mem hmem]
      have hb := norm_regularisedKernel_two_sub_le hχ hd h
      rw [Set.indicator_of_mem hmem] at hb
      have hnorm : ‖rieszKernel 2 h - regularisedKernel 2 χ d h‖ =
          ‖regularisedKernel 2 χ d h - rieszKernel 2 h‖ := norm_sub_rev _ _
      change ENNReal.ofReal ‖rieszKernel 2 h - regularisedKernel 2 χ d h‖ ≤
        ENNReal.ofReal ‖rieszKernel 2 h‖
      rw [hnorm]
      exact ENNReal.ofReal_le_ofReal hb
    · rw [Set.indicator_of_notMem hmem]
      have hb := norm_regularisedKernel_two_sub_le hχ hd h
      rw [Set.indicator_of_notMem hmem] at hb
      have h0 : ‖regularisedKernel 2 χ d h - rieszKernel 2 h‖ = 0 :=
        le_antisymm hb (norm_nonneg _)
      have hnorm : ‖rieszKernel 2 h - regularisedKernel 2 χ d h‖ = 0 := by
        rw [norm_sub_rev]; exact h0
      have hv : rieszKernel 2 h - regularisedKernel 2 χ d h = 0 := norm_eq_zero.mp hnorm
      change ENNReal.ofReal ‖rieszKernel 2 h - regularisedKernel 2 χ d h‖ ≤ 0
      rw [hnorm]
      simp
  have hintΦ : (∫⁻ h : Pos, Φ h ∂(volume : Measure Pos)) ≤ tailBall d := by
    have hmono := lintegral_mono (μ := (volume : Measure Pos)) hΦle
    have hind : (∫⁻ h : Pos,
        Set.indicator (Metric.ball (0 : Pos) (2 * d)) (fun y => ENNReal.ofReal ‖rieszKernel 2 y‖) h
        ∂(volume : Measure Pos)) = tailBall d := by
      unfold tailBall
      rw [lintegral_indicator Metric.isOpen_ball.measurableSet]
    rwa [hind] at hmono
  have hinner_le : ∀ x : Pos,
      (∫⁻ x' : Pos, ENNReal.ofReal (spatialDensity f s x') * Φ (x - x')
        ∂(volume : Measure Pos)) ≤ ENNReal.ofReal Cρ * tailBall d := by
    intro x
    calc (∫⁻ x' : Pos, ENNReal.ofReal (spatialDensity f s x') * Φ (x - x')
          ∂(volume : Measure Pos))
        ≤ ∫⁻ x' : Pos, ENNReal.ofReal Cρ * Φ (x - x') ∂(volume : Measure Pos) := by
          refine lintegral_mono fun x' => ?_
          have hb : ENNReal.ofReal (spatialDensity f s x') ≤ ENNReal.ofReal Cρ :=
            ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hρb x'))
          exact mul_le_mul_of_nonneg_right hb zero_le
      _ = ENNReal.ofReal Cρ * ∫⁻ x' : Pos, Φ (x - x') ∂(volume : Measure Pos) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal Cρ * ∫⁻ h : Pos, Φ h ∂(volume : Measure Pos) := by
          rw [lintegral_sub_left_eq_self (μ := (volume : Measure Pos)) Φ x]
      _ ≤ ENNReal.ofReal Cρ * tailBall d :=
          mul_le_mul_of_nonneg_left hintΦ zero_le
  have hρlin : ∫⁻ x : Pos, ENNReal.ofReal (spatialDensity f s x)
      ∂(volume : Measure Pos) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (soft_spatialDensity_integrable hf hs)
      (Filter.Eventually.of_forall fun x => hρnn x)]
    rw [hρint]
    simp
  have htail_ne : tailBall d ≠ ⊤ := by
    rw [tailBall_eq_ofReal]
    exact ENNReal.ofReal_ne_top
  calc (∫⁻ x : Pos, ENNReal.ofReal (spatialDensity f s x) *
        (∫⁻ x' : Pos, ENNReal.ofReal (spatialDensity f s x') * Φ (x - x')
          ∂(volume : Measure Pos)) ∂(volume : Measure Pos))
      ≤ ∫⁻ x : Pos, ENNReal.ofReal (spatialDensity f s x) *
          (ENNReal.ofReal Cρ * tailBall d) ∂(volume : Measure Pos) := by
        refine lintegral_mono fun x => ?_
        exact mul_le_mul_of_nonneg_left (hinner_le x) zero_le
    _ = (∫⁻ x : Pos, ENNReal.ofReal (spatialDensity f s x) ∂(volume : Measure Pos)) *
          (ENNReal.ofReal Cρ * tailBall d) := by
        rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htail_ne)]
    _ = ENNReal.ofReal Cρ * tailBall d := by rw [hρlin, one_mul]
    _ = ENNReal.ofReal (Cρ * tailBallR d) := by
        rw [tailBall_eq_ofReal, ← ENNReal.ofReal_mul hCρ0]


/-! ## Measurability and field-difference bounds for the linearised kernels -/

lemma continuous_rieszField_fixed_soft {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {s : ℝ} (hs : s ∈ softTimeInterval T0) :
    Continuous (fun x : Pos => rieszField 2 f s x) := by
  have hc := continuousOn_kernelRieszField_rieszKernel_two hf.regularity
  have hmap : ContinuousOn (fun x : Pos => (s, x)) (Set.univ : Set Pos) :=
    continuousOn_const.prodMk continuousOn_id
  have hcomp := hc.comp (f := fun x : Pos => (s, x)) (s := Set.univ)
    (g := fun q : ℝ × Pos => kernelRieszField (rieszKernel 2) f q.1 q.2)
    (t := (softTimeInterval T0) ×ˢ (Set.univ : Set Pos))
    hmap (fun x _ => ⟨hs, Set.mem_univ x⟩)
  simpa [Function.comp_def, rieszField, kernelRieszField] using continuousOn_univ.mp hcomp

lemma continuous_regularisedRieszField_fixed_soft {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (hf : SoftProfileCoulomb T0 f)
    {s d : ℝ} (hs : s ∈ softTimeInterval T0) (hd : 0 ≤ d) :
    Continuous (fun x : Pos => regularisedRieszField 2 χ d f s x) := by
  have hc := continuousOn_regularisedRieszField (T0 := T0) (f := f)
    (χ := χ) hχ hf.regularity (d := d) hd
  have hmap : ContinuousOn (fun x : Pos => (s, x)) (Set.univ : Set Pos) :=
    continuousOn_const.prodMk continuousOn_id
  have hcomp := hc.comp (f := fun x : Pos => (s, x)) (s := Set.univ)
    (g := fun q : ℝ × Pos => regularisedRieszField 2 χ d f q.1 q.2)
    (t := (softTimeInterval T0) ×ˢ (Set.univ : Set Pos))
    hmap (fun x _ => ⟨hs, Set.mem_univ x⟩)
  simpa [Function.comp_def] using continuousOn_univ.mp hcomp

lemma measurable_linearisedKernel_soft {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {s : ℝ} (hs : s ∈ softTimeInterval T0) :
    Measurable (fun p : Phase × Phase => linearisedKernel 2 f s p.1 p.2) := by
  have hψ : Continuous (fun z : Phase => velocityScore f s z) :=
    continuous_velocityScore_of_softBoundedLipschitz hf.score_boundedLipschitz hs
  have hE : Continuous (fun x : Pos => rieszField 2 f s x) :=
    continuous_rieszField_fixed_soft hf hs
  have hK : Measurable (fun p : Phase × Phase => rieszKernel 2 (p.1.1 - p.2.1)) :=
    (RieszChaos.Proofs.pr_rieszKernel_measurable 2).comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
  have hF : Measurable (fun p : Phase × Phase => linearisedForceKernel 2 f s p.1 p.2) := by
    unfold linearisedForceKernel
    exact hK.sub (hE.measurable.comp (measurable_fst.comp measurable_fst))
  unfold linearisedKernel
  exact Measurable.inner (hψ.measurable.comp measurable_fst) hF

lemma measurable_regularisedLinearisedKernel_soft {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (hf : SoftProfileCoulomb T0 f)
    {s d : ℝ} (hs : s ∈ softTimeInterval T0) (hd : 0 ≤ d) :
    Measurable (fun p : Phase × Phase =>
      regularisedLinearisedKernel 2 χ d f s p.1 p.2) := by
  have hψ : Continuous (fun z : Phase => velocityScore f s z) :=
    continuous_velocityScore_of_softBoundedLipschitz hf.score_boundedLipschitz hs
  have hE : Continuous (fun x : Pos => regularisedRieszField 2 χ d f s x) :=
    continuous_regularisedRieszField_fixed_soft hχ hf hs hd
  have hKc : Continuous (regularisedKernel 2 χ d) := by
    rcases hd.eq_or_lt with rfl | hpos
    · have hzero : regularisedKernel 2 χ 0 = fun _ => (0 : Pos) := by
        funext z
        rw [regularisedKernel_of_nonpos (by norm_num)]
      rw [hzero]
      exact continuous_const
    · exact continuous_regularisedKernel_two hχ hpos
  have hK : Measurable (fun p : Phase × Phase => regularisedKernel 2 χ d (p.1.1 - p.2.1)) :=
    hKc.measurable.comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
  have hF : Measurable (fun p : Phase × Phase =>
      regularisedForceKernel 2 χ d f s p.1 p.2) := by
    unfold regularisedForceKernel
    exact hK.sub (hE.measurable.comp (measurable_fst.comp measurable_fst))
  unfold regularisedLinearisedKernel
  exact Measurable.inner (hψ.measurable.comp measurable_fst) hF

lemma abs_linearisedKernel_sub_le {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (hf : SoftProfileCoulomb T0 f)
    {s d Cρ Bψ : ℝ} (hs : s ∈ softTimeInterval T0) (hd : 0 < d)
    (hCρ0 : 0 ≤ Cρ) (hρb : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ)
    (_hBψ0 : 0 ≤ Bψ) (hψb : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ)
    (z z' : Phase) :
    |linearisedKernel 2 f s z z' - regularisedLinearisedKernel 2 χ d f s z z'| ≤
      Bψ * (‖rieszKernel 2 (position z - position z') -
              regularisedKernel 2 χ d (position z - position z')‖ +
            Cρ * tailBallR d) := by
  have hψ := hψb z
  have hEdiff := norm_regularisedRieszField_sub_rieszField_le hχ hf hs hd hCρ0 hρb
    (position z)
  have hForce : linearisedForceKernel 2 f s z z' -
      regularisedForceKernel 2 χ d f s z z' =
      (rieszKernel 2 (position z - position z') -
        regularisedKernel 2 χ d (position z - position z')) -
      (rieszField 2 f s (position z) -
        regularisedRieszField 2 χ d f s (position z)) := by
    unfold linearisedForceKernel regularisedForceKernel
    abel
  have hinner : linearisedKernel 2 f s z z' - regularisedLinearisedKernel 2 χ d f s z z' =
      ⟪velocityScore f s z, linearisedForceKernel 2 f s z z' -
        regularisedForceKernel 2 χ d f s z z'⟫_ℝ := by
    unfold linearisedKernel regularisedLinearisedKernel
    rw [inner_sub_right]
  rw [hinner, hForce]
  have h1 : |⟪velocityScore f s z, (rieszKernel 2 (position z - position z') -
        regularisedKernel 2 χ d (position z - position z')) -
      (rieszField 2 f s (position z) -
        regularisedRieszField 2 χ d f s (position z))⟫_ℝ| ≤
      ‖velocityScore f s z‖ * ‖(rieszKernel 2 (position z - position z') -
        regularisedKernel 2 χ d (position z - position z')) -
      (rieszField 2 f s (position z) -
        regularisedRieszField 2 χ d f s (position z))‖ := by
    have h := norm_inner_le_norm (𝕜 := ℝ) (velocityScore f s z)
      ((rieszKernel 2 (position z - position z') -
        regularisedKernel 2 χ d (position z - position z')) -
      (rieszField 2 f s (position z) -
        regularisedRieszField 2 χ d f s (position z)))
    simpa [Real.norm_eq_abs] using h
  have hnormE : ‖rieszField 2 f s (position z) -
      regularisedRieszField 2 χ d f s (position z)‖ ≤ Cρ * tailBallR d := by
    rw [norm_sub_rev]
    exact hEdiff
  have h2 : ‖(rieszKernel 2 (position z - position z') -
        regularisedKernel 2 χ d (position z - position z')) -
      (rieszField 2 f s (position z) -
        regularisedRieszField 2 χ d f s (position z))‖ ≤
      ‖rieszKernel 2 (position z - position z') -
        regularisedKernel 2 χ d (position z - position z')‖ + Cρ * tailBallR d :=
    (norm_sub_le _ _).trans (add_le_add_right hnormE _)
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (hψb z) (add_nonneg (norm_nonneg _)
      (mul_nonneg hCρ0 (tailBallR_nonneg d)))))


lemma lintegral_linearisedKernel_diff_le {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (hf : SoftProfileCoulomb T0 f)
    (hT0 : 0 < T0) {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {s d Cρ Bψ : ℝ} (hs : s ∈ softTimeInterval T0) (hd : 0 < d)
    (hCρ0 : 0 ≤ Cρ) (hρb : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ)
    (hBψ0 : 0 ≤ Bψ) (hψb : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ)
    (hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1) :
    (∫⁻ z : Phase, ∫⁻ z' : Phase,
        ENNReal.ofReal |linearisedKernel 2 f s z z' -
          regularisedLinearisedKernel 2 χ d f s z z'|
        ∂(vlasovMeasure f s) ∂(vlasovMeasure f s))
      ≤ ENNReal.ofReal (2 * (Bψ * (Cρ * tailBallR d))) := by
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure hf hT0 hΦ hs
  let μ := vlasovMeasure f s
  let Ell : Phase → Phase → ENNReal := fun z z' =>
    ENNReal.ofReal ‖rieszKernel 2 (position z - position z') -
      regularisedKernel 2 χ d (position z - position z')‖
  have hKm : Measurable (rieszKernel 2) := RieszChaos.Proofs.pr_rieszKernel_measurable 2
  have hKdm : Measurable (regularisedKernel 2 χ d) :=
    (continuous_regularisedKernel_two hχ hd).measurable
  have hpos_meas : Measurable (fun p : Phase × Phase => position p.1 - position p.2) :=
    (measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)
  have hEll_meas : Measurable (Function.uncurry Ell) := by
    change Measurable (fun p : Phase × Phase =>
      ENNReal.ofReal ‖rieszKernel 2 (position p.1 - position p.2) -
        regularisedKernel 2 χ d (position p.1 - position p.2)‖)
    exact ENNReal.measurable_ofReal.comp (((hKm.sub hKdm).comp hpos_meas).norm)
  have hEll_slice : ∀ z : Phase, Measurable (fun z' : Phase => Ell z z') := by
    intro z
    have hmap : Measurable (fun z' : Phase => (z, z')) :=
      measurable_const.prodMk (measurable_id : Measurable (fun z' : Phase => z'))
    have h := hEll_meas.comp hmap
    simpa [Function.comp_def, Function.uncurry] using h
  have hEll_right : Measurable (fun z : Phase => ∫⁻ z' : Phase, Ell z z' ∂μ) :=
    hEll_meas.lintegral_prod_right
  set c : ℝ := Cρ * tailBallR d with hc
  have hc0 : 0 ≤ c := mul_nonneg hCρ0 (tailBallR_nonneg d)
  have hle : ∀ z z' : Phase,
      ENNReal.ofReal |linearisedKernel 2 f s z z' -
          regularisedLinearisedKernel 2 χ d f s z z'| ≤
        ENNReal.ofReal Bψ * (Ell z z' + ENNReal.ofReal c) := by
    intro z z'
    have h := abs_linearisedKernel_sub_le hχ hf hs hd hCρ0 hρb hBψ0 hψb z z'
    calc ENNReal.ofReal |linearisedKernel 2 f s z z' -
          regularisedLinearisedKernel 2 χ d f s z z'|
        ≤ ENNReal.ofReal (Bψ * (‖rieszKernel 2 (position z - position z') -
              regularisedKernel 2 χ d (position z - position z')‖ + c)) :=
          ENNReal.ofReal_le_ofReal h
      _ = ENNReal.ofReal Bψ * ENNReal.ofReal
            (‖rieszKernel 2 (position z - position z') -
              regularisedKernel 2 χ d (position z - position z')‖ + c) := by
          rw [ENNReal.ofReal_mul hBψ0]
      _ = ENNReal.ofReal Bψ * (Ell z z' + ENNReal.ofReal c) := by
          rw [ENNReal.ofReal_add (norm_nonneg _) hc0]
  calc (∫⁻ z : Phase, ∫⁻ z' : Phase,
        ENNReal.ofReal |linearisedKernel 2 f s z z' -
          regularisedLinearisedKernel 2 χ d f s z z'|
        ∂μ ∂μ)
      ≤ ∫⁻ z : Phase, ∫⁻ z' : Phase,
          ENNReal.ofReal Bψ * (Ell z z' + ENNReal.ofReal c) ∂μ ∂μ := by
        refine lintegral_mono fun z => ?_
        refine lintegral_mono fun z' => ?_
        exact hle z z'
    _ = ENNReal.ofReal Bψ * ∫⁻ z : Phase, ∫⁻ z' : Phase,
          (Ell z z' + ENNReal.ofReal c) ∂μ ∂μ := by
        have h1 : ∀ z : Phase, (∫⁻ z' : Phase,
            ENNReal.ofReal Bψ * (Ell z z' + ENNReal.ofReal c) ∂μ) =
            ENNReal.ofReal Bψ * ∫⁻ z' : Phase,
              (Ell z z' + ENNReal.ofReal c) ∂μ :=
          fun z => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        simp_rw [h1]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal Bψ * ((∫⁻ z : Phase, ∫⁻ z' : Phase, Ell z z' ∂μ ∂μ) +
          ENNReal.ofReal c) := by
        congr 1
        have hinner_add : ∀ z : Phase, (∫⁻ z' : Phase,
            (Ell z z' + ENNReal.ofReal c) ∂μ) =
            (∫⁻ z' : Phase, Ell z z' ∂μ) + ENNReal.ofReal c := by
          intro z
          rw [lintegral_add_left (hEll_slice z) (fun _ => ENNReal.ofReal c)]
          rw [lintegral_const, measure_univ, mul_one]
        simp_rw [hinner_add]
        rw [lintegral_add_left hEll_right (fun _ => ENNReal.ofReal c)]
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal Bψ * (ENNReal.ofReal c + ENNReal.ofReal c) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        refine add_le_add ?_ le_rfl
        exact lintegral_riesz_kernel_cutoff_diff_pair_le hχ hf hs hd hCρ0 hρb hρint
    _ = ENNReal.ofReal (2 * (Bψ * c)) := by
        have hcc : ENNReal.ofReal c + ENNReal.ofReal c = ENNReal.ofReal (2 * c) := by
          rw [← ENNReal.ofReal_add hc0 hc0]
          congr 1; ring
        rw [hcc, ← ENNReal.ofReal_mul hBψ0]
        congr 1
        ring


lemma lintegral_pulledBackKernel_diff_eq {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {s : ℝ} (hs : s ∈ softTimeInterval T0)
    {H : Phase → Phase → ENNReal} (hH : Measurable (Function.uncurry H)) :
    ∫⁻ z : Phase, ∫⁻ z' : Phase, H (Φ s 0 z) (Φ s 0 z')
        ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0) =
      ∫⁻ u : Phase, ∫⁻ v : Phase, H u v
        ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) := by
  have hmp : MeasurePreserving (Φ s 0) (vlasovMeasure f 0) (vlasovMeasure f s) :=
    hΦ.pushes_measure s hs
  let μ0 := vlasovMeasure f 0
  let μs := vlasovMeasure f s
  let ψ : Phase → Phase := fun z => Φ s 0 z
  have hψm : Measurable ψ := hmp.measurable
  have hJmeas : Measurable (fun u : Phase => ∫⁻ v : Phase, H u v ∂μs) :=
    hH.lintegral_prod_right
  have hinner : ∀ z : Phase, (∫⁻ z' : Phase, H (ψ z) (ψ z') ∂μ0) =
      ∫⁻ u : Phase, H (ψ z) u ∂μs := by
    intro z
    have hslice : Measurable (fun u : Phase => H (ψ z) u) := by
      have hpair : Measurable (fun u : Phase => (ψ z, u)) :=
        measurable_const.prodMk measurable_id
      exact hH.comp hpair
    exact hmp.lintegral_comp hslice
  calc (∫⁻ z : Phase, ∫⁻ z' : Phase, H (ψ z) (ψ z') ∂μ0 ∂μ0)
      = ∫⁻ z : Phase, ∫⁻ u : Phase, H (ψ z) u ∂μs ∂μ0 := by
        exact lintegral_congr fun z => hinner z
    _ = ∫⁻ z : Phase, (fun u : Phase => ∫⁻ v : Phase, H u v ∂μs) (ψ z) ∂μ0 := by
        rfl
    _ = ∫⁻ u : Phase, ∫⁻ v : Phase, H u v ∂μs ∂μs :=
        hmp.lintegral_comp hJmeas

lemma lintegral_pulledBackKernel_diff_le {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (hf : SoftProfileCoulomb T0 f)
    (hT0 : 0 < T0) {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {s d Cρ Bψ : ℝ} (hs : s ∈ softTimeInterval T0) (hd : 0 < d)
    (hCρ0 : 0 ≤ Cρ) (hρb : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ)
    (hBψ0 : 0 ≤ Bψ) (hψb : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ)
    (hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1) :
    (∫⁻ z : Phase, ∫⁻ z' : Phase,
        ENNReal.ofReal |pulledBackKernel 2 f Φ s z z' -
          regularisedPulledBackKernel 2 χ d f Φ s z z'|
        ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0))
      ≤ ENNReal.ofReal (2 * (Bψ * (Cρ * tailBallR d))) := by
  let H : Phase → Phase → ENNReal := fun z z' =>
    ENNReal.ofReal |linearisedKernel 2 f s z z' -
      regularisedLinearisedKernel 2 χ d f s z z'|
  have h1m : Measurable (fun p : Phase × Phase => linearisedKernel 2 f s p.1 p.2) :=
    measurable_linearisedKernel_soft hf hs
  have h2m : Measurable (fun p : Phase × Phase =>
      regularisedLinearisedKernel 2 χ d f s p.1 p.2) :=
    measurable_regularisedLinearisedKernel_soft hχ hf hs hd.le
  have hHmeas : Measurable (Function.uncurry H) := by
    change Measurable (fun p : Phase × Phase =>
      ENNReal.ofReal |linearisedKernel 2 f s p.1 p.2 -
        regularisedLinearisedKernel 2 χ d f s p.1 p.2|)
    exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (h1m.sub h2m))
  have hpull := lintegral_pulledBackKernel_diff_eq hΦ hs hHmeas
  change (∫⁻ z : Phase, ∫⁻ z' : Phase, H (Φ s 0 z) (Φ s 0 z')
      ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0)) ≤
    ENNReal.ofReal (2 * (Bψ * (Cρ * tailBallR d)))
  rw [hpull]
  exact lintegral_linearisedKernel_diff_le hχ hf hT0 hΦ hs hd hCρ0 hρb hBψ0 hψb hρint

lemma softCutoffScale_le_one {σ : ℝ} (hσ : 0 < σ) {N : ℕ} (hN : 1 ≤ N) :
    softCutoffScale σ N ≤ 1 := by
  unfold softCutoffScale
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by linarith)

theorem exactCoulomb_cutoff_l1_bound {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (hf : SoftProfileCoulomb T0 f)
    (hT0 : 0 < T0) {σ : ℝ} (hσ : 0 < σ)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ s ∈ softTimeInterval T0,
        (∫⁻ z : Phase, ∫⁻ z' : Phase,
            ENNReal.ofReal |pulledBackKernel 2 f Φ s z z' -
              regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ s z z'|
            ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0))
          ≤ ENNReal.ofReal (C * softCutoffScale σ N) := by
  obtain ⟨Bψ, hBψ0, hψb⟩ := hf.score_boundedLipschitz.bounded
  obtain ⟨Cρ, hCρ0, hρb⟩ := soft_exists_spatialDensity_bound hf
  set Ctail : ℝ := ∫ u in Metric.ball (0 : Pos) 2, ‖rieszKernel 2 u‖ with hCtail
  have hCtail0 : 0 ≤ Ctail :=
    setIntegral_nonneg Metric.isOpen_ball.measurableSet (fun u _ => norm_nonneg _)
  refine ⟨2 * (Bψ * (Cρ * Ctail)), ?_, ?_⟩
  · positivity
  intro N hN s hs
  have hNpos : 0 < N := by omega
  have hd : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  have hd1 : softCutoffScale σ N ≤ 1 := softCutoffScale_le_one hσ hN
  have hρint := soft_spatialDensity_integral_eq_one hf hT0 hΦ hs
  have hρs : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ := fun x => hρb s hs x
  have hψs : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ := fun z => hψb s hs z
  have hbound := lintegral_pulledBackKernel_diff_le hχ hf hT0 hΦ hs hd
    hCρ0 hρs hBψ0 hψs hρint
  have htail : tailBallR (softCutoffScale σ N) = softCutoffScale σ N * Ctail :=
    tailBallR_eq (softCutoffScale σ N) hd
  rw [htail] at hbound
  refine hbound.trans_eq ?_
  congr 1
  ring


/-! ## Pairing bound from a pointwise bound and an iterated `L¹` bound -/

lemma abs_kernelPairing_le_of_lintegral {μ : Measure Phase} [SFinite μ]
    {P Q : Phase → Phase → ℝ} {A B : ℝ}
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hPm : Measurable (Function.uncurry P)) (hQm : Measurable (Function.uncurry Q))
    (hP : ∀ z z' : Phase, |P z z'| ≤ A)
    (hQ : (∫⁻ z : Phase, ∫⁻ z' : Phase, ENNReal.ofReal |Q z z'| ∂μ ∂μ)
      ≤ ENNReal.ofReal B) :
    |kernelPairing μ P Q| ≤ A * B := by
  have hQmeas : Measurable (fun p : Phase × Phase => ENNReal.ofReal |Q p.1 p.2|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hQm)
  have hQprod : (∫⁻ p : Phase × Phase, ENNReal.ofReal |Q p.1 p.2| ∂(μ.prod μ))
      ≤ ENNReal.ofReal B := by
    rw [lintegral_prod _ hQmeas.aemeasurable]
    exact hQ
  have hQabs_meas : Measurable (fun p : Phase × Phase => |Q p.1 p.2|) :=
    continuous_abs.measurable.comp hQm
  have hQint : Integrable (fun p : Phase × Phase => |Q p.1 p.2|) (μ.prod μ) := by
    refine ⟨hQabs_meas.aestronglyMeasurable, ?_⟩
    show (∫⁻ p : Phase × Phase, ‖|Q p.1 p.2|‖ₑ ∂(μ.prod μ)) < ⊤
    have heq : (∫⁻ p : Phase × Phase, ‖|Q p.1 p.2|‖ₑ ∂(μ.prod μ)) =
        ∫⁻ p : Phase × Phase, ENNReal.ofReal |Q p.1 p.2| ∂(μ.prod μ) := by
      refine lintegral_congr fun p => ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_abs]
    rw [heq]
    exact lt_of_le_of_lt hQprod ENNReal.ofReal_lt_top
  have hPQmeas : Measurable (fun p : Phase × Phase => |P p.1 p.2 * Q p.1 p.2|) :=
    continuous_abs.measurable.comp (hPm.mul hQm)
  have hPQint : Integrable (fun p : Phase × Phase => |P p.1 p.2 * Q p.1 p.2|) (μ.prod μ) := by
    refine (hQint.const_mul A).mono' hPQmeas.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hP p.1 p.2) (abs_nonneg _)
  have hprod_bound : (∫ p : Phase × Phase, |P p.1 p.2 * Q p.1 p.2| ∂(μ.prod μ)) ≤ A * B := by
    calc (∫ p : Phase × Phase, |P p.1 p.2 * Q p.1 p.2| ∂(μ.prod μ))
        ≤ ∫ p : Phase × Phase, A * |Q p.1 p.2| ∂(μ.prod μ) := by
          refine integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun p => abs_nonneg _) (hQint.const_mul A) ?_
          exact Filter.Eventually.of_forall fun p => by
            change |P p.1 p.2 * Q p.1 p.2| ≤ A * |Q p.1 p.2|
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hP p.1 p.2) (abs_nonneg _)
      _ = A * ∫ p : Phase × Phase, |Q p.1 p.2| ∂(μ.prod μ) := integral_const_mul A _
      _ ≤ A * B := by
          refine mul_le_mul_of_nonneg_left ?_ hA0
          have hnonneg : 0 ≤ ∫ p : Phase × Phase, |Q p.1 p.2| ∂(μ.prod μ) :=
            integral_nonneg fun p => abs_nonneg _
          have hof : ENNReal.ofReal (∫ p : Phase × Phase, |Q p.1 p.2| ∂(μ.prod μ)) ≤
              ENNReal.ofReal B := by
            rw [ofReal_integral_eq_lintegral_ofReal hQint
              (Filter.Eventually.of_forall fun p => abs_nonneg _)]
            exact hQprod
          exact (ENNReal.ofReal_le_ofReal_iff hB0).mp hof
  have hiter : |kernelPairing μ P Q| ≤
      ∫ p : Phase × Phase, |P p.1 p.2 * Q p.1 p.2| ∂(μ.prod μ) := by
    unfold kernelPairing
    have hstep1 : |∫ z : Phase, (∫ z' : Phase, P z z' * Q z z' ∂μ) ∂μ| ≤
        ∫ z : Phase, |∫ z' : Phase, P z z' * Q z z' ∂μ| ∂μ :=
      abs_integral_le_integral_abs
    have hslice_int : Integrable (fun z : Phase =>
        ∫ z' : Phase, |P z z' * Q z z'| ∂μ) μ :=
      hPQint.integral_prod_left
    have hstep2 : (∫ z : Phase, |∫ z' : Phase, P z z' * Q z z' ∂μ| ∂μ) ≤
        ∫ z : Phase, ∫ z' : Phase, |P z z' * Q z z'| ∂μ ∂μ := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => abs_nonneg _)
        hslice_int ?_
      exact Filter.Eventually.of_forall fun z => abs_integral_le_integral_abs
    have hstep3 : (∫ z : Phase, ∫ z' : Phase, |P z z' * Q z z'| ∂μ ∂μ) =
        ∫ p : Phase × Phase, |P p.1 p.2 * Q p.1 p.2| ∂(μ.prod μ) := by
      exact (integral_prod (fun p : Phase × Phase => |P p.1 p.2 * Q p.1 p.2|) hPQint).symm
    exact hstep1.trans (hstep2.trans (le_of_eq hstep3))
  exact hiter.trans hprod_bound


lemma measurable_pulledBackKernel_diff_soft {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (hf : SoftProfileCoulomb T0 f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {s d : ℝ} (hs : s ∈ softTimeInterval T0) (hd : 0 ≤ d) :
    Measurable (fun p : Phase × Phase =>
      pulledBackKernel 2 f Φ s p.1 p.2 -
        regularisedPulledBackKernel 2 χ d f Φ s p.1 p.2) := by
  have hψm : Measurable (fun z : Phase => Φ s 0 z) :=
    (hΦ.pushes_measure s hs).measurable
  have hψfst : Measurable (fun p : Phase × Phase => Φ s 0 p.1) := hψm.comp measurable_fst
  have hψsnd : Measurable (fun p : Phase × Phase => Φ s 0 p.2) := hψm.comp measurable_snd
  have hpos1 : Measurable (fun p : Phase × Phase => position (Φ s 0 p.1)) :=
    measurable_fst.comp hψfst
  have hpos2 : Measurable (fun p : Phase × Phase => position (Φ s 0 p.2)) :=
    measurable_fst.comp hψsnd
  have hψcont : Continuous (fun z : Phase => velocityScore f s z) :=
    continuous_velocityScore_of_softBoundedLipschitz hf.score_boundedLipschitz hs
  have hψscore : Measurable (fun p : Phase × Phase => velocityScore f s (Φ s 0 p.1)) :=
    hψcont.measurable.comp hψfst
  have hEcont : Continuous (fun x : Pos => rieszField 2 f s x) :=
    continuous_rieszField_fixed_soft hf hs
  have hE : Measurable (fun p : Phase × Phase => rieszField 2 f s (position (Φ s 0 p.1))) :=
    hEcont.measurable.comp hpos1
  have hK : Measurable (fun p : Phase × Phase =>
      rieszKernel 2 (position (Φ s 0 p.1) - position (Φ s 0 p.2))) :=
    (RieszChaos.Proofs.pr_rieszKernel_measurable 2).comp (hpos1.sub hpos2)
  have hF : Measurable (fun p : Phase × Phase =>
      linearisedForceKernel 2 f s (Φ s 0 p.1) (Φ s 0 p.2)) := by
    change Measurable (fun p : Phase × Phase =>
      rieszKernel 2 (position (Φ s 0 p.1) - position (Φ s 0 p.2)) -
        rieszField 2 f s (position (Φ s 0 p.1)))
    exact hK.sub hE
  have hLin : Measurable (fun p : Phase × Phase =>
      linearisedKernel 2 f s (Φ s 0 p.1) (Φ s 0 p.2)) := by
    change Measurable (fun p : Phase × Phase =>
      ⟪velocityScore f s (Φ s 0 p.1),
        linearisedForceKernel 2 f s (Φ s 0 p.1) (Φ s 0 p.2)⟫_ℝ)
    exact Measurable.inner hψscore hF
  have hEregCont : Continuous (fun x : Pos => regularisedRieszField 2 χ d f s x) :=
    continuous_regularisedRieszField_fixed_soft hχ hf hs hd
  have hEreg : Measurable (fun p : Phase × Phase =>
      regularisedRieszField 2 χ d f s (position (Φ s 0 p.1))) :=
    hEregCont.measurable.comp hpos1
  have hKcont : Continuous (regularisedKernel 2 χ d) := by
    rcases hd.eq_or_lt with rfl | hpos
    · have hzero : regularisedKernel 2 χ 0 = fun _ => (0 : Pos) := by
        funext z
        rw [regularisedKernel_of_nonpos (by norm_num)]
      rw [hzero]
      exact continuous_const
    · exact continuous_regularisedKernel_two hχ hpos
  have hKreg : Measurable (fun p : Phase × Phase =>
      regularisedKernel 2 χ d (position (Φ s 0 p.1) - position (Φ s 0 p.2))) :=
    hKcont.measurable.comp (hpos1.sub hpos2)
  have hFreg : Measurable (fun p : Phase × Phase =>
      regularisedForceKernel 2 χ d f s (Φ s 0 p.1) (Φ s 0 p.2)) := by
    change Measurable (fun p : Phase × Phase =>
      regularisedKernel 2 χ d (position (Φ s 0 p.1) - position (Φ s 0 p.2)) -
        regularisedRieszField 2 χ d f s (position (Φ s 0 p.1)))
    exact hKreg.sub hEreg
  have hReg : Measurable (fun p : Phase × Phase =>
      regularisedLinearisedKernel 2 χ d f s (Φ s 0 p.1) (Φ s 0 p.2)) := by
    change Measurable (fun p : Phase × Phase =>
      ⟪velocityScore f s (Φ s 0 p.1),
        regularisedForceKernel 2 χ d f s (Φ s 0 p.1) (Φ s 0 p.2)⟫_ℝ)
    exact Measurable.inner hψscore hFreg
  change Measurable (fun p : Phase × Phase =>
    linearisedKernel 2 f s (Φ s 0 p.1) (Φ s 0 p.2) -
      regularisedLinearisedKernel 2 χ d f s (Φ s 0 p.1) (Φ s 0 p.2))
  exact hLin.sub hReg

lemma measurable_Pkernel_operator {σ T0 : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (D : ExactCoulombOperators T0 f χ σ Φ) (N : ℕ)
    {s t : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) :
    Measurable (fun p : Phase × Phase => D.Pkernel N s t p.1 p.2) :=
  (D.Pkernel_phase_contDiff N s hs t ht).continuous.measurable

theorem exactCoulomb_kernelPairing_diff_bound {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0,
        |kernelPairing (vlasovMeasure f 0) (D.ops.Pkernel N s t)
          (fun z z' : Phase => pulledBackKernel 2 f D.Φ s z z' -
            regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z')| ≤ C := by
  obtain ⟨C1, hC10, hC1⟩ := exactCoulomb_cutoff_l1_bound D.base.cutoff D.base.limiting
    D.base.hT0 D.base.hσ0 D.frame
  obtain ⟨Cp, hCp0, hCp⟩ := D.ops.Pkernel_bounded
  refine ⟨Cp * C1, mul_nonneg hCp0 hC10, ?_⟩
  intro N hN s hs t ht
  have hNpos : 0 < N := by omega
  have hdpos : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  have hA0 : 0 ≤ Cp / softCutoffScale σ N := div_nonneg hCp0 hdpos.le
  have hB0 : 0 ≤ C1 * softCutoffScale σ N := mul_nonneg hC10 hdpos.le
  have : SFinite (vlasovMeasure f 0) := inferInstance
  have hP : ∀ z z' : Phase,
      |D.ops.Pkernel N s t z z'| ≤ Cp / softCutoffScale σ N := by
    intro z z'
    have h := hCp N hN s hs t ht z z'
    simpa [div_eq_mul_inv] using h
  have hQ : (∫⁻ z : Phase, ∫⁻ z' : Phase,
      ENNReal.ofReal |pulledBackKernel 2 f D.Φ s z z' -
        regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z'|
      ∂(vlasovMeasure f 0) ∂(vlasovMeasure f 0))
      ≤ ENNReal.ofReal (C1 * softCutoffScale σ N) := by
    simpa using hC1 N hN s hs
  have hPm : Measurable (Function.uncurry (D.ops.Pkernel N s t)) :=
    measurable_Pkernel_operator D.ops N hs ht
  have hQm : Measurable (Function.uncurry (fun z z' : Phase =>
      pulledBackKernel 2 f D.Φ s z z' -
        regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z')) :=
    measurable_pulledBackKernel_diff_soft D.base.cutoff D.base.limiting D.frame hs hdpos.le
  have hpair := abs_kernelPairing_le_of_lintegral (μ := vlasovMeasure f 0)
    hA0 hB0 hPm hQm hP hQ
  refine hpair.trans_eq ?_
  field_simp [hdpos.ne']


theorem exactCoulomb_first_integral_bound_proof {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
      |exactCoulombFirstIntegral D N t| ≤ C * t := by
  obtain ⟨C0, hC0, hbound⟩ := exactCoulomb_kernelPairing_diff_bound D
  refine ⟨C0, hC0, ?_⟩
  intro N hN t ht
  have ht0 : 0 ≤ t := ht.1
  have htT0 : t ∈ softTimeInterval T0 := ⟨ht0, ht.2.trans hT⟩
  let g : ℝ → ℝ := fun s =>
    kernelPairing (vlasovMeasure f 0) (D.ops.Pkernel N s t)
      (fun z z' : Phase => pulledBackKernel 2 f D.Φ s z z' -
        regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s z z')
  have hg_bound : ∀ s ∈ Set.Icc (0 : ℝ) t, |g s| ≤ C0 := by
    intro s hs
    have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans (ht.2.trans hT)⟩
    exact hbound N hN s hsT0 t htT0
  unfold exactCoulombFirstIntegral
  change |∫ s in (0 : ℝ)..t, g s| ≤ C0 * t
  have h1 : |∫ s in (0 : ℝ)..t, g s| ≤ ∫ s in (0 : ℝ)..t, |g s| :=
    intervalIntegral.abs_integral_le_integral_abs ht0
  have h2 : (∫ s in (0 : ℝ)..t, |g s|) ≤ ∫ s in (0 : ℝ)..t, C0 := by
    rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le ht0]
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) t)) := by
      constructor
      rw [Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    haveI := hfin
    refine integral_mono_of_nonneg ?_ (integrable_const C0) ?_
    · exact Filter.Eventually.of_forall fun s => abs_nonneg _
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hg_bound s ⟨hs.1.le, hs.2⟩
  have h3 : (∫ s in (0 : ℝ)..t, C0) = C0 * t := by
    rw [intervalIntegral.integral_const]
    simp [smul_eq_mul]
    ring
  exact h1.trans (h2.trans (le_of_eq h3))


/-! ## Two-scale regularised cutoff estimates (`a <= d`) -/

lemma norm_regularisedKernel_diff_le_ball {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {a d : ℝ} (ha : 0 < a) (had : a ≤ d) (h : Pos) :
    ‖regularisedKernel 2 χ a h - regularisedKernel 2 χ d h‖ ≤
      Set.indicator (Metric.ball (0 : Pos) (2 * d)) (fun y => ‖rieszKernel 2 y‖) h := by
  rw [regularisedKernel_of_pos ha, regularisedKernel_of_pos (lt_of_lt_of_le ha had)]
  have hsplit : (1 - χ (‖h‖ / a)) • rieszKernel 2 h -
      (1 - χ (‖h‖ / d)) • rieszKernel 2 h =
      (χ (‖h‖ / d) - χ (‖h‖ / a)) • rieszKernel 2 h := by
    rw [← sub_smul]
    congr 1
    ring
  rw [hsplit, norm_smul, Real.norm_eq_abs]
  by_cases hmem : h ∈ Metric.ball (0 : Pos) (2 * d)
  · rw [Set.indicator_of_mem hmem]
    have h1 : χ (‖h‖ / a) ∈ Set.Icc (0 : ℝ) 1 :=
      hχ.mem_Icc (div_nonneg (norm_nonneg _) ha.le)
    have h2 : χ (‖h‖ / d) ∈ Set.Icc (0 : ℝ) 1 :=
      hχ.mem_Icc (div_nonneg (norm_nonneg _) (lt_of_lt_of_le ha had).le)
    have habs : |χ (‖h‖ / d) - χ (‖h‖ / a)| ≤ 1 := by
      have := h1.1; have := h1.2; have := h2.1; have := h2.2
      rw [abs_le]
      constructor <;> linarith
    exact mul_le_of_le_one_left (norm_nonneg _) habs
  · rw [Set.indicator_of_notMem hmem]
    have hn : 2 * d ≤ ‖h‖ := by
      by_contra hcon
      apply hmem
      rw [Metric.mem_ball, dist_zero_right]
      exact not_le.mp hcon
    have hd0 : χ (‖h‖ / d) = 0 := by
      apply hχ.eq_zero
      rw [le_div_iff₀ (lt_of_lt_of_le ha had)]
      linarith
    have ha0 : χ (‖h‖ / a) = 0 := by
      apply hχ.eq_zero
      rw [le_div_iff₀ ha]
      nlinarith
    simp [hd0, ha0]

lemma integrable_regularisedKernel_diff {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {a d : ℝ} (ha : 0 < a) (had : a ≤ d) :
    Integrable (fun z : Pos =>
      ‖regularisedKernel 2 χ a z - regularisedKernel 2 χ d z‖) (volume : Measure Pos) := by
  have hbase := integrable_rieszKernel_two_ball_indicator (2 * d)
  refine hbase.mono' ?_ ?_
  · have h1 : Measurable (regularisedKernel 2 χ a) :=
      (continuous_regularisedKernel_two hχ ha).measurable
    have h2 : Measurable (regularisedKernel 2 χ d) :=
      (continuous_regularisedKernel_two hχ (lt_of_lt_of_le ha had)).measurable
    exact (h1.sub h2).norm.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun z => by
      rw [norm_norm]
      exact norm_regularisedKernel_diff_le_ball hχ ha had z

lemma integrable_regularisedKernel_diff_shift {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {a d : ℝ} (ha : 0 < a) (had : a ≤ d) (x : Pos) :
    Integrable (fun y : Pos =>
      ‖regularisedKernel 2 χ a (x - y) - regularisedKernel 2 χ d (x - y)‖)
      (volume : Measure Pos) := by
  have hbase := integrable_rieszKernel_two_ball_indicator (2 * d)
  have hg : Integrable (fun z : Pos =>
      ‖regularisedKernel 2 χ a z - regularisedKernel 2 χ d z‖) (volume : Measure Pos) := by
    refine hbase.mono' ?_ ?_
    · have h1 : Measurable (regularisedKernel 2 χ a) :=
        (continuous_regularisedKernel_two hχ ha).measurable
      have h2 : Measurable (regularisedKernel 2 χ d) :=
        (continuous_regularisedKernel_two hχ (lt_of_lt_of_le ha had)).measurable
      exact (h1.sub h2).norm.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun z => by
        rw [norm_norm]
        exact norm_regularisedKernel_diff_le_ball hχ ha had z
  have hmp := Measure.measurePreserving_sub_left (volume : Measure Pos) x
  have hmeas : AEStronglyMeasurable
      (fun z : Pos => ‖regularisedKernel 2 χ a z - regularisedKernel 2 χ d z‖) volume := by
    have h1 : Measurable (regularisedKernel 2 χ a) :=
      (continuous_regularisedKernel_two hχ ha).measurable
    have h2 : Measurable (regularisedKernel 2 χ d) :=
      (continuous_regularisedKernel_two hχ (lt_of_lt_of_le ha had)).measurable
    exact (h1.sub h2).norm.aestronglyMeasurable
  have h := (hmp.integrable_comp (f := fun y : Pos => x - y) hmeas).mpr hg
  simpa [Function.comp_def] using h

lemma integral_regularisedKernel_diff_le {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {a d : ℝ} (ha : 0 < a) (had : a ≤ d) :
    ∫ z : Pos, ‖regularisedKernel 2 χ a z - regularisedKernel 2 χ d z‖ ∂(volume : Measure Pos) ≤
      tailBallR d := by
  have hpt : ∀ z : Pos, ‖regularisedKernel 2 χ a z - regularisedKernel 2 χ d z‖ ≤
      Set.indicator (Metric.ball (0 : Pos) (2 * d)) (fun y => ‖rieszKernel 2 y‖) z :=
    fun z => norm_regularisedKernel_diff_le_ball hχ ha had z
  have hbase := integrable_rieszKernel_two_ball_indicator (2 * d)
  have hnn : 0 ≤ᵐ[volume] (fun z : Pos =>
      ‖regularisedKernel 2 χ a z - regularisedKernel 2 χ d z‖) :=
    Filter.Eventually.of_forall fun z => norm_nonneg _
  have hle := integral_mono_of_nonneg hnn hbase (Filter.Eventually.of_forall hpt)
  rw [integral_indicator Metric.isOpen_ball.measurableSet] at hle
  exact hle

lemma regularisedRieszField_sub_eq_integral {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (hf : SoftProfileCoulomb T0 f)
    {s a d : ℝ} (hs : s ∈ softTimeInterval T0) (ha : 0 < a) (hd : 0 < d) (x : Pos) :
    regularisedRieszField 2 χ a f s x - regularisedRieszField 2 χ d f s x =
      ∫ y : Pos, spatialDensity f s y •
        (regularisedKernel 2 χ a (x - y) - regularisedKernel 2 χ d (x - y))
        ∂(volume : Measure Pos) := by
  have h1 := integrable_spatialDensity_mul_regularisedKernel_sub hχ ha hf hs x
  have h2 := integrable_spatialDensity_mul_regularisedKernel_sub hχ hd hf hs x
  unfold regularisedRieszField
  rw [← integral_sub h1 h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change spatialDensity f s y • regularisedKernel 2 χ a (x - y) -
      spatialDensity f s y • regularisedKernel 2 χ d (x - y) =
    spatialDensity f s y • (regularisedKernel 2 χ a (x - y) -
      regularisedKernel 2 χ d (x - y))
  rw [smul_sub]

lemma norm_regularisedRieszField_sub_le {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (hf : SoftProfileCoulomb T0 f)
    {s a d Cρ : ℝ} (hs : s ∈ softTimeInterval T0) (ha : 0 < a) (had : a ≤ d)
    (hCρ0 : 0 ≤ Cρ) (hρb : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ) (x : Pos) :
    ‖regularisedRieszField 2 χ a f s x - regularisedRieszField 2 χ d f s x‖ ≤
      Cρ * tailBallR d := by
  have hd : 0 < d := lt_of_lt_of_le ha had
  rw [regularisedRieszField_sub_eq_integral hχ hf hs ha hd x]
  have hdiff_int : Integrable
      (fun y : Pos => ‖regularisedKernel 2 χ a (x - y) -
        regularisedKernel 2 χ d (x - y)‖) (volume : Measure Pos) :=
    integrable_regularisedKernel_diff_shift hχ ha had x
  have hmaj_int : Integrable
      (fun y : Pos => Cρ * ‖regularisedKernel 2 χ a (x - y) -
        regularisedKernel 2 χ d (x - y)‖) (volume : Measure Pos) :=
    hdiff_int.const_mul Cρ
  have hstep1 : ‖∫ y : Pos, spatialDensity f s y •
        (regularisedKernel 2 χ a (x - y) - regularisedKernel 2 χ d (x - y))
        ∂(volume : Measure Pos)‖ ≤
      ∫ y : Pos, Cρ * ‖regularisedKernel 2 χ a (x - y) -
        regularisedKernel 2 χ d (x - y)‖ ∂(volume : Measure Pos) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun y => norm_nonneg _) hmaj_int ?_
    exact Filter.Eventually.of_forall fun y => by
      change ‖spatialDensity f s y •
        (regularisedKernel 2 χ a (x - y) - regularisedKernel 2 χ d (x - y))‖ ≤
        Cρ * ‖regularisedKernel 2 χ a (x - y) - regularisedKernel 2 χ d (x - y)‖
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hρb y) (norm_nonneg _)
  have hstep2 : (∫ y : Pos, Cρ * ‖regularisedKernel 2 χ a (x - y) -
        regularisedKernel 2 χ d (x - y)‖ ∂(volume : Measure Pos)) =
      Cρ * ∫ y : Pos, ‖regularisedKernel 2 χ a (x - y) -
        regularisedKernel 2 χ d (x - y)‖ ∂(volume : Measure Pos) := by
    rw [integral_const_mul]
  have hstep3 : (∫ y : Pos, ‖regularisedKernel 2 χ a (x - y) -
        regularisedKernel 2 χ d (x - y)‖ ∂(volume : Measure Pos)) =
      ∫ z : Pos, ‖regularisedKernel 2 χ a z - regularisedKernel 2 χ d z‖
        ∂(volume : Measure Pos) := by
    rw [← integral_sub_left_eq_self
      (fun z : Pos => ‖regularisedKernel 2 χ a z - regularisedKernel 2 χ d z‖)
      (volume : Measure Pos) x]
  rw [hstep2, hstep3] at hstep1
  exact hstep1.trans (mul_le_mul_of_nonneg_left
    (integral_regularisedKernel_diff_le hχ ha had) hCρ0)


lemma abs_regularisedLinearisedKernel_sub_le {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (hf : SoftProfileCoulomb T0 f)
    {s a d Cρ Bψ : ℝ} (hs : s ∈ softTimeInterval T0) (ha : 0 < a) (had : a ≤ d)
    (hCρ0 : 0 ≤ Cρ) (hρb : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ)
    (hBψ0 : 0 ≤ Bψ) (hψb : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ)
    (z z' : Phase) :
    |regularisedLinearisedKernel 2 χ a f s z z' -
        regularisedLinearisedKernel 2 χ d f s z z'| ≤
      Bψ * (‖regularisedKernel 2 χ a (position z - position z') -
              regularisedKernel 2 χ d (position z - position z')‖ +
            Cρ * tailBallR d) := by
  have hψ := hψb z
  have hEdiff := norm_regularisedRieszField_sub_le hχ hf hs ha had hCρ0 hρb
    (position z)
  have hforce : regularisedForceKernel 2 χ a f s z z' -
      regularisedForceKernel 2 χ d f s z z' =
      (regularisedKernel 2 χ a (position z - position z') -
        regularisedKernel 2 χ d (position z - position z')) -
      (regularisedRieszField 2 χ a f s (position z) -
        regularisedRieszField 2 χ d f s (position z)) := by
    unfold regularisedForceKernel
    abel
  have hinner : regularisedLinearisedKernel 2 χ a f s z z' -
      regularisedLinearisedKernel 2 χ d f s z z' =
      ⟪velocityScore f s z, regularisedForceKernel 2 χ a f s z z' -
        regularisedForceKernel 2 χ d f s z z'⟫_ℝ := by
    unfold regularisedLinearisedKernel
    rw [inner_sub_right]
  rw [hinner, hforce]
  have h1 : |⟪velocityScore f s z, (regularisedKernel 2 χ a (position z - position z') -
        regularisedKernel 2 χ d (position z - position z')) -
      (regularisedRieszField 2 χ a f s (position z) -
        regularisedRieszField 2 χ d f s (position z))⟫_ℝ| ≤
      ‖velocityScore f s z‖ * ‖(regularisedKernel 2 χ a (position z - position z') -
        regularisedKernel 2 χ d (position z - position z')) -
      (regularisedRieszField 2 χ a f s (position z) -
        regularisedRieszField 2 χ d f s (position z))‖ := by
    have h := norm_inner_le_norm (𝕜 := ℝ) (velocityScore f s z)
      ((regularisedKernel 2 χ a (position z - position z') -
        regularisedKernel 2 χ d (position z - position z')) -
      (regularisedRieszField 2 χ a f s (position z) -
        regularisedRieszField 2 χ d f s (position z)))
    simpa [Real.norm_eq_abs] using h
  have hnormE : ‖regularisedRieszField 2 χ a f s (position z) -
      regularisedRieszField 2 χ d f s (position z)‖ ≤ Cρ * tailBallR d := hEdiff
  have h2 : ‖(regularisedKernel 2 χ a (position z - position z') -
        regularisedKernel 2 χ d (position z - position z')) -
      (regularisedRieszField 2 χ a f s (position z) -
        regularisedRieszField 2 χ d f s (position z))‖ ≤
      ‖regularisedKernel 2 χ a (position z - position z') -
        regularisedKernel 2 χ d (position z - position z')‖ + Cρ * tailBallR d :=
    (norm_sub_le _ _).trans (add_le_add_right hnormE _)
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (hψb z) (add_nonneg (norm_nonneg _)
      (mul_nonneg hCρ0 (tailBallR_nonneg d)))))

lemma lintegral_rieszKernel_cutoff_diff_mu_left {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (hf : SoftProfileCoulomb T0 f)
    {s a d Cρ : ℝ} (hs : s ∈ softTimeInterval T0) (ha : 0 < a) (had : a ≤ d)
    (hCρ0 : 0 ≤ Cρ) (hρb : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ)
    (hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1)
    (x0 : Pos) :
    (∫⁻ z : Phase, ENNReal.ofReal
        ‖regularisedKernel 2 χ a (x0 - position z) -
          regularisedKernel 2 χ d (x0 - position z)‖
        ∂(vlasovMeasure f s)) ≤ ENNReal.ofReal (Cρ * tailBallR d) := by
  have hd : 0 < d := lt_of_lt_of_le ha had
  have hGmeas_pos : Measurable (fun x : Pos => ENNReal.ofReal
      ‖regularisedKernel 2 χ a (x0 - x) - regularisedKernel 2 χ d (x0 - x)‖) := by
    have h1 : Continuous (fun x : Pos => regularisedKernel 2 χ a (x0 - x)) :=
      (continuous_regularisedKernel_two hχ ha).comp (continuous_const.sub continuous_id)
    have h2 : Continuous (fun x : Pos => regularisedKernel 2 χ d (x0 - x)) :=
      (continuous_regularisedKernel_two hχ hd).comp (continuous_const.sub continuous_id)
    exact ENNReal.measurable_ofReal.comp (h1.sub h2).norm.measurable
  have hGmeas : Measurable (fun z : Phase => ENNReal.ofReal
      ‖regularisedKernel 2 χ a (x0 - position z) -
        regularisedKernel 2 χ d (x0 - position z)‖) :=
    hGmeas_pos.comp (measurable_fst : Measurable fun z : Phase => position z)
  rw [lintegral_vlasovMeasure_eq hf hs hGmeas]
  simp only [position]
  rw [lintegral_density_mul_position hf hs hGmeas_pos]
  calc (∫⁻ x : Pos, ENNReal.ofReal (spatialDensity f s x) *
        ENNReal.ofReal ‖regularisedKernel 2 χ a (x0 - x) -
          regularisedKernel 2 χ d (x0 - x)‖ ∂(volume : Measure Pos))
      ≤ ∫⁻ x : Pos, ENNReal.ofReal Cρ *
          ENNReal.ofReal ‖regularisedKernel 2 χ a (x0 - x) -
            regularisedKernel 2 χ d (x0 - x)‖ ∂(volume : Measure Pos) := by
        refine lintegral_mono fun x => ?_
        have hb : ENNReal.ofReal (spatialDensity f s x) ≤ ENNReal.ofReal Cρ :=
          ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hρb x))
        exact mul_le_mul_of_nonneg_right hb zero_le
    _ = ENNReal.ofReal Cρ * ∫⁻ x : Pos,
          ENNReal.ofReal ‖regularisedKernel 2 χ a (x0 - x) -
            regularisedKernel 2 χ d (x0 - x)‖ ∂(volume : Measure Pos) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal Cρ * ∫⁻ h : Pos,
          ENNReal.ofReal ‖regularisedKernel 2 χ a h -
            regularisedKernel 2 χ d h‖ ∂(volume : Measure Pos) := by
        rw [lintegral_sub_left_eq_self (μ := (volume : Measure Pos))
          (fun h : Pos => ENNReal.ofReal ‖regularisedKernel 2 χ a h -
            regularisedKernel 2 χ d h‖) x0]
    _ ≤ ENNReal.ofReal Cρ * ENNReal.ofReal (tailBallR d) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        rw [← ofReal_integral_eq_lintegral_ofReal
          (integrable_regularisedKernel_diff hχ ha had)
          (Filter.Eventually.of_forall fun h => norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (integral_regularisedKernel_diff_le hχ ha had)
    _ = ENNReal.ofReal (Cρ * tailBallR d) := by
        rw [← ENNReal.ofReal_mul hCρ0]


lemma regularisedKernel_neg {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 ≤ R)
    (x : Pos) :
    regularisedKernel 2 χ R (-x) = -regularisedKernel 2 χ R x := by
  rcases hR.eq_or_lt with rfl | hRpos
  · rw [regularisedKernel_of_nonpos (α := 2) (χ := χ) (R := 0) (by norm_num),
      regularisedKernel_of_nonpos (α := 2) (χ := χ) (R := 0) (by norm_num)]
    simp
  · rw [regularisedKernel_of_pos hRpos, regularisedKernel_of_pos hRpos,
      norm_neg, rieszKernel_neg, smul_neg]

lemma norm_regularisedKernel_diff_neg {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (x : Pos) :
    ‖regularisedKernel 2 χ a (-x) - regularisedKernel 2 χ d (-x)‖ =
      ‖regularisedKernel 2 χ a x - regularisedKernel 2 χ d x‖ := by
  rw [regularisedKernel_neg hχ ha, regularisedKernel_neg hχ hd]
  have h : -regularisedKernel 2 χ a x - -regularisedKernel 2 χ d x =
      -(regularisedKernel 2 χ a x - regularisedKernel 2 χ d x) := by abel
  rw [h, norm_neg]

lemma lintegral_rieszKernel_cutoff_diff_mu_right {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (hf : SoftProfileCoulomb T0 f)
    {s a d Cρ : ℝ} (hs : s ∈ softTimeInterval T0) (ha : 0 < a) (had : a ≤ d)
    (hCρ0 : 0 ≤ Cρ) (hρb : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ)
    (hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1)
    (x0 : Pos) :
    (∫⁻ z : Phase, ENNReal.ofReal
        ‖regularisedKernel 2 χ a (position z - x0) -
          regularisedKernel 2 χ d (position z - x0)‖
        ∂(vlasovMeasure f s)) ≤ ENNReal.ofReal (Cρ * tailBallR d) := by
  have hEq : (fun z : Phase => ENNReal.ofReal
      ‖regularisedKernel 2 χ a (position z - x0) -
        regularisedKernel 2 χ d (position z - x0)‖) =
      (fun z : Phase => ENNReal.ofReal
        ‖regularisedKernel 2 χ a (x0 - position z) -
          regularisedKernel 2 χ d (x0 - position z)‖) := by
    funext z
    rw [← neg_sub (position z) x0]
    exact congrArg ENNReal.ofReal
      (norm_regularisedKernel_diff_neg hχ ha.le (lt_of_lt_of_le ha had).le
        (position z - x0)).symm
  rw [hEq]
  exact lintegral_rieszKernel_cutoff_diff_mu_left hχ hf hs ha had hCρ0 hρb hρint x0


lemma measurable_regularisedLinearisedKernel_slice_fst {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (hf : SoftProfileCoulomb T0 f)
    {s c : ℝ} (hs : s ∈ softTimeInterval T0) (hc : 0 ≤ c) (u : Phase) :
    Measurable (fun v : Phase => regularisedLinearisedKernel 2 χ c f s u v) := by
  have hψ : Continuous (fun z : Phase => velocityScore f s z) :=
    continuous_velocityScore_of_softBoundedLipschitz hf.score_boundedLipschitz hs
  have hE : Continuous (fun x : Pos => regularisedRieszField 2 χ c f s x) :=
    continuous_regularisedRieszField_fixed_soft hχ hf hs hc
  have hKcont : Continuous (regularisedKernel 2 χ c) := by
    rcases hc.eq_or_lt with rfl | hpos
    · have hzero : regularisedKernel 2 χ 0 = fun _ => (0 : Pos) := by
        funext z
        rw [regularisedKernel_of_nonpos (by norm_num)]
      rw [hzero]; exact continuous_const
    · exact continuous_regularisedKernel_two hχ hpos
  have hK : Measurable (fun v : Phase => regularisedKernel 2 χ c (position u - position v)) :=
    hKcont.measurable.comp (continuous_const.sub continuous_fst).measurable
  have hF : Measurable (fun v : Phase =>
      regularisedForceKernel 2 χ c f s u v) := by
    change Measurable (fun v : Phase =>
      regularisedKernel 2 χ c (position u - position v) -
        regularisedRieszField 2 χ c f s (position u))
    exact hK.sub measurable_const
  have hψm : Measurable (fun _v : Phase => velocityScore f s u) := measurable_const
  have hinner : Measurable (fun v : Phase =>
      ⟪velocityScore f s u, regularisedForceKernel 2 χ c f s u v⟫_ℝ) :=
    Measurable.inner hψm hF
  simpa [regularisedLinearisedKernel] using hinner

lemma measurable_regularisedLinearisedKernel_slice_snd {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (hf : SoftProfileCoulomb T0 f)
    {s c : ℝ} (hs : s ∈ softTimeInterval T0) (hc : 0 ≤ c) (v : Phase) :
    Measurable (fun u : Phase => regularisedLinearisedKernel 2 χ c f s u v) := by
  have hψ : Continuous (fun z : Phase => velocityScore f s z) :=
    continuous_velocityScore_of_softBoundedLipschitz hf.score_boundedLipschitz hs
  have hE : Continuous (fun x : Pos => regularisedRieszField 2 χ c f s x) :=
    continuous_regularisedRieszField_fixed_soft hχ hf hs hc
  have hKcont : Continuous (regularisedKernel 2 χ c) := by
    rcases hc.eq_or_lt with rfl | hpos
    · have hzero : regularisedKernel 2 χ 0 = fun _ => (0 : Pos) := by
        funext z
        rw [regularisedKernel_of_nonpos (by norm_num)]
      rw [hzero]; exact continuous_const
    · exact continuous_regularisedKernel_two hχ hpos
  have hK : Measurable (fun u : Phase => regularisedKernel 2 χ c (position u - position v)) :=
    hKcont.measurable.comp (continuous_fst.sub continuous_const).measurable
  have hEpos : Measurable (fun u : Phase => regularisedRieszField 2 χ c f s (position u)) :=
    hE.measurable.comp (measurable_fst : Measurable fun u : Phase => position u)
  have hF : Measurable (fun u : Phase =>
      regularisedForceKernel 2 χ c f s u v) := by
    change Measurable (fun u : Phase =>
      regularisedKernel 2 χ c (position u - position v) -
        regularisedRieszField 2 χ c f s (position u))
    exact hK.sub hEpos
  have hinner : Measurable (fun u : Phase =>
      ⟪velocityScore f s u, regularisedForceKernel 2 χ c f s u v⟫_ℝ) :=
    Measurable.inner (hψ.measurable) hF
  simpa [regularisedLinearisedKernel] using hinner


lemma lintegral_regularisedPulledBackKernel_diff_row {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {s a d Cρ Bψ : ℝ} (hs : s ∈ softTimeInterval T0) (ha : 0 < a) (had : a ≤ d)
    (hCρ0 : 0 ≤ Cρ) (hρb : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ)
    (hBψ0 : 0 ≤ Bψ) (hψb : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ)
    (hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1)
    (z : Phase) :
    (∫⁻ z' : Phase, ENNReal.ofReal
        |regularisedPulledBackKernel 2 χ a f Φ s z z' -
          regularisedPulledBackKernel 2 χ d f Φ s z z'| ∂(vlasovMeasure f 0))
      ≤ ENNReal.ofReal (2 * (Bψ * (Cρ * tailBallR d))) := by
  have hd : 0 < d := lt_of_lt_of_le ha had
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure hf hT0 hΦ hs
  let u : Phase := Φ s 0 z
  let c : ℝ := Cρ * tailBallR d
  have hc0 : 0 ≤ c := mul_nonneg hCρ0 (tailBallR_nonneg d)
  let q : Phase → ℝ := fun v =>
    regularisedLinearisedKernel 2 χ a f s u v -
      regularisedLinearisedKernel 2 χ d f s u v
  have hqmeas : Measurable (fun v : Phase => ENNReal.ofReal |q v|) := by
    have h1 := measurable_regularisedLinearisedKernel_slice_fst hχ hf hs ha.le u
    have h2 := measurable_regularisedLinearisedKernel_slice_fst hχ hf hs hd.le u
    exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (h1.sub h2))
  have hL : (∫⁻ z' : Phase, ENNReal.ofReal
      |regularisedPulledBackKernel 2 χ a f Φ s z z' -
        regularisedPulledBackKernel 2 χ d f Φ s z z'| ∂(vlasovMeasure f 0)) =
      ∫⁻ v : Phase, ENNReal.ofReal |q v| ∂(vlasovMeasure f s) := by
    have hcomp := (hΦ.pushes_measure s hs).lintegral_comp
      (f := fun v : Phase => ENNReal.ofReal |q v|) hqmeas
    simpa [Function.comp_def, q, u, regularisedPulledBackKernel] using hcomp
  rw [hL]
  let A : Phase → ENNReal := fun v => ENNReal.ofReal
    ‖regularisedKernel 2 χ a (position u - position v) -
      regularisedKernel 2 χ d (position u - position v)‖
  have hAmeas : Measurable A := by
    have h1 : Continuous (fun v : Phase => regularisedKernel 2 χ a (position u - position v)) :=
      (continuous_regularisedKernel_two hχ ha).comp (continuous_const.sub continuous_fst)
    have h2 : Continuous (fun v : Phase => regularisedKernel 2 χ d (position u - position v)) :=
      (continuous_regularisedKernel_two hχ hd).comp (continuous_const.sub continuous_fst)
    exact ENNReal.measurable_ofReal.comp (h1.sub h2).norm.measurable
  have hpt : ∀ v : Phase, ENNReal.ofReal |q v| ≤
      ENNReal.ofReal Bψ * (A v + ENNReal.ofReal c) := by
    intro v
    have h := abs_regularisedLinearisedKernel_sub_le hχ hf hs ha had hCρ0 hρb hBψ0 hψb u v
    calc ENNReal.ofReal |q v|
        ≤ ENNReal.ofReal (Bψ * (‖regularisedKernel 2 χ a (position u - position v) -
              regularisedKernel 2 χ d (position u - position v)‖ + c)) :=
          ENNReal.ofReal_le_ofReal h
      _ = ENNReal.ofReal Bψ * ENNReal.ofReal
            (‖regularisedKernel 2 χ a (position u - position v) -
              regularisedKernel 2 χ d (position u - position v)‖ + c) := by
          rw [ENNReal.ofReal_mul hBψ0]
      _ = ENNReal.ofReal Bψ * (A v + ENNReal.ofReal c) := by
          rw [ENNReal.ofReal_add (norm_nonneg _) hc0]
  have hint_le := lintegral_mono (μ := vlasovMeasure f s) hpt
  have hA_bound : (∫⁻ v : Phase, A v ∂(vlasovMeasure f s)) ≤ ENNReal.ofReal c := by
    simpa [A, c] using
      lintegral_rieszKernel_cutoff_diff_mu_left hχ hf hs ha had hCρ0 hρb hρint (position u)
  have hsplit : (∫⁻ v : Phase, ENNReal.ofReal Bψ * (A v + ENNReal.ofReal c)
        ∂(vlasovMeasure f s)) =
      ENNReal.ofReal Bψ * ((∫⁻ v : Phase, A v ∂(vlasovMeasure f s)) +
        ENNReal.ofReal c) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    rw [lintegral_add_left hAmeas (fun _ => ENNReal.ofReal c)]
    rw [lintegral_const, measure_univ, mul_one]
  calc (∫⁻ v : Phase, ENNReal.ofReal |q v| ∂(vlasovMeasure f s))
      ≤ ENNReal.ofReal Bψ * ((∫⁻ v : Phase, A v ∂(vlasovMeasure f s)) +
          ENNReal.ofReal c) := hsplit ▸ hint_le
    _ ≤ ENNReal.ofReal Bψ * (ENNReal.ofReal c + ENNReal.ofReal c) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        exact add_le_add hA_bound le_rfl
    _ = ENNReal.ofReal (2 * (Bψ * (Cρ * tailBallR d))) := by
        have hcc : ENNReal.ofReal c + ENNReal.ofReal c = ENNReal.ofReal (2 * c) := by
          rw [← ENNReal.ofReal_add hc0 hc0]
          congr 1; ring
        rw [hcc, ← ENNReal.ofReal_mul hBψ0]
        congr 1
        simp only [c]
        ring

lemma lintegral_regularisedPulledBackKernel_diff_col {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {s a d Cρ Bψ : ℝ} (hs : s ∈ softTimeInterval T0) (ha : 0 < a) (had : a ≤ d)
    (hCρ0 : 0 ≤ Cρ) (hρb : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ)
    (hBψ0 : 0 ≤ Bψ) (hψb : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ)
    (hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1)
    (z' : Phase) :
    (∫⁻ z : Phase, ENNReal.ofReal
        |regularisedPulledBackKernel 2 χ a f Φ s z z' -
          regularisedPulledBackKernel 2 χ d f Φ s z z'| ∂(vlasovMeasure f 0))
      ≤ ENNReal.ofReal (2 * (Bψ * (Cρ * tailBallR d))) := by
  have hd : 0 < d := lt_of_lt_of_le ha had
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure hf hT0 hΦ hs
  let v0 : Phase := Φ s 0 z'
  let c : ℝ := Cρ * tailBallR d
  have hc0 : 0 ≤ c := mul_nonneg hCρ0 (tailBallR_nonneg d)
  let q : Phase → ℝ := fun u =>
    regularisedLinearisedKernel 2 χ a f s u v0 -
      regularisedLinearisedKernel 2 χ d f s u v0
  have hqmeas : Measurable (fun u : Phase => ENNReal.ofReal |q u|) := by
    have h1 := measurable_regularisedLinearisedKernel_slice_snd hχ hf hs ha.le v0
    have h2 := measurable_regularisedLinearisedKernel_slice_snd hχ hf hs hd.le v0
    exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (h1.sub h2))
  have hL : (∫⁻ z : Phase, ENNReal.ofReal
      |regularisedPulledBackKernel 2 χ a f Φ s z z' -
        regularisedPulledBackKernel 2 χ d f Φ s z z'| ∂(vlasovMeasure f 0)) =
      ∫⁻ u : Phase, ENNReal.ofReal |q u| ∂(vlasovMeasure f s) := by
    have hcomp := (hΦ.pushes_measure s hs).lintegral_comp
      (f := fun u : Phase => ENNReal.ofReal |q u|) hqmeas
    simpa [Function.comp_def, q, v0, regularisedPulledBackKernel] using hcomp
  rw [hL]
  let A : Phase → ENNReal := fun u => ENNReal.ofReal
    ‖regularisedKernel 2 χ a (position u - position v0) -
      regularisedKernel 2 χ d (position u - position v0)‖
  have hAmeas : Measurable A := by
    have h1 : Continuous (fun u : Phase => regularisedKernel 2 χ a (position u - position v0)) :=
      (continuous_regularisedKernel_two hχ ha).comp (continuous_fst.sub continuous_const)
    have h2 : Continuous (fun u : Phase => regularisedKernel 2 χ d (position u - position v0)) :=
      (continuous_regularisedKernel_two hχ hd).comp (continuous_fst.sub continuous_const)
    exact ENNReal.measurable_ofReal.comp (h1.sub h2).norm.measurable
  have hpt : ∀ u : Phase, ENNReal.ofReal |q u| ≤
      ENNReal.ofReal Bψ * (A u + ENNReal.ofReal c) := by
    intro u
    have h := abs_regularisedLinearisedKernel_sub_le hχ hf hs ha had hCρ0 hρb hBψ0 hψb u v0
    calc ENNReal.ofReal |q u|
        ≤ ENNReal.ofReal (Bψ * (‖regularisedKernel 2 χ a (position u - position v0) -
              regularisedKernel 2 χ d (position u - position v0)‖ + c)) :=
          ENNReal.ofReal_le_ofReal h
      _ = ENNReal.ofReal Bψ * ENNReal.ofReal
            (‖regularisedKernel 2 χ a (position u - position v0) -
              regularisedKernel 2 χ d (position u - position v0)‖ + c) := by
          rw [ENNReal.ofReal_mul hBψ0]
      _ = ENNReal.ofReal Bψ * (A u + ENNReal.ofReal c) := by
          rw [ENNReal.ofReal_add (norm_nonneg _) hc0]
  have hint_le := lintegral_mono (μ := vlasovMeasure f s) hpt
  have hA_bound : (∫⁻ u : Phase, A u ∂(vlasovMeasure f s)) ≤ ENNReal.ofReal c := by
    simpa [A, c] using
      lintegral_rieszKernel_cutoff_diff_mu_right hχ hf hs ha had hCρ0 hρb hρint (position v0)
  have hsplit : (∫⁻ u : Phase, ENNReal.ofReal Bψ * (A u + ENNReal.ofReal c)
        ∂(vlasovMeasure f s)) =
      ENNReal.ofReal Bψ * ((∫⁻ u : Phase, A u ∂(vlasovMeasure f s)) +
        ENNReal.ofReal c) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    rw [lintegral_add_left hAmeas (fun _ => ENNReal.ofReal c)]
    rw [lintegral_const, measure_univ, mul_one]
  calc (∫⁻ u : Phase, ENNReal.ofReal |q u| ∂(vlasovMeasure f s))
      ≤ ENNReal.ofReal Bψ * ((∫⁻ u : Phase, A u ∂(vlasovMeasure f s)) +
          ENNReal.ofReal c) := hsplit ▸ hint_le
    _ ≤ ENNReal.ofReal Bψ * (ENNReal.ofReal c + ENNReal.ofReal c) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        exact add_le_add hA_bound le_rfl
    _ = ENNReal.ofReal (2 * (Bψ * (Cρ * tailBallR d))) := by
        have hcc : ENNReal.ofReal c + ENNReal.ofReal c = ENNReal.ofReal (2 * c) := by
          rw [← ENNReal.ofReal_add hc0 hc0]
          congr 1; ring
        rw [hcc, ← ENNReal.ofReal_mul hBψ0]
        congr 1
        simp only [c]
        ring


lemma measurable_regularisedLinearisedKernel_comp_flow {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (hf : SoftProfileCoulomb T0 f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {s c : ℝ} (hs : s ∈ softTimeInterval T0) (hc : 0 ≤ c) :
    Measurable (fun p : Phase × Phase =>
      regularisedLinearisedKernel 2 χ c f s (Φ s 0 p.1) (Φ s 0 p.2)) := by
  have hψm : Measurable (fun z : Phase => Φ s 0 z) :=
    (hΦ.pushes_measure s hs).measurable
  have hψfst : Measurable (fun p : Phase × Phase => Φ s 0 p.1) := hψm.comp measurable_fst
  have hψsnd : Measurable (fun p : Phase × Phase => Φ s 0 p.2) := hψm.comp measurable_snd
  have hpos1 : Measurable (fun p : Phase × Phase => position (Φ s 0 p.1)) :=
    measurable_fst.comp hψfst
  have hpos2 : Measurable (fun p : Phase × Phase => position (Φ s 0 p.2)) :=
    measurable_fst.comp hψsnd
  have hψcont : Continuous (fun z : Phase => velocityScore f s z) :=
    continuous_velocityScore_of_softBoundedLipschitz hf.score_boundedLipschitz hs
  have hψscore : Measurable (fun p : Phase × Phase => velocityScore f s (Φ s 0 p.1)) :=
    hψcont.measurable.comp hψfst
  have hEregCont : Continuous (fun x : Pos => regularisedRieszField 2 χ c f s x) :=
    continuous_regularisedRieszField_fixed_soft hχ hf hs hc
  have hEreg : Measurable (fun p : Phase × Phase =>
      regularisedRieszField 2 χ c f s (position (Φ s 0 p.1))) :=
    hEregCont.measurable.comp hpos1
  have hKcont : Continuous (regularisedKernel 2 χ c) := by
    rcases hc.eq_or_lt with rfl | hpos
    · have hzero : regularisedKernel 2 χ 0 = fun _ => (0 : Pos) := by
        funext z
        rw [regularisedKernel_of_nonpos (by norm_num)]
      rw [hzero]
      exact continuous_const
    · exact continuous_regularisedKernel_two hχ hpos
  have hKreg : Measurable (fun p : Phase × Phase =>
      regularisedKernel 2 χ c (position (Φ s 0 p.1) - position (Φ s 0 p.2))) :=
    hKcont.measurable.comp (hpos1.sub hpos2)
  have hFreg : Measurable (fun p : Phase × Phase =>
      regularisedForceKernel 2 χ c f s (Φ s 0 p.1) (Φ s 0 p.2)) := by
    change Measurable (fun p : Phase × Phase =>
      regularisedKernel 2 χ c (position (Φ s 0 p.1) - position (Φ s 0 p.2)) -
        regularisedRieszField 2 χ c f s (position (Φ s 0 p.1)))
    exact hKreg.sub hEreg
  change Measurable (fun p : Phase × Phase =>
    ⟪velocityScore f s (Φ s 0 p.1),
      regularisedForceKernel 2 χ c f s (Φ s 0 p.1) (Φ s 0 p.2)⟫_ℝ)
  exact Measurable.inner hψscore hFreg

lemma measurable_regularisedPulledBackKernel_diff_soft {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (hf : SoftProfileCoulomb T0 f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {s a d : ℝ} (hs : s ∈ softTimeInterval T0) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    Measurable (fun p : Phase × Phase =>
      regularisedPulledBackKernel 2 χ a f Φ s p.1 p.2 -
        regularisedPulledBackKernel 2 χ d f Φ s p.1 p.2) := by
  have h1 := measurable_regularisedLinearisedKernel_comp_flow hχ hf hΦ hs ha
  have h2 := measurable_regularisedLinearisedKernel_comp_flow hχ hf hΦ hs hd
  have hfun : (fun p : Phase × Phase =>
      regularisedPulledBackKernel 2 χ a f Φ s p.1 p.2 -
        regularisedPulledBackKernel 2 χ d f Φ s p.1 p.2) =
      (fun p : Phase × Phase =>
        regularisedLinearisedKernel 2 χ a f s (Φ s 0 p.1) (Φ s 0 p.2) -
          regularisedLinearisedKernel 2 χ d f s (Φ s 0 p.1) (Φ s 0 p.2)) := by
    funext p; rfl
  rw [hfun]
  exact h1.sub h2

end RieszChaos.ProofsB
