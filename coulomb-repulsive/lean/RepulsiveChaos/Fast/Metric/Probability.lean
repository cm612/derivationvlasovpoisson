module
public import RepulsiveChaos.Fast.Metric.Clusters

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical Topology

noncomputable def softmaxProbabilityDensity {d : ℕ} (φ : Space d → ℝ) (center : Space d)
    (R u : ℝ) (z ξ : Space d) : ℝ≥0 :=
  (softmaxWeight φ center R u z ξ/softmaxZ φ center R u z).toNNReal

noncomputable def softmaxProbability {d : ℕ} (φ : Space d → ℝ) (center : Space d)
    (R u : ℝ) (z : Space d) : Measure (Space d) :=
  (volume.restrict (Metric.closedBall 0 1)).withDensity
    (fun ξ => (softmaxProbabilityDensity φ center R u z ξ : ℝ≥0∞))

theorem softmaxProbabilityDensity_meas {d : ℕ} (hd : 1 ≤ d) {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) {R u : ℝ} (hR : 0 < R) (hu : 0 < u) (z : Space d) :
    Measurable (softmaxProbabilityDensity φ center R u z) := by
  unfold softmaxProbabilityDensity
  exact (continuous_real_toNNReal.comp ((softmax_weight_facts hd hφ center hR hu z).1.div_const _)).measurable

theorem softmaxProbabilityDensity_coe {d : ℕ} (hd : 1 ≤ d) {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) {R u : ℝ} (hR : 0 < R) (hu : 0 < u) (z ξ : Space d) :
    (softmaxProbabilityDensity φ center R u z ξ : ℝ) =
      softmaxWeight φ center R u z ξ/softmaxZ φ center R u z := by
  unfold softmaxProbabilityDensity
  exact Real.coe_toNNReal _ (div_nonneg (Real.exp_pos _).le (softmax_weight_facts hd hφ center hR hu z).2.2.le)

theorem softmaxProbability_integral {d : ℕ} (hd : 1 ≤ d) {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) {R u : ℝ} (hR : 0 < R) (hu : 0 < u) (z : Space d) (g : Space d → ℝ) :
    (∫ ξ, g ξ ∂softmaxProbability φ center R u z) =
      (∫ ξ in Metric.closedBall (0:Space d) 1, g ξ*softmaxWeight φ center R u z ξ)/softmaxZ φ center R u z := by
  unfold softmaxProbability
  rw [integral_withDensity_eq_integral_smul (softmaxProbabilityDensity_meas hd hφ center hR hu z),
    ← integral_div]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [NNReal.smul_def,smul_eq_mul,softmaxProbabilityDensity_coe hd hφ center hR hu]
  ring

theorem softmaxProbability_isProbability {d : ℕ} (hd : 1 ≤ d) {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) {R u : ℝ} (hR : 0 < R) (hu : 0 < u) (z : Space d) :
    IsProbabilityMeasure (softmaxProbability φ center R u z) := by
  have hZ := (softmax_weight_facts hd hφ center hR hu z).2.2
  have hi := (softmax_weight_facts hd hφ center hR hu z).2.1
  constructor
  unfold softmaxProbability
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have he (ξ : Space d) : (softmaxProbabilityDensity φ center R u z ξ : ℝ≥0∞) =
      ENNReal.ofReal (softmaxWeight φ center R u z ξ/softmaxZ φ center R u z) := rfl
  simp_rw [he]
  have hi' : IntegrableOn (fun ξ => softmaxWeight φ center R u z ξ/softmaxZ φ center R u z)
      (Metric.closedBall (0:Space d) 1) := by
    change Integrable _ (volume.restrict (Metric.closedBall (0:Space d) 1))
    simpa [div_eq_mul_inv] using hi.mul_const (softmaxZ φ center R u z)⁻¹
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (Filter.Eventually.of_forall (fun ξ =>
      div_nonneg (Real.exp_pos _).le hZ.le)),integral_div]
  change ENNReal.ofReal (softmaxZ φ center R u z/softmaxZ φ center R u z) = 1
  rw [div_self hZ.ne',ENNReal.ofReal_one]

theorem softmaxProbability_set {d : ℕ} (hd : 1 ≤ d) {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) {R u : ℝ} (hR : 0 < R) (hu : 0 < u) (z : Space d)
    {K : Set (Space d)} (hm : MeasurableSet K) (hK : K ⊆ Metric.closedBall 0 1) :
    (softmaxProbability φ center R u z).real K =
      (∫ ξ in K, softmaxWeight φ center R u z ξ)/softmaxZ φ center R u z := by
  rw [← integral_indicator_one hm,softmaxProbability_integral hd hφ center hR hu]
  congr 1
  have he : (fun ξ => K.indicator (1 : Space d → ℝ) ξ*softmaxWeight φ center R u z ξ) =
      K.indicator (softmaxWeight φ center R u z) := by
    funext ξ
    by_cases h : ξ ∈ K <;> simp [h]
  rw [he,integral_indicator hm,Measure.restrict_restrict hm,inter_eq_left.mpr hK]

theorem softmaxProbability_inner_memLp {d : ℕ} (hd : 1 ≤ d) {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) {R u : ℝ} (hR : 0 < R) (hu : 0 < u) (z h : Space d) :
    MemLp (fun ξ => inner ℝ ξ h) 2 (softmaxProbability φ center R u z) := by
  apply (memLp_two_iff_integrable_sq (continuous_id.inner (𝕜:=ℝ) (continuous_const (y:=h))).aestronglyMeasurable).2
  unfold softmaxProbability
  rw [integrable_withDensity_iff_integrable_smul (softmaxProbabilityDensity_meas hd hφ center hR hu z)]
  have hc : Continuous (fun ξ => ((softmaxProbabilityDensity φ center R u z ξ : ℝ) * (inner ℝ ξ h)^2)) := by
    have h₁ : Continuous (softmaxProbabilityDensity φ center R u z) :=
      continuous_real_toNNReal.comp ((softmax_weight_facts hd hφ center hR hu z).1.div_const _)
    exact (NNReal.continuous_coe.comp h₁).mul ((continuous_id.inner (𝕜:=ℝ) continuous_const).pow _)
  change Integrable (fun ξ => (softmaxProbabilityDensity φ center R u z ξ : ℝ)*(inner ℝ ξ h)^2) (volume.restrict (Metric.closedBall (0:Space d) 1))
  exact hc.continuousOn.integrableOn_compact (μ:=volume) (isCompact_closedBall _ _)

theorem softmaxProbability_var {d : ℕ} (hd : 1 ≤ d) {φ : Space d → ℝ} (hφ : ConvexLip φ)
    (center : Space d) {R u : ℝ} (hR : 0 < R) (hu : 0 < u) (z h : Space d) :
    (∫ ξ, (inner ℝ ξ h-∫ η, inner ℝ η h ∂softmaxProbability φ center R u z)^2 ∂softmaxProbability φ center R u z) =
      softmaxVar φ center R u z h := by
  let ν := softmaxProbability φ center R u z
  let f (ξ : Space d) := inner ℝ ξ h
  let M := ∫ ξ, f ξ ∂ν
  letI : IsProbabilityMeasure ν := softmaxProbability_isProbability hd hφ center hR hu z
  have hmem := softmaxProbability_inner_memLp hd hφ center hR hu z h
  have hi2 : Integrable (fun ξ => f ξ^2) ν := hmem.integrable_sq
  have hi1 : Integrable f ν := hmem.integrable (by norm_num)
  change (∫ ξ, (f ξ-M)^2 ∂ν) = _
  have he (ξ : Space d) : (f ξ-M)^2 = f ξ^2-2*M*f ξ+M^2 := by ring
  simp_rw [he]
  have hi : Integrable (fun ξ => f ξ^2-2*M*f ξ) ν := hi2.sub (hi1.const_mul _)
  rw [integral_add hi (integrable_const _),integral_sub hi2 (hi1.const_mul _),integral_const_mul,integral_const]
  have hM : M = softmaxMean φ center R u z h := softmaxProbability_integral hd hφ center hR hu z f
  have h2 := softmaxProbability_integral hd hφ center hR hu z (fun ξ => f ξ^2)
  change _ = softmaxVar φ center R u z h
  rw [show (∫ ξ, f ξ^2 ∂ν) = softmaxMoment φ center R u 2 z h/softmaxZ φ center R u z from h2,
    show (∫ ξ, f ξ ∂ν) = M from rfl]
  have hν : ν.real univ = 1 := by simp
  rw [hν,one_smul,hM,softmaxMoment_var,← softmaxMoment_one]
  ring

end RepulsiveChaos
