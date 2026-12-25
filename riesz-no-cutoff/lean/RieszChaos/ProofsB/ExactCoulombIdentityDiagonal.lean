module
public import RieszChaos.ProofsB.ExactCoulombIdentityFrame
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.OpenPos
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs

/-- The initial Vlasov measure of a soft Coulomb profile is an open-positive
measure. -/
lemma soft_isOpenPosMeasure_vlasovMeasure_zero {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) :
    MeasureTheory.Measure.IsOpenPosMeasure (vlasovMeasure f 0) := by
  constructor
  intro U hUo hUne
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  have hpos : ∀ z : Phase, 0 < f 0 z := fun z =>
    SoftProfileCoulomb.positive_at hf h0 z
  have hcont : Continuous (f 0) := (hf.regularity.slice_contDiff 0 h0).continuous
  have hmeasENN : Measurable (fun z : Phase => ENNReal.ofReal (f 0 z)) :=
    ENNReal.measurable_ofReal.comp hcont.measurable
  have hsupp : Function.support (fun z : Phase => ENNReal.ofReal (f 0 z)) = Set.univ := by
    ext z
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (hpos z))
  rw [vlasovMeasure, withDensity_apply _ hUo.measurableSet]
  refine ne_of_gt ?_
  rw [MeasureTheory.setLIntegral_pos_iff hmeasENN, hsupp, Set.univ_inter]
  exact hUo.measure_pos volume hUne

/-- A bounded continuous kernel on a probability space with full support that
represents the zero operator vanishes identically. -/
lemma continuous_bounded_kernel_eq_zero_of_represents_zero
    {μ : Measure Phase} [IsProbabilityMeasure μ] [MeasureTheory.Measure.IsOpenPosMeasure μ]
    {K : Phase → Phase → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hKcont : Continuous (fun p : Phase × Phase => K p.1 p.2))
    (hKbdd : ∀ z z' : Phase, |K z z'| ≤ C)
    (hrep : RepresentsIntegralOperator K
      (0 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) :
    ∀ z z' : Phase, K z z' = 0 := by
  have hKmeas : Measurable (Function.uncurry K) := hKcont.measurable
  -- for every measurable set S, the function x ↦ ∫_S K(x,y) dμ is continuous
  have hFzero : ∀ S : Set Phase, MeasurableSet S →
      ∀ x : Phase, ∫ y : Phase,
        K x y * S.indicator (fun _ => (1 : ℝ)) y ∂μ = 0 := by
    intro S hS x
    let φ := indicatorConstLp 2 hS (measure_ne_top μ S) (1 : ℝ)
    have hrepφ := hrep φ
    have hφcoe : (φ : Phase → ℝ) =ᵐ[μ] S.indicator (fun _ => (1 : ℝ)) :=
      indicatorConstLp_coeFn
    have hzero_coe : (0 : Lp ℝ 2 μ) =ᵐ[μ] (fun _ : Phase => (0 : ℝ)) :=
      Lp.coeFn_zero ℝ 2 μ
    let F : Phase → ℝ := fun x => ∫ y : Phase,
      K x y * S.indicator (fun _ => (1 : ℝ)) y ∂μ
    have hae : ∀ᵐ x ∂μ, F x = 0 := by
      filter_upwards [hrepφ, hzero_coe] with x hx hzero
      have hF_eq : F x = ∫ y : Phase, K x y * (φ : Phase → ℝ) y ∂μ := by
        unfold F
        refine integral_congr_ae ?_
        filter_upwards [hφcoe] with y hy
        rw [hy]
      rw [hF_eq, ← hx]
      simp [hzero]
    have hFcont : Continuous F := by
      refine continuous_iff_continuousAt.2 fun x0 => ?_
      let bound : Phase → ℝ := S.indicator (fun _ => C)
      have hbound_int : Integrable bound μ :=
        (integrable_const C).indicator hS
      have htend := tendsto_integral_filter_of_dominated_convergence
        (μ := μ) (l := 𝓝 x0)
        (F := fun x y : Phase =>
          K x y * S.indicator (fun _ => (1 : ℝ)) y)
        (f := fun y : Phase =>
          K x0 y * S.indicator (fun _ => (1 : ℝ)) y)
        (bound := bound)
      apply htend
      · refine Filter.Eventually.of_forall fun x => ?_
        have hm1 : Measurable (fun y : Phase => K x y) :=
          hKcont.measurable.comp (measurable_const.prodMk measurable_id)
        exact (hm1.mul (measurable_const.indicator hS)).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun x =>
          Filter.Eventually.of_forall fun y => ?_
        by_cases hy : y ∈ S
        · simp only [bound, Set.indicator_of_mem hy, Real.norm_eq_abs, mul_one,
            abs_of_nonneg hC0]
          exact hKbdd x y
        · simp [bound, Set.indicator_of_notMem hy]
      · exact hbound_int
      · refine Filter.Eventually.of_forall fun y => ?_
        by_cases hy : y ∈ S
        · have hcy : ContinuousAt (fun x : Phase => K x y) x0 := by
            have hpair : ContinuousAt (fun x : Phase => (x, y)) x0 :=
              continuous_id.continuousAt.prodMk continuous_const.continuousAt
            exact hKcont.continuousAt.comp hpair
          simpa [hy] using hcy.tendsto
        · simpa [hy] using (tendsto_const_nhds (x := (0 : ℝ)) (l := 𝓝 x0))
    have hFeq : F = fun _ => (0 : ℝ) :=
      (Continuous.ae_eq_iff_eq (μ := μ) hFcont continuous_const).mp hae
    exact congrFun hFeq x
  -- now show pointwise vanishing
  intro z0 z0'
  by_contra hne
  have hcpos : 0 < |K z0 z0'| := abs_pos.mpr hne
  have hcont_y : ContinuousAt (fun y : Phase => K z0 y) z0' := by
    have hpair : ContinuousAt (fun y : Phase => (z0, y)) z0' :=
      continuous_const.continuousAt.prodMk continuous_id.continuousAt
    exact hKcont.continuousAt.comp hpair
  obtain ⟨r, hrpos, hr⟩ := Metric.continuousAt_iff.1 hcont_y
    (|K z0 z0'| / 2) (by positivity)
  let S : Set Phase := Metric.ball z0' r
  have hSmeas : MeasurableSet S := Metric.isOpen_ball.measurableSet
  have hSpos : 0 < μ S :=
    Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr hrpos)
  have hSreal_pos : 0 < μ.real S :=
    ENNReal.toReal_pos hSpos.ne' (measure_ne_top μ S)
  have hF0 := hFzero S hSmeas z0
  let φS : Phase → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hφ_int : Integrable φS μ := (integrable_const (1 : ℝ)).indicator hSmeas
  have hKφ_int : Integrable (fun y : Phase => K z0 y * φS y) μ := by
    have hm : Measurable (fun y : Phase => K z0 y) :=
      hKmeas.comp (measurable_const.prodMk measurable_id)
    have hb : φS = fun y => S.indicator (fun _ => (1:ℝ)) y := rfl
    refine (hφ_int.const_mul C).mono' ?_ ?_
    · exact (hm.mul ((measurable_const.indicator hSmeas))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun y => ?_
      by_cases hy : y ∈ S
      · simp only [φS, Set.indicator_of_mem hy, mul_one, Real.norm_eq_abs]
        exact hKbdd z0 y
      · simp [φS, Set.indicator_of_notMem hy]
  let K0 : ℝ := K z0 z0'
  have hφ_int_eq : ∫ y : Phase, φS y ∂μ = μ.real S := by
    rw [show φS = S.indicator (fun _ => (1 : ℝ)) from rfl, integral_indicator hSmeas]
    simp [Measure.real]
  have hconst_int : Integrable (fun y : Phase => K0 * φS y) μ := hφ_int.const_mul K0
  have hK0_int : ∫ y : Phase, K0 * φS y ∂μ = K0 * μ.real S := by
    rw [integral_const_mul, hφ_int_eq]
  have hdiff_int : ∫ y : Phase, (K z0 y - K0) * φS y ∂μ =
      ∫ y : Phase, K z0 y * φS y ∂μ - K0 * μ.real S := by
    have hfun : (fun y : Phase => (K z0 y - K0) * φS y) =
        (fun y : Phase => K z0 y * φS y - K0 * φS y) := by
      funext y; ring
    rw [hfun, integral_sub hKφ_int hconst_int, hK0_int]
  have hzero_sub : ∫ y : Phase, K z0 y * φS y ∂μ - K0 * μ.real S =
      - (K0 * μ.real S) := by
    rw [hF0]; ring
  have hbound_diff : |∫ y : Phase, (K z0 y - K0) * φS y ∂μ| ≤
      (|K0| / 2) * μ.real S := by
    calc |∫ y : Phase, (K z0 y - K0) * φS y ∂μ|
        ≤ ∫ y : Phase, |(K z0 y - K0) * φS y| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y : Phase, (|K0| / 2) * φS y ∂μ := by
          have hInt1 : Integrable (fun y : Phase =>
              |(K z0 y - K0) * φS y|) μ := by
            have hsub : Integrable (fun y : Phase => K z0 y * φS y - K0 * φS y) μ :=
              hKφ_int.sub hconst_int
            refine hsub.abs.congr (Filter.Eventually.of_forall fun y => ?_)
            dsimp only
            rw [sub_mul]
          have hInt2 : Integrable (fun y : Phase => (|K0| / 2) * φS y) μ :=
            hφ_int.const_mul _
          refine integral_mono hInt1 hInt2 (fun y => ?_)
          by_cases hy : y ∈ S
          · have hd : dist (K z0 y) K0 < |K0| / 2 := by
              have hy' : dist y z0' < r := by
                simpa [S, Metric.mem_ball] using hy
              exact hr hy'
            rw [dist_eq_norm] at hd
            have hle : |K z0 y - K0| ≤ |K0| / 2 := by
              simpa [Real.norm_eq_abs] using hd.le
            simp only [φS, Set.indicator_of_mem hy, mul_one]
            exact hle
          · simp [φS, Set.indicator_of_notMem hy]
      _ = (|K0| / 2) * μ.real S := by
          rw [integral_const_mul, hφ_int_eq]
  have hcontra : |K0| * μ.real S ≤ (|K0| / 2) * μ.real S := by
    calc |K0| * μ.real S = |-(K0 * μ.real S)| := by
          rw [abs_neg, abs_mul, abs_of_pos hSreal_pos]
      _ = |∫ y : Phase, (K z0 y - K0) * φS y ∂μ| := by
          rw [hdiff_int, hzero_sub]
      _ ≤ (|K0| / 2) * μ.real S := hbound_diff
  have hpos : 0 < (|K0| / 2) * μ.real S := by
    have : 0 < |K0| := by simpa [K0] using hcpos
    positivity
  nlinarith [hcontra, hpos]

/-- For every `t` in the soft interval, the diagonal of the exact-Coulomb
backward kernel `Pkernel` vanishes. -/
lemma ec_Pkernel_diagonal_zero
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    ∀ z z' : Phase, D.ops.Pkernel N t t z z' = 0 := by
  haveI := SoftProfileCoulomb.isProbabilityMeasure_vlasovMeasure_zero D.base.limiting D.base.hT0.le
  haveI := soft_isOpenPosMeasure_vlasovMeasure_zero D.base.limiting D.base.hT0
  obtain ⟨C, hC0, hC⟩ := D.ops.Pkernel_bounded
  have hcont : Continuous (fun p : Phase × Phase =>
      D.ops.Pkernel N t t p.1 p.2) :=
    (D.ops.Pkernel_phase_contDiff N t ht t ht).continuous
  have hbdd : ∀ z z' : Phase, |D.ops.Pkernel N t t z z'| ≤ C / softCutoffScale σ N :=
    fun z z' => hC N hN t ht t ht z z'
  have hrep : RepresentsIntegralOperator (D.ops.Pkernel N t t)
      (0 : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)) := by
    have h0 : P_R (D.ops.Ud N) t t = 0 := by
      unfold P_R
      rw [(D.ops.Ud_prop N).identity t ht]
      ext x
      simp
    simpa [h0] using D.ops.Pkernel_rep N t ht t ht
  have hdpos : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega : 0 < N)
  exact continuous_bounded_kernel_eq_zero_of_represents_zero
    (div_nonneg hC0 hdpos.le) hcont hbdd hrep

end RieszChaos.ProofsB
