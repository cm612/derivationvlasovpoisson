module

public import RieszChaos.Estimates.BackwardDefs
public import RieszChaos.Proofs.PulledBackContinuity2
public import RieszChaos.Proofs.SchurOperator
public import RieszChaos.Proofs.Centring
public import RieszChaos.Proofs.Propagator

/-!
# Regularised backward lemma, part 1: kernel-to-operator continuity

Generic facts used by `lemma_backward_operator`: an integral-operator family
whose kernels are uniformly bounded, jointly measurable and pointwise
continuous in the time variable is norm-continuous (Hilbert–Schmidt bound and
dominated convergence on `μ × μ`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace
open RieszChaos RieszChaos.ProofsB

namespace RieszChaos.Proofs

/-- Integrability of a kernel row against an `L²` function, for a uniformly bounded
measurable kernel on a finite measure. -/
theorem rb_integrable_row {μ : Measure Phase} [IsFiniteMeasure μ] {K : Phase → Phase → ℝ}
    {M : ℝ} (hK : ∀ x y, |K x y| ≤ M) (hmeas : ∀ x, Measurable (K x))
    (g : Lp ℝ 2 μ) (x : Phase) :
    Integrable (fun y => K x y * (g : Phase → ℝ) y) μ := by
  have hg : Integrable (g : Phase → ℝ) μ := (Lp.memLp g).integrable one_le_two
  refine hg.bdd_mul (c := M) (hmeas x).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hK x y

/-- Norm continuity of an integral-operator family from pointwise continuity of its
uniformly bounded kernels (Hilbert–Schmidt bound plus dominated convergence). -/
theorem rb_norm_continuousOn_of_kernel {μ : Measure Phase} [IsProbabilityMeasure μ]
    {S : Set ℝ} {K : ℝ → Phase → Phase → ℝ} {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    {M : ℝ} (hM0 : 0 ≤ M)
    (hrep : ∀ t ∈ S, RepresentsIntegralOperator (K t) (T t))
    (hmeas : ∀ t ∈ S, Measurable (Function.uncurry (K t)))
    (hbound : ∀ t ∈ S, ∀ x y, |K t x y| ≤ M)
    (hcont : ∀ x y, ContinuousOn (fun t => K t x y) S) :
    ContinuousOn T S := by
  intro t0 ht0
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  set F : ℝ → Phase × Phase → ℝ≥0∞ :=
    fun t p => ENNReal.ofReal (‖K t p.1 p.2 - K t0 p.1 p.2‖ ^ 2) with hF
  have hFm : ∀ t ∈ S, Measurable (F t) := by
    intro t ht
    have hd : Measurable (fun p : Phase × Phase => K t p.1 p.2 - K t0 p.1 p.2) :=
      (hmeas t ht).sub (hmeas t0 ht0)
    exact ENNReal.measurable_ofReal.comp (hd.norm.pow_const 2)
  have hFb : ∀ t ∈ S, ∀ p, F t p ≤ ENNReal.ofReal ((2 * M) ^ 2) := by
    intro t ht p
    have h1 : ‖K t p.1 p.2 - K t0 p.1 p.2‖ ≤ 2 * M := by
      have h2 := norm_sub_le (K t p.1 p.2) (K t0 p.1 p.2)
      have h3 : ‖K t p.1 p.2‖ ≤ M := by rw [Real.norm_eq_abs]; exact hbound t ht p.1 p.2
      have h4 : ‖K t0 p.1 p.2‖ ≤ M := by rw [Real.norm_eq_abs]; exact hbound t0 ht0 p.1 p.2
      linarith
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h1 2)
  have hlim : ∀ p, Tendsto (fun t => F t p) (𝓝[S] t0) (𝓝 0) := by
    intro p
    have hc : ContinuousWithinAt (fun t => K t p.1 p.2 - K t0 p.1 p.2) S t0 := by
      have := (hcont p.1 p.2).sub (continuousOn_const (c := K t0 p.1 p.2))
      exact this t0 ht0
    have hg : Tendsto (fun t => K t p.1 p.2 - K t0 p.1 p.2) (𝓝[S] t0) (𝓝 0) := by
      simpa using hc.tendsto
    have hr : Tendsto (fun t => ‖K t p.1 p.2 - K t0 p.1 p.2‖ ^ 2) (𝓝[S] t0) (𝓝 0) := by
      have h := (((continuous_norm (E := ℝ)).pow 2).tendsto 0).comp hg
      simpa [Function.comp_def] using h
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hr
    simpa [F, Function.comp_def] using h
  have hint : Tendsto (fun t => ∫⁻ p, F t p ∂(μ.prod μ)) (𝓝[S] t0) (𝓝 0) := by
    have h := tendsto_lintegral_filter_of_dominated_convergence (μ := μ.prod μ)
      (l := 𝓝[S] t0) (F := F) (f := fun _ => (0 : ℝ≥0∞))
      (fun _ => ENNReal.ofReal ((2 * M) ^ 2))
      (eventually_nhdsWithin_of_forall fun t ht => hFm t ht)
      (eventually_nhdsWithin_of_forall fun t ht => Filter.Eventually.of_forall fun p => hFb t ht p)
      (by simp)
      (Filter.Eventually.of_forall fun p => hlim p)
    simpa using h
  have hsq : ∀ t ∈ S, ‖T t - T t0‖ ≤ Real.sqrt (∫⁻ p, F t p ∂(μ.prod μ)).toReal := by
    intro t ht
    have hrepd := pr_represent_sub (hrep t ht) (hrep t0 ht0)
      (fun g => Filter.Eventually.of_forall fun x =>
        rb_integrable_row (hbound t ht)
          (fun x => (hmeas t ht).comp (measurable_const.prodMk measurable_id)) g x)
      (fun g => Filter.Eventually.of_forall fun x =>
        rb_integrable_row (hbound t0 ht0)
          (fun x => (hmeas t0 ht0).comp (measurable_const.prodMk measurable_id)) g x)
    have hKm : Measurable (Function.uncurry (fun x y => K t x y - K t0 x y)) :=
      (hmeas t ht).sub (hmeas t0 ht0)
    have hLprod : (∫⁻ p, F t p ∂(μ.prod μ)) =
        ∫⁻ x, (∫⁻ y, ‖(fun x y => K t x y - K t0 x y) x y‖ₑ ^ 2 ∂μ) ∂μ := by
      rw [lintegral_prod _ (hFm t ht).aemeasurable]
      refine lintegral_congr fun x => lintegral_congr fun y => ?_
      show ENNReal.ofReal (‖K t x y - K t0 x y‖ ^ 2) = ‖K t x y - K t0 x y‖ₑ ^ 2
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have hfin : ∫⁻ p, F t p ∂(μ.prod μ) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (by simp : ENNReal.ofReal ((2 * M) ^ 2) ≠ ⊤) ?_
      calc ∫⁻ p, F t p ∂(μ.prod μ)
          ≤ ∫⁻ _p, ENNReal.ofReal ((2 * M) ^ 2) ∂(μ.prod μ) :=
            lintegral_mono fun p => hFb t ht p
        _ = ENNReal.ofReal ((2 * M) ^ 2) := by simp
    exact pr_hs_op_le (μ := μ) (K := fun x y => K t x y - K t0 x y) hKm hrepd hfin hLprod
  have hsqrt : Tendsto (fun t => Real.sqrt (∫⁻ p, F t p ∂(μ.prod μ)).toReal) (𝓝[S] t0)
      (𝓝 0) := by
    have h1 : Tendsto (fun t => (∫⁻ p, F t p ∂(μ.prod μ)).toReal) (𝓝[S] t0) (𝓝 0) := by
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hint
      simpa [Function.comp_def] using this
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    simpa [Function.comp_def] using h2
  refine squeeze_zero' (eventually_nhdsWithin_of_forall fun t _ => norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun t ht => hsq t ht) hsqrt

/-! ## Regularised kernel: field continuity, bounds and continuity in time -/

/-- Joint continuity of the regularised field `E_t^R(x) = ∫ ρ_t(y) K^R(x - y) dy` on
`[0,T+1] × Phase` (dominated convergence with the spatial majorant). -/
theorem rb_regField_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun p : ℝ × Pos => regularisedRieszField α χ R f p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Pos)) := by
  obtain ⟨W, C, hC0, hWint, hWb, -⟩ := exists_spatialMajorant hbase.toC2
  have hKc := pr_regKernel_continuous hα hχ hR
  have hKb : ∀ y : Pos, ‖regularisedKernel α χ R y‖ ≤ R ^ (-α) := pr_regKernel_bound hα hχ hR
  have hρc := spatialDensity_continuousOn hbase.toC2
  unfold regularisedRieszField
  refine continuousOn_of_dominated (bound := fun y => W y * R ^ (-α)) ?_ ?_ ?_ ?_
  · intro p hp
    exact ((spatialDensity_continuous hbase.toC2 hp.1).smul
      (hKc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · intro p hp
    refine Filter.Eventually.of_forall fun y => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hWb p.1 hp.1 y) (hKb _) (norm_nonneg _)
      ((abs_nonneg _).trans (hWb p.1 hp.1 y))
  · exact hWint.mul_const _
  · refine Filter.Eventually.of_forall fun y => ?_
    have hρ : ContinuousOn (fun p : ℝ × Pos => spatialDensity f p.1 y)
        (profileTimeInterval T ×ˢ (univ : Set Pos)) :=
      hρc.comp (continuous_fst.prodMk continuous_const).continuousOn
        (fun p hp => ⟨hp.1, mem_univ _⟩)
    have hK : ContinuousOn (fun p : ℝ × Pos => regularisedKernel α χ R (p.2 - y))
        (profileTimeInterval T ×ˢ (univ : Set Pos)) :=
      (hKc.comp (continuous_snd.sub continuous_const)).continuousOn
    exact hρ.smul hK

/-- The regularised pulled-back kernel is uniformly bounded on `[0,T+1]`. -/
theorem rb_regPulled_bound {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (Φ : ℝ → ℝ → Phase → Phase) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      |regularisedPulledBackKernel α χ R f Φ t z z'| ≤ M := by
  obtain ⟨B, hB0, hB⟩ := pr_score_bound hbase.toC2
  have hR0 : 0 ≤ R ^ (-α) := Real.rpow_nonneg hR.le _
  refine ⟨B * (R ^ (-α) + R ^ (-α)), mul_nonneg hB0 (by linarith), ?_⟩
  intro t ht z z'
  unfold regularisedPulledBackKernel regularisedLinearisedKernel regularisedForceKernel position
  refine (abs_real_inner_le_norm _ _).trans ?_
  refine mul_le_mul (hB t ht _) ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) hB0
  · exact pr_regKernel_bound hα hχ hR _
  · exact pr_kernel_field_bound hbase.toC2 ht (fun y => pr_regKernel_bound hα hχ hR y) _

/-- Pointwise continuity in time of the regularised pulled-back kernel. -/
theorem rb_regPulled_continuousOn_time {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ) (z z' : Phase) :
    ContinuousOn (fun t => regularisedPulledBackKernel α χ R f Φ t z z')
      (profileTimeInterval T) := by
  have hΦz := pr_flow_time_continuousOn hframe z
  have hΦz' := pr_flow_time_continuousOn hframe z'
  have hpz : ContinuousOn (fun t => (Φ t 0 z).1) (profileTimeInterval T) :=
    continuous_fst.comp_continuousOn hΦz
  have hpz' : ContinuousOn (fun t => (Φ t 0 z').1) (profileTimeInterval T) :=
    continuous_fst.comp_continuousOn hΦz'
  have hS : ContinuousOn (fun t => velocityScore f t (Φ t 0 z)) (profileTimeInterval T) :=
    (pr_score_continuousOn hbase.toC2).comp (continuousOn_id.prodMk hΦz)
      (fun t ht => ⟨ht, mem_univ _⟩)
  have hK : ContinuousOn (fun t => regularisedKernel α χ R ((Φ t 0 z).1 - (Φ t 0 z').1))
      (profileTimeInterval T) :=
    (pr_regKernel_continuous hα hχ hR).comp_continuousOn (hpz.sub hpz')
  have hE : ContinuousOn (fun t => regularisedRieszField α χ R f t (Φ t 0 z).1)
      (profileTimeInterval T) :=
    (rb_regField_continuousOn hα hbase hχ hR).comp (continuousOn_id.prodMk hpz)
      (fun t ht => ⟨ht, mem_univ _⟩)
  unfold regularisedPulledBackKernel regularisedLinearisedKernel regularisedForceKernel position
  exact hS.inner (hK.sub hE)

/-- The regularised generator is norm-continuous on `[0,T+1]` (Hilbert–Schmidt bound on the
representing kernel, which is bounded and continuous in time). -/
theorem rb_regTR_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {TR : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))}
    (hrep : ∀ t ∈ profileTimeInterval T,
      RepresentsIntegralOperator (regularisedPulledBackKernel α χ R f Φ t) (TR t)) :
    ContinuousOn TR (profileTimeInterval T) := by
  haveI := isProbabilityMeasure_vlasovMeasure_zero hbase
  obtain ⟨M, hM0, hM⟩ := rb_regPulled_bound hα hbase hχ hR Φ
  exact rb_norm_continuousOn_of_kernel hM0 hrep
    (fun t ht => pr_reg_pulled_measurable hbase hχ hR hframe ht)
    (fun t ht x y => hM t ht x y)
    (fun x y => rb_regPulled_continuousOn_time hα hbase hχ hR hframe x y)

end RieszChaos.Proofs
