module

public import RieszChaos.ProofsB.VarSup.LocalOperator
public import RieszChaos.Proofs.PulledBackContinuity2

/-! # The regularized far part of the generator on a local profile -/

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology RieszChaos.Proofs
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

set_option maxHeartbeats 240000 in
theorem varSup_farA_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {L H E S : ℝ}
    (hbase : VarSupLocal α T L H E S f) (hα : IsRieszExponent α) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) (a b : Phase) :
    ContinuousOn (fun t : ℝ => ⟪velocityScore f t (Φ t 0 a),
      regularisedKernel α χ R ((Φ t 0 a).1 - (Φ t 0 b).1) - rieszField α f t (Φ t 0 a).1⟫_ℝ)
      (profileTimeInterval T) := by
  have hΦa := pr_flow_time_continuousOn hframe a
  have hΦb := pr_flow_time_continuousOn hframe b
  have hpa : ContinuousOn (fun t : ℝ => (Φ t 0 a).1) (profileTimeInterval T) :=
    continuous_fst.comp_continuousOn hΦa
  have hpb : ContinuousOn (fun t : ℝ => (Φ t 0 b).1) (profileTimeInterval T) :=
    continuous_fst.comp_continuousOn hΦb
  have hS : ContinuousOn (fun t : ℝ => velocityScore f t (Φ t 0 a)) (profileTimeInterval T) :=
    hbase.scorec.comp (continuousOn_id.prodMk hΦa)
      (fun t ht => ⟨ht, mem_univ _⟩)
  have hK : ContinuousOn (fun t : ℝ => regularisedKernel α χ R ((Φ t 0 a).1 - (Φ t 0 b).1))
      (profileTimeInterval T) :=
    (pr_regKernel_continuous hα hχ hR).comp_continuousOn (hpa.sub hpb)
  have hE : ContinuousOn (fun t : ℝ => rieszField α f t (Φ t 0 a).1) (profileTimeInterval T) :=
    hbase.fieldc.comp (continuousOn_id.prodMk hpa)
      (fun t ht => ⟨ht, mem_univ _⟩)
  exact hS.inner (hK.sub hE)

set_option maxHeartbeats 240000 in
theorem varSup_farK_bound {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {L H E S : ℝ}
    (hbase : VarSupLocal α T L H E S f) (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖pr_farK α f Φ χ R t z z'‖ ≤ M := by
  let B := max S 0
  let C := max E 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hC0 : 0 ≤ C := le_max_right _ _
  refine ⟨B * (R ^ (-α) + C), mul_nonneg hB0 (add_nonneg (Real.rpow_nonneg hR.le _) hC0), ?_⟩
  intro t ht z z'
  unfold pr_farK
  refine (norm_inner_le_norm _ _).trans ?_
  have hE : ‖rieszField α f t (Φ t 0 z).1‖ ≤ C :=
    (hbase.field t ht (Φ t 0 z)).trans (le_max_left _ _)
  exact mul_le_mul ((hbase.score t ht (Φ t 0 z)).trans (le_max_left _ _))
    ((norm_sub_le _ _).trans (add_le_add (pr_regKernel_bound hα hχ hR _) hE))
    (norm_nonneg _) hB0

set_option maxHeartbeats 240000 in
theorem varSup_farK_continuous {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {L H E S : ℝ}
    (hbase : VarSupLocal α T L H E S f) (hα : IsRieszExponent α) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    Continuous (fun p : Phase × Phase => pr_farK α f Φ χ R t p.1 p.2) := by
  have hg := pr_flow_space_continuous hframe ht
  have hpos : Continuous (fun z : Phase => (Φ t 0 z).1) := continuous_fst.comp hg
  have hψ : Continuous (fun z : Phase => velocityScore f t (Φ t 0 z)) :=
    hbase.scorec.comp_continuous (continuous_const.prodMk hg)
      (fun _ => ⟨ht, mem_univ _⟩)
  have hF : Continuous (fun x : Pos => rieszField α f t x) :=
    hbase.fieldc.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨ht, mem_univ _⟩)
  have hE : Continuous (fun p : Phase × Phase => rieszField α f t (Φ t 0 p.1).1) :=
    hF.comp (hpos.comp continuous_fst)
  have hK : Continuous (fun p : Phase × Phase =>
      regularisedKernel α χ R ((Φ t 0 p.1).1 - (Φ t 0 p.2).1)) :=
    (pr_regKernel_continuous hα hχ hR).comp
      ((hpos.comp continuous_fst).sub (hpos.comp continuous_snd))
  unfold pr_farK
  exact (hψ.comp continuous_fst).inner (hK.sub hE)

set_option maxHeartbeats 240000 in
theorem varSup_farT_exists {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {L H E S : ℝ}
    (hbase : VarSupLocal α T L H E S f) (hα : IsRieszExponent α) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ∃ TA : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)),
      ∀ t ∈ profileTimeInterval T, RepresentsIntegralOperator (pr_farK α f Φ χ R t) (TA t) := by
  let : IsProbabilityMeasure (vlasovMeasure f 0) := hbase.prob
  obtain ⟨M, hM0, hM⟩ := varSup_farK_bound hbase hα hχ hR
  have hex : ∀ t : ℝ, ∃ S : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0),
      t ∈ profileTimeInterval T → RepresentsIntegralOperator (pr_farK α f Φ χ R t) S := by
    intro t
    by_cases ht : t ∈ profileTimeInterval T
    · have hKm : Measurable (Function.uncurry (pr_farK α f Φ χ R t)) :=
        (varSup_farK_continuous hbase hα hframe hχ hR ht).measurable
      obtain ⟨S, hS⟩ := pr_schur_exists_operator (μ := vlasovMeasure f 0) hKm
        (Cr := Real.toNNReal M) (Cc := Real.toNNReal M)
        (Filter.Eventually.of_forall fun z => pr_bounded_row (fun z z' => hM t ht z z') z)
        (Filter.Eventually.of_forall fun z' => pr_bounded_col (fun z z' => hM t ht z z') z')
      exact ⟨S, fun _ => hS⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose S hS using hex
  exact ⟨S, hS⟩

set_option maxHeartbeats 240000 in
theorem varSup_farK_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {L H E S : ℝ}
    (hbase : VarSupLocal α T L H E S f) (hα : IsRieszExponent α) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) {M : ℝ}
    (hM : ∀ z z' : Phase, ‖pr_farK α f Φ χ R t z z'‖ ≤ M) (g : Lp ℝ 2 (vlasovMeasure f 0)) :
    ∀ᵐ x ∂(vlasovMeasure f 0),
      Integrable (fun y => pr_farK α f Φ χ R t x y * (g : Phase → ℝ) y) (vlasovMeasure f 0) := by
  let : IsProbabilityMeasure (vlasovMeasure f 0) := hbase.prob
  have hKm : Measurable (Function.uncurry (pr_farK α f Φ χ R t)) :=
    (varSup_farK_continuous hbase hα hframe hχ hR ht).measurable
  exact pr_schur_integrable_ae (μ := vlasovMeasure f 0) hKm
    (Cr := Real.toNNReal M) (Cc := Real.toNNReal M)
    (Filter.Eventually.of_forall fun z => pr_bounded_row (fun z z' => hM z z') z)
    (Filter.Eventually.of_forall fun z' => pr_bounded_col (fun z z' => hM z z') z') g

set_option maxHeartbeats 240000 in
theorem varSup_farL_le {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {L H E S : ℝ}
    (hbase : VarSupLocal α T L H E S f) {χ : ℝ → ℝ} {R : ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    {s t : ℝ} (_hs : s ∈ profileTimeInterval T) (_ht : t ∈ profileTimeInterval T)
    (hMb : ∀ z z' : Phase, ‖pr_farK α f Φ χ R s z z'‖ ≤ M)
    (hMt : ∀ z z' : Phase, ‖pr_farK α f Φ χ R t z z'‖ ≤ M) :
    pr_farL (α := α) f Φ χ R s t ≤ ENNReal.ofReal ((2 * M) ^ 2) := by
  let : IsProbabilityMeasure (vlasovMeasure f 0) := hbase.prob
  have hb : ∀ x y : Phase, ‖pr_farK α f Φ χ R s x y - pr_farK α f Φ χ R t x y‖ₑ ^ 2 ≤
      ENNReal.ofReal ((2 * M) ^ 2) := by
    intro x y
    have h1 : |pr_farK α f Φ χ R s x y| ≤ M := by
      have := hMb x y; rwa [Real.norm_eq_abs] at this
    have h2 : |pr_farK α f Φ χ R t x y| ≤ M := by
      have := hMt x y; rwa [Real.norm_eq_abs] at this
    exact pr_enorm_sq_le (pr_abs_diff_le h1 h2) hM0
  have hinner : ∀ x : Phase, ∫⁻ y, ‖pr_farK α f Φ χ R s x y - pr_farK α f Φ χ R t x y‖ₑ ^ 2
      ∂(vlasovMeasure f 0) ≤ ENNReal.ofReal ((2 * M) ^ 2) := fun x => by
    calc _ ≤ ∫⁻ _y, ENNReal.ofReal ((2 * M) ^ 2) ∂(vlasovMeasure f 0) := lintegral_mono (hb x)
      _ = ENNReal.ofReal ((2 * M) ^ 2) := by rw [lintegral_const, measure_univ, mul_one]
  unfold pr_farL
  calc _ ≤ ∫⁻ _x, ENNReal.ofReal ((2 * M) ^ 2) ∂(vlasovMeasure f 0) := lintegral_mono hinner
    _ = ENNReal.ofReal ((2 * M) ^ 2) := by rw [lintegral_const, measure_univ, mul_one]

set_option maxHeartbeats 240000 in
theorem varSup_farL_tendsto {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {L H E S : ℝ}
    (hbase : VarSupLocal α T L H E S f) (hα : IsRieszExponent α) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {t0 : ℝ}
    (ht0 : t0 ∈ profileTimeInterval T) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase, ‖pr_farK α f Φ χ R t z z'‖ ≤ M) :
    Tendsto (fun s => pr_farL (α := α) f Φ χ R s t0) (𝓝[profileTimeInterval T] t0) (𝓝 0) := by
  let : IsProbabilityMeasure (vlasovMeasure f 0) := hbase.prob
  have hpt : ∀ x y : Phase, Tendsto (fun s => ‖pr_farK α f Φ χ R s x y -
      pr_farK α f Φ χ R t0 x y‖ₑ ^ 2) (𝓝[profileTimeInterval T] t0) (𝓝 0) := by
    intro x y
    have hA : Tendsto (fun s => pr_farK α f Φ χ R s x y) (𝓝[profileTimeInterval T] t0)
        (𝓝 (pr_farK α f Φ χ R t0 x y)) :=
      (varSup_farA_continuousOn hbase hα hframe hχ hR x y).continuousWithinAt ht0
    have h3 : Tendsto (fun s => pr_farK α f Φ χ R s x y - pr_farK α f Φ χ R t0 x y)
        (𝓝[profileTimeInterval T] t0) (𝓝 0) := by
      simpa using hA.sub_const (pr_farK α f Φ χ R t0 x y)
    have h4 := ((ENNReal.continuous_pow 2).tendsto _).comp
      ((continuous_eNorm.tendsto _).comp h3)
    simpa [Function.comp_def] using h4
  have hinner : ∀ x : Phase, Tendsto (fun s => ∫⁻ y, ‖pr_farK α f Φ χ R s x y -
      pr_farK α f Φ χ R t0 x y‖ₑ ^ 2 ∂(vlasovMeasure f 0)) (𝓝[profileTimeInterval T] t0) (𝓝 0) := by
    intro x
    have key := tendsto_lintegral_filter_of_dominated_convergence (μ := vlasovMeasure f 0)
      (l := 𝓝[profileTimeInterval T] t0)
      (F := fun s y => ‖pr_farK α f Φ χ R s x y - pr_farK α f Φ χ R t0 x y‖ₑ ^ 2)
      (f := fun _ => 0) (fun _ => ENNReal.ofReal ((2 * M) ^ 2))
      (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hc1 := (varSup_farK_continuous hbase hα hframe hχ hR hs).comp
          (continuous_const.prodMk continuous_id : Continuous fun y : Phase => (x, y))
        have hc2 := (varSup_farK_continuous hbase hα hframe hχ hR ht0).comp
          (continuous_const.prodMk continuous_id : Continuous fun y : Phase => (x, y))
        exact ((hc1.sub hc2).measurable.eNorm.pow_const 2))
      (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact ae_of_all _ fun y => pr_enorm_sq_le
          (pr_abs_diff_le
            (by have := hM s hs x y; rwa [Real.norm_eq_abs] at this)
            (by have := hM t0 ht0 x y; rwa [Real.norm_eq_abs] at this)) hM0)
      (by
        show ∫⁻ _y, ENNReal.ofReal ((2 * M) ^ 2) ∂(vlasovMeasure f 0) ≠ ⊤
        rw [lintegral_const, measure_univ, mul_one]
        exact ENNReal.ofReal_ne_top)
      (ae_of_all _ fun y => hpt x y)
    simpa using key
  have hout := tendsto_lintegral_filter_of_dominated_convergence (μ := vlasovMeasure f 0)
    (l := 𝓝[profileTimeInterval T] t0)
    (F := fun s x => ∫⁻ y, ‖pr_farK α f Φ χ R s x y - pr_farK α f Φ χ R t0 x y‖ₑ ^ 2
      ∂(vlasovMeasure f 0))
    (f := fun _ => 0) (fun _ => ENNReal.ofReal ((2 * M) ^ 2))
    (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hc := ((varSup_farK_continuous hbase hα hframe hχ hR hs).sub
        (varSup_farK_continuous hbase hα hframe hχ hR ht0)).measurable.eNorm.pow_const 2
      exact hc.lintegral_prod_right')
    (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      refine ae_of_all _ fun x => ?_
      calc ∫⁻ y, ‖pr_farK α f Φ χ R s x y - pr_farK α f Φ χ R t0 x y‖ₑ ^ 2 ∂(vlasovMeasure f 0)
          ≤ ∫⁻ _y, ENNReal.ofReal ((2 * M) ^ 2) ∂(vlasovMeasure f 0) :=
            lintegral_mono fun y => pr_enorm_sq_le
              (pr_abs_diff_le
                (by have := hM s hs x y; rwa [Real.norm_eq_abs] at this)
                (by have := hM t0 ht0 x y; rwa [Real.norm_eq_abs] at this)) hM0
        _ = ENNReal.ofReal ((2 * M) ^ 2) := by rw [lintegral_const, measure_univ, mul_one])
    (by
      show ∫⁻ _x, ENNReal.ofReal ((2 * M) ^ 2) ∂(vlasovMeasure f 0) ≠ ⊤
      rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.ofReal_ne_top)
    (ae_of_all _ fun x => hinner x)
  unfold pr_farL
  simpa using hout

set_option maxHeartbeats 240000 in
theorem varSup_farT_tendsto {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {L H E S : ℝ}
    (hbase : VarSupLocal α T L H E S f) (hα : IsRieszExponent α) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {TA : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))}
    (hTA : ∀ t ∈ profileTimeInterval T, RepresentsIntegralOperator (pr_farK α f Φ χ R t) (TA t))
    {t0 : ℝ} (ht0 : t0 ∈ profileTimeInterval T) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase, ‖pr_farK α f Φ χ R t z z'‖ ≤ M) :
    Tendsto TA (𝓝[profileTimeInterval T] t0) (𝓝 (TA t0)) := by
  let : IsProbabilityMeasure (vlasovMeasure f 0) := hbase.prob
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hL := varSup_farL_tendsto hbase hα hframe hχ hR ht0 hM0 hM
  have hsq : Tendsto (fun s => Real.sqrt (pr_farL (α := α) f Φ χ R s t0).toReal)
      (𝓝[profileTimeInterval T] t0) (𝓝 0) := by
    have h1 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL).sqrt
    simpa using h1
  rw [Metric.tendsto_nhds] at hsq
  filter_upwards [hsq ε hε, self_mem_nhdsWithin] with s hs1 hs2
  have hsub := pr_represent_sub (hTA s hs2) (hTA t0 ht0)
    (fun g => varSup_farK_integrable hbase hα hframe hχ hR hs2 (hM s hs2) g)
    (fun g => varSup_farK_integrable hbase hα hframe hχ hR ht0 (hM t0 ht0) g)
  have hKm : Measurable (Function.uncurry (fun x y =>
      pr_farK α f Φ χ R s x y - pr_farK α f Φ χ R t0 x y)) :=
    ((varSup_farK_continuous hbase hα hframe hχ hR hs2).sub
      (varSup_farK_continuous hbase hα hframe hχ hR ht0)).measurable
  have hLtop : pr_farL (α := α) f Φ χ R s t0 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (varSup_farL_le hbase hM0 hs2 ht0 (hM s hs2) (hM t0 ht0))
  have hop := pr_hs_op_le (μ := vlasovMeasure f 0) hKm hsub hLtop rfl
  have hε' := hs1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hε'
  rw [dist_eq_norm]
  exact lt_of_le_of_lt hop hε'

end RieszChaos.ProofsB
