module

public import RieszChaos.Setting.C2Profile
public import RieszChaos.Setting.C2Linearised
public import RieszChaos.Proofs.PulledBackContinuity
public import RieszChaos.Proofs.Propagator

/-!
# Continuity of the pulled-back operator in time (part 2)

Pointwise continuity (F1), domination (F2), far part (F3), near part (F4),
and the three-epsilon assembly (F5, F6).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace
open RieszChaos RieszChaos.ProofsB

namespace RieszChaos.Proofs

/-- The Lagrangian flow `t ↦ Φ_{t,0} a` is continuous on `[0,T+1]`. -/
theorem pr_flow_time_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) (a : Phase) :
    ContinuousOn (fun t : ℝ => Φ t 0 a) (profileTimeInterval T) := by
  have h := hframe.characteristics.contDiffOn.continuousOn.comp
    (continuousOn_id.prodMk continuousOn_const)
    (fun t ht => (⟨ht, mem_univ a⟩ : (t, a) ∈ profileTimeInterval T ×ˢ (univ : Set Phase)))
  exact h

/-- F1: the far-part kernel `A_t(a,b)` is continuous in `t` on `[0,T+1]`. -/
theorem pr_farA_continuousOn {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : C2Profile α T f) (hα : IsRieszExponent α) (hframe : IsVlasovFrame α T f Φ)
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
    (pr_score_continuousOn hbase).comp (continuousOn_id.prodMk hΦa)
      (fun t ht => ⟨ht, mem_univ _⟩)
  have hK : ContinuousOn (fun t : ℝ => regularisedKernel α χ R ((Φ t 0 a).1 - (Φ t 0 b).1))
      (profileTimeInterval T) :=
    (pr_regKernel_continuous hα hχ hR).comp_continuousOn (hpa.sub hpb)
  have hE : ContinuousOn (fun t : ℝ => rieszField α f t (Φ t 0 a).1) (profileTimeInterval T) :=
    (rieszField_continuousOn hα hbase).comp (continuousOn_id.prodMk hpa)
      (fun t ht => ⟨ht, mem_univ _⟩)
  exact hS.inner (hK.sub hE)

/-- The far-part kernel `A_t(z,z') = ⟪ψ_t(Φ_{t,0} z), K_R(x_z - x_{z'}) - E_t(x_z)⟫`. -/
noncomputable def pr_farK (α : ℝ) (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (χ : ℝ → ℝ) (R : ℝ) (t : ℝ) (z z' : Phase) : ℝ :=
  ⟪velocityScore f t (Φ t 0 z),
    regularisedKernel α χ R ((Φ t 0 z).1 - (Φ t 0 z').1) - rieszField α f t (Φ t 0 z).1⟫_ℝ

theorem pr_flow_space_continuous {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Continuous (fun z : Phase => Φ t 0 z) := by
  rw [← continuousOn_univ]
  have hc : ContinuousOn (fun z : Phase => (t, z)) univ :=
    continuousOn_const.prodMk continuousOn_id
  exact hframe.characteristics.contDiffOn.continuousOn.comp hc
    (fun z _ => (⟨ht, mem_univ z⟩ : (t, z) ∈ profileTimeInterval T ×ˢ (univ : Set Phase)))

theorem pr_cut_range {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ χ r ∧ χ r ≤ 1 := by
  have h0 : χ 0 = 1 := hχ.eq_one 0 le_rfl zero_le_one
  have hmem : r ∈ Ici (0 : ℝ) := hr
  constructor
  · by_cases h2 : r ≤ 2
    · have := hχ.antitoneOn hmem (show (2 : ℝ) ∈ Ici (0 : ℝ) by norm_num) h2
      rw [hχ.eq_zero 2 le_rfl] at this
      exact this
    · push_neg at h2
      simp [hχ.eq_zero r h2.le]
  · have := hχ.antitoneOn (show (0 : ℝ) ∈ Ici (0 : ℝ) from le_rfl) hmem hr
    rw [h0] at this
    exact this

/-- The remainder kernel `K - K_R` is supported in `‖h‖ ≤ 2R` and bounded by `‖K‖` there. -/
theorem pr_kernel_diff_le {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (h : Pos) :
    ‖rieszKernel α h - regularisedKernel α χ R h‖ ≤
      Set.indicator (Metric.closedBall (0 : Pos) (2 * R)) (fun y => ‖rieszKernel α y‖) h := by
  rw [regularisedKernel_of_pos hR]
  have hsplit : rieszKernel α h - (1 - χ (‖h‖ / R)) • rieszKernel α h =
      χ (‖h‖ / R) • rieszKernel α h := by
    rw [sub_smul, one_smul]; abel
  rw [hsplit, norm_smul]
  by_cases hh : h ∈ Metric.closedBall (0 : Pos) (2 * R)
  · rw [Set.indicator_of_mem hh]
    have hr : 0 ≤ ‖h‖ / R := div_nonneg (norm_nonneg _) hR.le
    obtain ⟨h0, h1⟩ := pr_cut_range hχ hr
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  · rw [Set.indicator_of_notMem hh]
    have hn : 2 * R < ‖h‖ := by
      by_contra hcon
      exact hh (by rw [Metric.mem_closedBall, dist_zero_right]; linarith [not_lt.1 hcon])
    have hc : χ (‖h‖ / R) = 0 := hχ.eq_zero _ (by rw [le_div_iff₀ hR]; linarith)
    simp [hc]

theorem pr_farK_bound {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : C2Profile α T f) (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖pr_farK α f Φ χ R t z z'‖ ≤ M := by
  obtain ⟨B, hB0, hB⟩ := pr_score_bound hbase
  obtain ⟨C, hC0, hC⟩ := pr_field_bounded hbase
  refine ⟨B * (R ^ (-α) + C), mul_nonneg hB0 (add_nonneg (Real.rpow_nonneg hR.le _) hC0), ?_⟩
  intro t ht z z'
  unfold pr_farK
  refine (norm_inner_le_norm _ _).trans ?_
  exact mul_le_mul (hB t ht _)
    ((norm_sub_le _ _).trans (add_le_add (pr_regKernel_bound hα hχ hR _) (hC t ht _)))
    (norm_nonneg _) hB0

theorem pr_farK_continuous {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : C2Profile α T f) (hα : IsRieszExponent α) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    Continuous (fun p : Phase × Phase => pr_farK α f Φ χ R t p.1 p.2) := by
  have hg := pr_flow_space_continuous hframe ht
  have hpos : Continuous (fun z : Phase => (Φ t 0 z).1) := continuous_fst.comp hg
  have hψ : Continuous (fun z : Phase => velocityScore f t (Φ t 0 z)) :=
    (pr_score_continuous hbase ht).comp hg
  have hF : Continuous (fun x : Pos => rieszField α f t x) :=
    continuous_iff_continuousAt.2 fun x => (rieszField_hasFDerivAt hα hbase ht x).continuousAt
  have hE : Continuous (fun p : Phase × Phase => rieszField α f t (Φ t 0 p.1).1) :=
    hF.comp (hpos.comp continuous_fst)
  have hK : Continuous (fun p : Phase × Phase =>
      regularisedKernel α χ R ((Φ t 0 p.1).1 - (Φ t 0 p.2).1)) :=
    (pr_regKernel_continuous hα hχ hR).comp
      ((hpos.comp continuous_fst).sub (hpos.comp continuous_snd))
  unfold pr_farK
  exact (hψ.comp continuous_fst).inner (hK.sub hE)

theorem pr_represent_sub {μ : Measure Phase} {K1 K2 : Phase → Phase → ℝ}
    {T1 T2 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (h1 : RepresentsIntegralOperator K1 T1) (h2 : RepresentsIntegralOperator K2 T2)
    (hi1 : ∀ g : Lp ℝ 2 μ, ∀ᵐ x ∂μ, Integrable (fun y => K1 x y * (g : Phase → ℝ) y) μ)
    (hi2 : ∀ g : Lp ℝ 2 μ, ∀ᵐ x ∂μ, Integrable (fun y => K2 x y * (g : Phase → ℝ) y) μ) :
    RepresentsIntegralOperator (fun x y => K1 x y - K2 x y) (T1 - T2) := by
  intro g
  filter_upwards [h1 g, h2 g, hi1 g, hi2 g, Lp.coeFn_sub (T1 g) (T2 g)]
    with x e1 e2 i1 i2 es
  have hsub : (T1 - T2) g = T1 g - T2 g := rfl
  rw [hsub, es, Pi.sub_apply, e1, e2, ← integral_sub i1 i2]
  simp only [sub_mul]

theorem pr_norm_of_rep {μ : Measure Phase} [SFinite μ] {K : Phase → Phase → ℝ}
    (hKm : Measurable (Function.uncurry K)) {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hT : RepresentsIntegralOperator K T) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ ENNReal.ofReal a)
    (hcol : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ ENNReal.ofReal b) :
    ‖T‖ ≤ Real.sqrt (a * b) := by
  refine pr_norm_le_of_sq (K := K) T hT (mul_nonneg ha hb) ?_
  intro g
  have hle := pr_schur_lintegral_sq hKm (Cr := a.toNNReal) (Cc := b.toNNReal) hrow hcol
    (g : Phase → ℝ) (Lp.aestronglyMeasurable g).aemeasurable
  calc ∫⁻ x, ‖∫ y, K x y * (g : Phase → ℝ) y ∂μ‖ₑ ^ 2 ∂μ
      ≤ (a.toNNReal : ENNReal) * ((b.toNNReal : ENNReal) * ∫⁻ y, ‖(g : Phase → ℝ) y‖ₑ ^ 2 ∂μ) :=
        hle
    _ = ENNReal.ofReal (a * b) * ∫⁻ y, ‖(g : Phase → ℝ) y‖ₑ ^ 2 ∂μ := by
        rw [ENNReal.ofReal_mul ha, mul_assoc]
        rfl

theorem pr_farT_exists {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : C2Profile α T f) (hα : IsRieszExponent α) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) :
    ∃ TA : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)),
      ∀ t ∈ profileTimeInterval T, RepresentsIntegralOperator (pr_farK α f Φ χ R t) (TA t) := by
  haveI := C2Profile.isProbabilityMeasure_vlasovMeasure_zero hbase
  obtain ⟨M, hM0, hM⟩ := pr_farK_bound hbase hα hχ hR
  have hex : ∀ t : ℝ, ∃ S : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0),
      t ∈ profileTimeInterval T → RepresentsIntegralOperator (pr_farK α f Φ χ R t) S := by
    intro t
    by_cases ht : t ∈ profileTimeInterval T
    · have hKm : Measurable (Function.uncurry (pr_farK α f Φ χ R t)) :=
        (pr_farK_continuous hbase hα hframe hχ hR ht).measurable
      obtain ⟨S, hS⟩ := pr_schur_exists_operator (μ := vlasovMeasure f 0) hKm
        (Cr := Real.toNNReal M) (Cc := Real.toNNReal M)
        (Filter.Eventually.of_forall fun z => pr_bounded_row (fun z z' => hM t ht z z') z)
        (Filter.Eventually.of_forall fun z' => pr_bounded_col (fun z z' => hM t ht z z') z')
      exact ⟨S, fun _ => hS⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose S hS using hex
  exact ⟨S, hS⟩

theorem pr_pulled_sub_far {α : ℝ} (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (χ : ℝ → ℝ) (R t : ℝ) (z z' : Phase) :
    pulledBackKernel α f Φ t z z' - pr_farK α f Φ χ R t z z' =
      ⟪velocityScore f t (Φ t 0 z), rieszKernel α ((Φ t 0 z).1 - (Φ t 0 z').1) -
        regularisedKernel α χ R ((Φ t 0 z).1 - (Φ t 0 z').1)⟫_ℝ := by
  unfold pulledBackKernel linearisedKernel linearisedForceKernel pr_farK position
  rw [← inner_sub_right]
  congr 1
  abel

theorem pr_farK_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : C2Profile α T f) (hα : IsRieszExponent α) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) {M : ℝ}
    (hM : ∀ z z' : Phase, ‖pr_farK α f Φ χ R t z z'‖ ≤ M) (g : Lp ℝ 2 (vlasovMeasure f 0)) :
    ∀ᵐ x ∂(vlasovMeasure f 0),
      Integrable (fun y => pr_farK α f Φ χ R t x y * (g : Phase → ℝ) y) (vlasovMeasure f 0) := by
  haveI := C2Profile.isProbabilityMeasure_vlasovMeasure_zero hbase
  have hKm : Measurable (Function.uncurry (pr_farK α f Φ χ R t)) :=
    (pr_farK_continuous hbase hα hframe hχ hR ht).measurable
  exact pr_schur_integrable_ae (μ := vlasovMeasure f 0) hKm
    (Cr := Real.toNNReal M) (Cc := Real.toNNReal M)
    (Filter.Eventually.of_forall fun z => pr_bounded_row (fun z z' => hM z z') z)
    (Filter.Eventually.of_forall fun z' => pr_bounded_col (fun z z' => hM z z') z') g

/-- Hilbert–Schmidt operator-norm bound for a representing kernel with finite `L²` mass. -/
theorem pr_hs_op_le {μ : Measure Phase} [SFinite μ] {K : Phase → Phase → ℝ}
    (hKm : Measurable (Function.uncurry K)) {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hT : RepresentsIntegralOperator K T) {L : ENNReal} (hL : L ≠ ⊤)
    (hLdef : L = ∫⁻ x, (∫⁻ y, ‖K x y‖ₑ ^ 2 ∂μ) ∂μ) : ‖T‖ ≤ Real.sqrt L.toReal := by
  refine pr_norm_le_of_sq (K := K) T hT ENNReal.toReal_nonneg ?_
  intro g
  rw [ENNReal.ofReal_toReal hL, hLdef]
  exact pr_hs_sq hKm (g : Phase → ℝ) (Lp.aestronglyMeasurable g).aemeasurable
    (pr_lp_sq_lt_top g).ne

theorem pr_enorm_sq_le {r M : ℝ} (h : |r| ≤ 2 * M) (hM : 0 ≤ M) :
    ‖r‖ₑ ^ 2 ≤ ENNReal.ofReal ((2 * M) ^ 2) := by
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg r)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg r) h 2)

theorem pr_abs_diff_le {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) : |a - b| ≤ 2 * M := by
  have h1 := abs_le.1 ha
  have h2 := abs_le.1 hb
  rw [abs_le]
  constructor <;> linarith

/-- The `L²` mass `∫∫|A_s - A_t|²` of the far-kernel difference. -/
noncomputable def pr_farL {α : ℝ} (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase)
    (χ : ℝ → ℝ) (R : ℝ) (s t : ℝ) : ENNReal :=
  ∫⁻ x, ∫⁻ y, ‖pr_farK α f Φ χ R s x y - pr_farK α f Φ χ R t x y‖ₑ ^ 2 ∂(vlasovMeasure f 0)
    ∂(vlasovMeasure f 0)

theorem pr_farL_le {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : C2Profile α T f) {χ : ℝ → ℝ} {R : ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    {s t : ℝ} (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T)
    (hMb : ∀ z z' : Phase, ‖pr_farK α f Φ χ R s z z'‖ ≤ M)
    (hMt : ∀ z z' : Phase, ‖pr_farK α f Φ χ R t z z'‖ ≤ M) :
    pr_farL (α := α) f Φ χ R s t ≤ ENNReal.ofReal ((2 * M) ^ 2) := by
  haveI := C2Profile.isProbabilityMeasure_vlasovMeasure_zero hbase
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

theorem pr_farL_tendsto {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : C2Profile α T f) (hα : IsRieszExponent α) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {t0 : ℝ}
    (ht0 : t0 ∈ profileTimeInterval T) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase, ‖pr_farK α f Φ χ R t z z'‖ ≤ M) :
    Tendsto (fun s => pr_farL (α := α) f Φ χ R s t0) (𝓝[profileTimeInterval T] t0) (𝓝 0) := by
  haveI := C2Profile.isProbabilityMeasure_vlasovMeasure_zero hbase
  have hpt : ∀ x y : Phase, Tendsto (fun s => ‖pr_farK α f Φ χ R s x y -
      pr_farK α f Φ χ R t0 x y‖ₑ ^ 2) (𝓝[profileTimeInterval T] t0) (𝓝 0) := by
    intro x y
    have hA : Tendsto (fun s => pr_farK α f Φ χ R s x y) (𝓝[profileTimeInterval T] t0)
        (𝓝 (pr_farK α f Φ χ R t0 x y)) :=
      (pr_farA_continuousOn hbase hα hframe hχ hR x y).continuousWithinAt ht0
    have h3 : Tendsto (fun s => pr_farK α f Φ χ R s x y - pr_farK α f Φ χ R t0 x y)
        (𝓝[profileTimeInterval T] t0) (𝓝 0) := by
      simpa using hA.sub_const (pr_farK α f Φ χ R t0 x y)
    have h4 := ((ENNReal.continuous_pow 2).tendsto _).comp
      ((continuous_enorm.tendsto _).comp h3)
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
        have hc1 := (pr_farK_continuous hbase hα hframe hχ hR hs).comp
          (continuous_const.prodMk continuous_id : Continuous fun y : Phase => (x, y))
        have hc2 := (pr_farK_continuous hbase hα hframe hχ hR ht0).comp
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
      have hc := ((pr_farK_continuous hbase hα hframe hχ hR hs).sub
        (pr_farK_continuous hbase hα hframe hχ hR ht0)).measurable.eNorm.pow_const 2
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

theorem pr_farT_tendsto {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : C2Profile α T f) (hα : IsRieszExponent α) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    {TA : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))}
    (hTA : ∀ t ∈ profileTimeInterval T, RepresentsIntegralOperator (pr_farK α f Φ χ R t) (TA t))
    {t0 : ℝ} (ht0 : t0 ∈ profileTimeInterval T) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase, ‖pr_farK α f Φ χ R t z z'‖ ≤ M) :
    Tendsto TA (𝓝[profileTimeInterval T] t0) (𝓝 (TA t0)) := by
  have := C2Profile.isProbabilityMeasure_vlasovMeasure_zero hbase
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hL := pr_farL_tendsto hbase hα hframe hχ hR ht0 hM0 hM
  have hsq : Tendsto (fun s => Real.sqrt (pr_farL (α := α) f Φ χ R s t0).toReal)
      (𝓝[profileTimeInterval T] t0) (𝓝 0) := by
    have h1 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL).sqrt
    simpa using h1
  rw [Metric.tendsto_nhds] at hsq
  filter_upwards [hsq ε hε, self_mem_nhdsWithin] with s hs1 hs2
  have hsub := pr_represent_sub (hTA s hs2) (hTA t0 ht0)
    (fun g => pr_farK_integrable hbase hα hframe hχ hR hs2 (hM s hs2) g)
    (fun g => pr_farK_integrable hbase hα hframe hχ hR ht0 (hM t0 ht0) g)
  have hKm : Measurable (Function.uncurry (fun x y =>
      pr_farK α f Φ χ R s x y - pr_farK α f Φ χ R t0 x y)) :=
    ((pr_farK_continuous hbase hα hframe hχ hR hs2).sub
      (pr_farK_continuous hbase hα hframe hχ hR ht0)).measurable
  have hLtop : pr_farL (α := α) f Φ χ R s t0 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (pr_farL_le hbase hM0 hs2 ht0 (hM s hs2) (hM t0 ht0))
  have hop := pr_hs_op_le (μ := vlasovMeasure f 0) hKm hsub hLtop rfl
  have hε' := hs1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hε'
  rw [dist_eq_norm]
  exact lt_of_le_of_lt hop hε'

/-- The tail mass `∫_{|h| ≤ 2R} |K(h)|` of the Riesz kernel. -/
noncomputable def pr_tailN (α R : ℝ) : ENNReal :=
  ∫⁻ h in Metric.closedBall (0 : Pos) (2 * R), ENNReal.ofReal ‖rieszKernel α h‖

theorem pr_diff_enn_le {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (h : Pos) :
    ENNReal.ofReal ‖rieszKernel α h - regularisedKernel α χ R h‖ ≤
      Set.indicator (Metric.closedBall (0 : Pos) (2 * R))
        (fun y => ENNReal.ofReal ‖rieszKernel α y‖) h := by
  have hle := pr_kernel_diff_le (α := α) hχ hR h
  by_cases hh : h ∈ Metric.closedBall (0 : Pos) (2 * R)
  · rw [Set.indicator_of_mem hh]
    rw [Set.indicator_of_mem hh] at hle
    exact ENNReal.ofReal_le_ofReal hle
  · rw [Set.indicator_of_notMem hh]
    rw [Set.indicator_of_notMem hh] at hle
    have h0 : ‖rieszKernel α h - regularisedKernel α χ R h‖ = 0 :=
      le_antisymm hle (norm_nonneg _)
    simp [h0]

theorem pr_tail_left {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (x : Pos) :
    ∫⁻ y, ENNReal.ofReal ‖rieszKernel α (x - y) - regularisedKernel α χ R (x - y)‖ ≤
      pr_tailN α R := by
  rw [lintegral_sub_left_eq_self (μ := volume)
    (fun h : Pos => ENNReal.ofReal ‖rieszKernel α h - regularisedKernel α χ R h‖) x]
  calc ∫⁻ h, ENNReal.ofReal ‖rieszKernel α h - regularisedKernel α χ R h‖
      ≤ ∫⁻ h, Set.indicator (Metric.closedBall (0 : Pos) (2 * R))
          (fun y => ENNReal.ofReal ‖rieszKernel α y‖) h := lintegral_mono (pr_diff_enn_le hχ hR)
    _ = pr_tailN α R := by
        rw [lintegral_indicator measurableSet_closedBall]
        rfl

theorem pr_tail_right {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (x : Pos) :
    ∫⁻ y, ENNReal.ofReal ‖rieszKernel α (y - x) - regularisedKernel α χ R (y - x)‖ ≤
      pr_tailN α R := by
  rw [lintegral_sub_right_eq_self (μ := volume)
    (fun h : Pos => ENNReal.ofReal ‖rieszKernel α h - regularisedKernel α χ R h‖) x]
  calc ∫⁻ h, ENNReal.ofReal ‖rieszKernel α h - regularisedKernel α χ R h‖
      ≤ ∫⁻ h, Set.indicator (Metric.closedBall (0 : Pos) (2 * R))
          (fun y => ENNReal.ofReal ‖rieszKernel α y‖) h := lintegral_mono (pr_diff_enn_le hχ hR)
    _ = pr_tailN α R := by
        rw [lintegral_indicator measurableSet_closedBall]
        rfl

/-- Cauchy–Schwarz with a bound on the first factor. -/
theorem pr_inner_norm_le {u v : Pos} {B : ℝ} (hu : ‖u‖ ≤ B) :
    ‖(inner ℝ u v : ℝ)‖ ≤ B * ‖v‖ :=
  (norm_inner_le_norm u v).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg v))

/-- Row/column bound of the near remainder: `∫ |r| ≤ B K_c N(R)`, uniformly in the
other variable and in `t ∈ [0,T+1]`. -/
theorem pr_near_row_col {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, ‖velocityScore f t z‖ ≤ B)
    {Kc : ENNReal} (hcst : ∀ t ∈ profileTimeInterval T, ∀ G : Pos → ENNReal, Measurable G →
      ∫⁻ w, G w.1 ∂(vlasovMeasure f t) ≤ Kc * ∫⁻ y, G y ∂(volume : Measure Pos))
    {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    (∀ z : Phase, ∫⁻ z', ENNReal.ofReal ‖pulledBackKernel α f Φ t z z' -
        pr_farK α f Φ χ R t z z'‖ ∂(vlasovMeasure f 0) ≤
          ENNReal.ofReal B * Kc * pr_tailN α R) ∧
    (∀ z' : Phase, ∫⁻ z, ENNReal.ofReal ‖pulledBackKernel α f Φ t z z' -
        pr_farK α f Φ χ R t z z'‖ ∂(vlasovMeasure f 0) ≤
          ENNReal.ofReal B * Kc * pr_tailN α R) := by
  have hdn : Measurable (fun h : Pos => ENNReal.ofReal ‖rieszKernel α h -
      regularisedKernel α χ R h‖) :=
    ENNReal.measurable_ofReal.comp
      ((pr_rieszKernel_measurable α).sub (pr_regKernel_continuous hα hχ hR).measurable).norm
  have hpt_bound : ∀ z z' : Phase, ENNReal.ofReal ‖pulledBackKernel α f Φ t z z' -
      pr_farK α f Φ χ R t z z'‖ ≤ ENNReal.ofReal B *
        ENNReal.ofReal ‖rieszKernel α ((Φ t 0 z).1 - (Φ t 0 z').1) -
          regularisedKernel α χ R ((Φ t 0 z).1 - (Φ t 0 z').1)‖ := by
    intro z z'
    have hreal := pr_inner_norm_le (v := rieszKernel α ((Φ t 0 z).1 - (Φ t 0 z').1) -
      regularisedKernel α χ R ((Φ t 0 z).1 - (Φ t 0 z').1)) (hB t ht (Φ t 0 z))
    calc ENNReal.ofReal ‖pulledBackKernel α f Φ t z z' - pr_farK α f Φ χ R t z z'‖
        = ENNReal.ofReal ‖⟪velocityScore f t (Φ t 0 z), rieszKernel α ((Φ t 0 z).1 - (Φ t 0 z').1) -
          regularisedKernel α χ R ((Φ t 0 z).1 - (Φ t 0 z').1)⟫_ℝ‖ := by
          rw [pr_pulled_sub_far]
      _ ≤ ENNReal.ofReal (B * ‖rieszKernel α ((Φ t 0 z).1 - (Φ t 0 z').1) -
          regularisedKernel α χ R ((Φ t 0 z).1 - (Φ t 0 z').1)‖) := ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal B * ENNReal.ofReal ‖rieszKernel α ((Φ t 0 z).1 - (Φ t 0 z').1) -
          regularisedKernel α χ R ((Φ t 0 z).1 - (Φ t 0 z').1)‖ := ENNReal.ofReal_mul hB0
  have hmp := hframe.pushes_measure t ht
  constructor
  · intro z
    have hGm : Measurable (fun y : Pos => ENNReal.ofReal ‖rieszKernel α ((Φ t 0 z).1 - y) -
        regularisedKernel α χ R ((Φ t 0 z).1 - y)‖) :=
      hdn.comp (measurable_const.sub measurable_id)
    calc ∫⁻ z', ENNReal.ofReal ‖pulledBackKernel α f Φ t z z' - pr_farK α f Φ χ R t z z'‖
          ∂(vlasovMeasure f 0)
        ≤ ∫⁻ z', ENNReal.ofReal B * ENNReal.ofReal ‖rieszKernel α ((Φ t 0 z).1 - (Φ t 0 z').1) -
            regularisedKernel α χ R ((Φ t 0 z).1 - (Φ t 0 z').1)‖ ∂(vlasovMeasure f 0) :=
          lintegral_mono fun z' => hpt_bound z z'
      _ = ENNReal.ofReal B * ∫⁻ z', ENNReal.ofReal ‖rieszKernel α ((Φ t 0 z).1 - (Φ t 0 z').1) -
            regularisedKernel α χ R ((Φ t 0 z).1 - (Φ t 0 z').1)‖ ∂(vlasovMeasure f 0) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal B * ∫⁻ w, (fun y : Pos => ENNReal.ofReal ‖rieszKernel α ((Φ t 0 z).1 - y) -
            regularisedKernel α χ R ((Φ t 0 z).1 - y)‖) w.1 ∂(vlasovMeasure f t) := by
          congr 1
          exact hmp.lintegral_comp (hGm.comp measurable_fst)
      _ ≤ ENNReal.ofReal B * (Kc * ∫⁻ y, ENNReal.ofReal ‖rieszKernel α ((Φ t 0 z).1 - y) -
            regularisedKernel α χ R ((Φ t 0 z).1 - y)‖ ∂(volume : Measure Pos)) :=
          mul_le_mul_of_nonneg_left (hcst t ht _ hGm) zero_le
      _ = ENNReal.ofReal B * Kc * ∫⁻ y, ENNReal.ofReal ‖rieszKernel α ((Φ t 0 z).1 - y) -
            regularisedKernel α χ R ((Φ t 0 z).1 - y)‖ ∂(volume : Measure Pos) := by
          rw [mul_assoc]
      _ ≤ ENNReal.ofReal B * Kc * pr_tailN α R :=
          mul_le_mul_of_nonneg_left (pr_tail_left hχ hR _) zero_le
  · intro z'
    have hGm : Measurable (fun y : Pos => ENNReal.ofReal ‖rieszKernel α (y - (Φ t 0 z').1) -
        regularisedKernel α χ R (y - (Φ t 0 z').1)‖) :=
      hdn.comp (measurable_id.sub measurable_const)
    calc ∫⁻ z, ENNReal.ofReal ‖pulledBackKernel α f Φ t z z' - pr_farK α f Φ χ R t z z'‖
          ∂(vlasovMeasure f 0)
        ≤ ∫⁻ z, ENNReal.ofReal B * ENNReal.ofReal ‖rieszKernel α ((Φ t 0 z).1 - (Φ t 0 z').1) -
            regularisedKernel α χ R ((Φ t 0 z).1 - (Φ t 0 z').1)‖ ∂(vlasovMeasure f 0) :=
          lintegral_mono fun z => hpt_bound z z'
      _ = ENNReal.ofReal B * ∫⁻ z, ENNReal.ofReal ‖rieszKernel α ((Φ t 0 z).1 - (Φ t 0 z').1) -
            regularisedKernel α χ R ((Φ t 0 z).1 - (Φ t 0 z').1)‖ ∂(vlasovMeasure f 0) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal B * ∫⁻ w, (fun y : Pos => ENNReal.ofReal ‖rieszKernel α (y - (Φ t 0 z').1) -
            regularisedKernel α χ R (y - (Φ t 0 z').1)‖) w.1 ∂(vlasovMeasure f t) := by
          congr 1
          exact hmp.lintegral_comp (hGm.comp measurable_fst)
      _ ≤ ENNReal.ofReal B * (Kc * ∫⁻ y, ENNReal.ofReal ‖rieszKernel α (y - (Φ t 0 z').1) -
            regularisedKernel α χ R (y - (Φ t 0 z').1)‖ ∂(volume : Measure Pos)) :=
          mul_le_mul_of_nonneg_left (hcst t ht _ hGm) zero_le
      _ = ENNReal.ofReal B * Kc * ∫⁻ y, ENNReal.ofReal ‖rieszKernel α (y - (Φ t 0 z').1) -
            regularisedKernel α χ R (y - (Φ t 0 z').1)‖ ∂(volume : Measure Pos) := by
          rw [mul_assoc]
      _ ≤ ENNReal.ofReal B * Kc * pr_tailN α R :=
          mul_le_mul_of_nonneg_left (pr_tail_right hχ hR _) zero_le

/-- F4: the near remainder `Tfam t - TA t` is bounded by `B K_c N(R)`, uniformly in `t`. -/
theorem pr_near_norm_le {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : C2Profile α T f) (hα : IsRieszExponent α) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, ‖velocityScore f t z‖ ≤ B)
    {Kc : ENNReal} (hKc : Kc ≠ ⊤) (hcst : ∀ t ∈ profileTimeInterval T, ∀ G : Pos → ENNReal,
      Measurable G → ∫⁻ w, G w.1 ∂(vlasovMeasure f t) ≤ Kc * ∫⁻ y, G y ∂(volume : Measure Pos))
    {Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))}
    (hrep : ∀ t ∈ profileTimeInterval T, RepresentsIntegralOperator (pulledBackKernel α f Φ t) (Tfam t))
    {TA : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))}
    (hTA : ∀ t ∈ profileTimeInterval T, RepresentsIntegralOperator (pr_farK α f Φ χ R t) (TA t))
    (hN : pr_tailN α R ≠ ⊤) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ‖Tfam t - TA t‖ ≤ (ENNReal.ofReal B * Kc * pr_tailN α R).toReal := by
  have := C2Profile.isProbabilityMeasure_vlasovMeasure_zero hbase
  have hfin : ENNReal.ofReal B * Kc * pr_tailN α R ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKc) hN
  have he : ∀ x : ℝ, ‖x‖ₑ = ENNReal.ofReal ‖x‖ := fun x => by
    rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
  have hΨ : Measurable (fun z : Phase => Φ t 0 z) := (pr_flow_space_continuous hframe ht).measurable
  have hKmP : Measurable (Function.uncurry (pulledBackKernel α f Φ t)) :=
    pr_uncurry_comp_measurable (K := linearisedKernel α f t) (pr_linK_measurable hbase ht) hΨ
  obtain ⟨CR, hCR, hrowCR, hcolCR⟩ := pr_pulled_bounds hbase hα hframe ht
  have hrowP : ∀ᵐ x ∂(vlasovMeasure f 0), ∫⁻ y, ‖pulledBackKernel α f Φ t x y‖ₑ ∂(vlasovMeasure f 0)
      ≤ ((CR.toNNReal : NNReal) : ENNReal) :=
    ae_of_all _ fun z => (hrowCR z).trans (ENNReal.coe_toNNReal hCR.ne).ge
  have hcolP : ∀ᵐ y ∂(vlasovMeasure f 0), ∫⁻ x, ‖pulledBackKernel α f Φ t x y‖ₑ ∂(vlasovMeasure f 0)
      ≤ ((CR.toNNReal : NNReal) : ENNReal) :=
    ae_of_all _ fun z' => (hcolCR z').trans (ENNReal.coe_toNNReal hCR.ne).ge
  obtain ⟨M, hM0, hM⟩ := pr_farK_bound hbase hα hχ hR
  have hintP : ∀ g : Lp ℝ 2 (vlasovMeasure f 0), ∀ᵐ x ∂(vlasovMeasure f 0),
      Integrable (fun y => pulledBackKernel α f Φ t x y * (g : Phase → ℝ) y) (vlasovMeasure f 0) :=
    fun g => pr_schur_integrable_ae hKmP hrowP hcolP g
  have hintF : ∀ g : Lp ℝ 2 (vlasovMeasure f 0), ∀ᵐ x ∂(vlasovMeasure f 0),
      Integrable (fun y => pr_farK α f Φ χ R t x y * (g : Phase → ℝ) y) (vlasovMeasure f 0) :=
    fun g => pr_farK_integrable hbase hα hframe hχ hR ht (hM t ht) g
  have hsub := pr_represent_sub (hrep t ht) (hTA t ht) hintP hintF
  have hKmF : Measurable (Function.uncurry (pr_farK α f Φ χ R t)) :=
    (pr_farK_continuous hbase hα hframe hχ hR ht).measurable
  have hKmD : Measurable (Function.uncurry (fun x y =>
      pulledBackKernel α f Φ t x y - pr_farK α f Φ χ R t x y)) := hKmP.sub hKmF
  have hrowD : ∀ᵐ x ∂(vlasovMeasure f 0), ∫⁻ y, ‖pulledBackKernel α f Φ t x y -
      pr_farK α f Φ χ R t x y‖ₑ ∂(vlasovMeasure f 0) ≤
        ENNReal.ofReal (ENNReal.ofReal B * Kc * pr_tailN α R).toReal :=
    ae_of_all _ fun x => by
      rw [ENNReal.ofReal_toReal hfin]
      simp only [he]
      exact (pr_near_row_col hα hframe hχ hR hB0 hB hcst ht).1 x
  have hcolD : ∀ᵐ y ∂(vlasovMeasure f 0), ∫⁻ x, ‖pulledBackKernel α f Φ t x y -
      pr_farK α f Φ χ R t x y‖ₑ ∂(vlasovMeasure f 0) ≤
        ENNReal.ofReal (ENNReal.ofReal B * Kc * pr_tailN α R).toReal :=
    ae_of_all _ fun y => by
      rw [ENNReal.ofReal_toReal hfin]
      simp only [he]
      exact (pr_near_row_col hα hframe hχ hR hB0 hB hcst ht).2 y
  exact (pr_norm_of_rep hKmD hsub ENNReal.toReal_nonneg ENNReal.toReal_nonneg hrowD hcolD).trans
    (le_of_eq (Real.sqrt_mul_self ENNReal.toReal_nonneg))

/-- **Norm continuity of the pulled-back operator (frozen statement proved).** -/
theorem continuousOn_pulledBackOperator_proof {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : C2Profile α T f) (hα : IsRieszExponent α)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    (Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (hrep : RepresentsPulledBackKernelsOn α f Φ (profileTimeInterval T) Tfam) :
    ContinuousOn Tfam (profileTimeInterval T) := by
  obtain ⟨χ, hχ⟩ := pr_cutoff_exists
  obtain ⟨B, hB0, hB⟩ := pr_score_bound hbase
  obtain ⟨Kc, hKcT, hcst⟩ := pr_phase_spatial hbase
  have hKc : Kc ≠ ⊤ := hKcT.ne
  intro t0 ht0
  show Tendsto Tfam (𝓝[profileTimeInterval T] t0) (𝓝 (Tfam t0))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  have hNlim : Tendsto (pr_tailN α) (𝓝[>] 0) (𝓝 0) := pr_tail_tendsto hα
  have hK0 : Tendsto (fun R => ENNReal.ofReal B * Kc * pr_tailN α R) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal B * Kc * 0)) :=
    ENNReal.Tendsto.const_mul hNlim (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKc))
  have hT0 : Tendsto (fun R => (ENNReal.ofReal B * Kc * pr_tailN α R).toReal) (𝓝[>] 0) (𝓝 0) := by
    have hne : ENNReal.ofReal B * Kc * 0 ≠ ⊤ := by simp
    have hz : (ENNReal.ofReal B * Kc * 0).toReal = 0 := by simp
    have h := (ENNReal.tendsto_toReal hne).comp hK0
    rw [hz] at h
    exact h
  have hev : ∀ᶠ R in 𝓝[>] (0 : ℝ), 0 < R ∧ pr_tailN α R ≠ ⊤ ∧
      (ENNReal.ofReal B * Kc * pr_tailN α R).toReal < ε / 3 := by
    have h1 : ∀ᶠ R in 𝓝[>] (0 : ℝ), pr_tailN α R < 1 :=
      hNlim.eventually (Iio_mem_nhds (by norm_num))
    have h2 := hT0.eventually (Iio_mem_nhds hε3)
    filter_upwards [self_mem_nhdsWithin, h1, h2] with R hR hR1 hR2
    exact ⟨hR, ne_top_of_lt hR1, hR2⟩
  obtain ⟨R, hR0, hRN, hRsmall⟩ := hev.exists
  obtain ⟨TA, hTA⟩ := pr_farT_exists hbase hα hframe hχ hR0
  obtain ⟨M, hM0, hM⟩ := pr_farK_bound hbase hα hχ hR0
  have hTAt := pr_farT_tendsto hbase hα hframe hχ hR0 hTA ht0 hM0 hM
  rw [Metric.tendsto_nhds] at hTAt
  filter_upwards [hTAt (ε / 3) hε3, self_mem_nhdsWithin] with s hs1 hs2
  have hn1 := pr_near_norm_le hbase hα hframe hχ hR0 hB0 hB hKc hcst hrep hTA hRN hs2
  have hn2 := pr_near_norm_le hbase hα hframe hχ hR0 hB0 hB hKc hcst hrep hTA hRN ht0
  rw [dist_eq_norm] at hs1 ⊢
  have htri : ‖Tfam s - Tfam t0‖ ≤ ‖Tfam s - TA s‖ + ‖TA s - TA t0‖ + ‖TA t0 - Tfam t0‖ := by
    have e : Tfam s - Tfam t0 = (Tfam s - TA s) + (TA s - TA t0) + (TA t0 - Tfam t0) := by abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
  rw [norm_sub_rev (TA t0) (Tfam t0)] at htri
  linarith

/-- **Propagator-only linearised data (frozen statement proved).** -/
theorem exists_linearisedPropagatorData_proof {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hbase : C2Profile α T f) :
    Nonempty (LinearisedPropagatorData α T f) := by
  have := C2Profile.isProbabilityMeasure_vlasovMeasure_zero hbase
  obtain ⟨Φ, hframe⟩ := exists_vlasovFrame_proof hbase hα
  obtain ⟨Tfam, hrep⟩ := exists_pulledBackOperator_proof hbase hα hframe
  have hcont := continuousOn_pulledBackOperator_proof hbase hα hframe Tfam hrep
  obtain ⟨Ufam, hprop⟩ := exists_isLinearisedPropagator_proof
    (K := pulledBackKernel α f Φ) hrep hcont
  have hcentred : ∀ t ∈ profileTimeInterval T,
      IsSeparatelyCentredKernel (vlasovMeasure f t) (linearisedKernel α f t) :=
    fun t ht => linearisedKernel_separatelyCentred_proof hbase hα ht
  have hcen : ∀ t ∈ profileTimeInterval T,
      IsSeparatelyCentredKernel (vlasovMeasure f 0) (pulledBackKernel α f Φ t) :=
    fun t ht => pulledBackKernel_separatelyCentred_proof hframe hcentred ht
  have hsch : ∀ t ∈ profileTimeInterval T,
      IsSchurKernel (vlasovMeasure f 0) (pulledBackKernel α f Φ t) := by
    intro t ht
    have hKm : Measurable (Function.uncurry (pulledBackKernel α f Φ t)) :=
      pr_uncurry_comp_measurable (K := linearisedKernel α f t) (pr_linK_measurable hbase ht)
        (pr_flow_space_continuous hframe ht).measurable
    obtain ⟨CR, hCR, hrow, hcol⟩ := pr_pulled_bounds hbase hα hframe ht
    exact ⟨hKm,
      ⟨CR.toNNReal, ae_of_all _ fun z => (hrow z).trans (ENNReal.coe_toNNReal hCR.ne).ge⟩,
      ⟨CR.toNNReal, ae_of_all _ fun z' => (hcol z').trans (ENNReal.coe_toNNReal hCR.ne).ge⟩⟩
  exact ⟨⟨Φ, Tfam, Ufam, hframe, hcont, hprop, hcen, hsch⟩⟩

end RieszChaos.Proofs
