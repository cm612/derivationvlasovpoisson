module

public import RieszChaos.ProofsB.SoftShellClose
public import RieszChaos.ProofsB.KernelHSNormFubini

/-!
# Short-interval Hilbert–Schmidt bound for the regularised generator

This module closes the short-time part of the regularised `eq:U` estimate:
for `a ≤ b` in `[0,T0]` with `L (b-a)^2 ≤ 1`, the operator interval integral
`∫_a^b T^d_N(r) dr` is Hilbert–Schmidt with norm `O(√ℓ_N)`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}

/-! ## Elementary interval/measure helpers -/

lemma uIoc_subset_softTimeInterval {a b : ℝ} (ha : 0 ≤ a) {T0 : ℝ}
    (hb : b ≤ T0) (hab : a ≤ b) :
    Set.uIoc a b ⊆ softTimeInterval T0 := by
  intro r hr
  rw [Set.uIoc_of_le hab] at hr
  exact ⟨le_trans ha hr.1.le, le_trans hr.2 hb⟩

lemma aeStronglyMeasurable_soft_interval_prod
    {ρ : Measure (Phase × Phase)} [SFinite ρ]
    {g : ℝ × (Phase × Phase) → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))))
    (ha : 0 ≤ a) (hb : b ≤ T0) (hab : a ≤ b) :
    AEStronglyMeasurable g ((volume.restrict (Set.uIoc a b)).prod ρ) := by
  let S3 : Set (ℝ × (Phase × Phase)) :=
    softTimeInterval T0 ×ˢ (univ : Set (Phase × Phase))
  have hS3meas : MeasurableSet S3 := measurableSet_Icc.prod MeasurableSet.univ
  have hAE : AEStronglyMeasurable g ((volume.prod ρ).restrict S3) :=
    hg.aestronglyMeasurable hS3meas
  have htarget : (volume.restrict (Set.uIoc a b)).prod ρ =
      (volume.prod ρ).restrict ((Set.uIoc a b) ×ˢ (univ : Set (Phase × Phase))) := by
    simpa only using
      (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := ρ) (Set.uIoc a b))
  have hsub : ((Set.uIoc a b) ×ˢ (univ : Set (Phase × Phase))) ⊆ S3 := by
    intro q hq
    exact ⟨uIoc_subset_softTimeInterval ha hb hab hq.1, mem_univ _⟩
  rw [htarget]
  exact hAE.mono_measure (Measure.restrict_mono_set _ hsub)

/-- Joint continuity of the centring part of the regularised pulled-back kernel. -/
lemma regCentring_continuousOn_joint (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun q : ℝ × (Phase × Phase) =>
        regCentringPulledBackKernel χ R f Φ q.1 q.2.1 q.2.2)
      (softTimeInterval T0 ×ˢ (Set.univ : Set (Phase × Phase))) := by
  have hK := regPulled_continuousOn_joint hf hΦ hT0 hχ hR
  have hA := regRaw_continuousOn_joint hf hΦ hT0 hχ hR
  refine (hK.sub hA).congr ?_
  intro q _hq
  change regCentringPulledBackKernel χ R f Φ q.1 q.2.1 q.2.2 =
    regularisedPulledBackKernel 2 χ R f Φ q.1 q.2.1 q.2.2 -
      regRawPulledBackKernel χ R f Φ q.1 q.2.1 q.2.2
  have h := regularisedPulledBackKernel_eq_regRaw_add_regCentring
    (χ := χ) (f := f) (Φ := Φ) R q.1 q.2.1 q.2.2
  linarith

/-- Generic product-integrability criterion: a time-family bounded by an
integrable spatial majorant is integrable on a restricted product interval. -/
lemma integrable_timeRestrict_prod_of_bound {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] {S : Set ℝ} (hS : MeasurableSet S)
    [IsFiniteMeasure (volume.restrict S)]
    {F : ℝ × X → ℝ}
    (hm : AEStronglyMeasurable F ((volume.restrict S).prod ν))
    {g0 : X → ℝ} (hg : Integrable g0 ν)
    (hb : ∀ x ∈ S, ∀ z : X, |F (x, z)| ≤ g0 z) :
    Integrable F ((volume.restrict S).prod ν) := by
  have hs : MeasurableSet {p : ℝ × X | p.1 ∈ S} :=
    hS.preimage measurable_fst
  have hae : ∀ᵐ p ∂((volume.restrict S).prod ν), p.1 ∈ S :=
    (Measure.ae_prod_mem_iff_ae_ae_mem hs).2
      ((ae_restrict_mem hS).mono fun x hx => ae_of_all _ fun y => hx)
  have hg' : Integrable (fun p : ℝ × X => (1 : ℝ) * g0 p.2)
      ((volume.restrict S).prod ν) :=
    (integrable_const (1 : ℝ)).mul_prod hg
  refine Integrable.mono' hg' hm ?_
  filter_upwards [hae] with p hp
  rw [one_mul, Real.norm_eq_abs]
  exact hb p.1 hp p.2

/-- The singular time kernel `(d + |r-r'|)^{-1}` is integrable on a bounded
time square. -/
lemma integrable_inv_add_abs_uIoc {d : ℝ} (hd : 0 < d) {a b : ℝ} (hab : a ≤ b) :
    Integrable (fun s : ℝ × ℝ => (1 : ℝ) / (d + |s.1 - s.2|))
      ((volume.restrict (Set.uIoc a b)).prod (volume.restrict (Set.uIoc a b))) := by
  rw [Set.uIoc_of_le hab]
  let S : Set ℝ := Set.Ioc a b
  have hS : MeasurableSet S := measurableSet_Ioc
  have hvol : volume S ≠ ⊤ := by simp [S, Real.volume_Ioc]
  haveI hfin : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hvol
  let g : ℝ × ℝ → ℝ := fun s => (1 : ℝ) / (d + |s.1 - s.2|)
  have hgcont : Continuous g := by
    refine continuous_const.div ?_ (fun s => by
      have := abs_nonneg (s.1 - s.2); positivity)
    exact continuous_const.add (continuous_abs.comp (continuous_fst.sub continuous_snd))
  have hmeas : AEStronglyMeasurable g ((volume.restrict S).prod (volume.restrict S)) :=
    hgcont.aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  constructor
  · filter_upwards with r
    have hsec_cont : Continuous (fun r' : ℝ => (1 : ℝ) / (d + |r - r'|)) := by
      refine continuous_const.div ?_ (fun r' => by
        have := abs_nonneg (r - r'); positivity)
      exact continuous_const.add (continuous_abs.comp (continuous_const.sub continuous_id))
    exact (hsec_cont.intervalIntegrable (μ := volume) a b).1
  · have hinner : (fun r : ℝ => ∫ r' : ℝ, ‖g (r, r')‖ ∂(volume.restrict S))
        = fun r : ℝ => ∫ r' in a..b, (1 : ℝ) / (d + |r - r'|) := by
      funext r
      rw [intervalIntegral.integral_of_le hab]
      apply integral_congr_ae
      filter_upwards with r'
      have hden : 0 < d + |r - r'| := by positivity
      dsimp [g]
      rw [abs_of_pos (one_div_pos.mpr hden)]
    rw [hinner]
    have hcont : Continuous (fun r : ℝ => ∫ r' in a..b, (1 : ℝ) / (d + |r - r'|)) := by
      have hjoint : Continuous (fun p : ℝ × ℝ => (1 : ℝ) / (d + |p.1 - p.2|)) := by
        refine continuous_const.div ?_ (fun p => by
          have := abs_nonneg (p.1 - p.2); positivity)
        exact continuous_const.add (continuous_abs.comp (continuous_fst.sub continuous_snd))
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun r r' => (1 : ℝ) / (d + |r - r'|)) hjoint a b
    exact (hcont.intervalIntegrable (μ := volume) a b).1

/-! ## Combining two Hilbert–Schmidt kernels -/

lemma kernelHSNormSq_add_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P Q : Phase → Phase → ℝ}
    (hP : MemLp (Function.uncurry P) 2 (μ.prod μ))
    (hQ : MemLp (Function.uncurry Q) 2 (μ.prod μ)) :
    MemLp (Function.uncurry (fun z z' => P z z' + Q z z')) 2 (μ.prod μ) ∧
    kernelHSNormSq μ (fun z z' => P z z' + Q z z') ≤
      (Real.sqrt (kernelHSNormSq μ P) + Real.sqrt (kernelHSNormSq μ Q)) ^ 2 := by
  let ρ : Measure (Phase × Phase) := μ.prod μ
  haveI : IsProbabilityMeasure ρ := by
    dsimp [ρ]; infer_instance
  let fP : Phase × Phase → ℝ := Function.uncurry P
  let fQ : Phase × Phase → ℝ := Function.uncurry Q
  have hfP : MemLp fP 2 ρ := by simpa [fP, ρ] using hP
  have hfQ : MemLp fQ 2 ρ := by simpa [fQ, ρ] using hQ
  have hMem : MemLp (Function.uncurry (fun z z' => P z z' + Q z z')) 2 ρ := by
    have hsum := hfP.add hfQ
    have hfun : Function.uncurry (fun z z' => P z z' + Q z z') = fP + fQ := by
      funext p; rfl
    rwa [hfun]
  refine ⟨by simpa [ρ] using hMem, ?_⟩
  have hP2 : Integrable (fun p : Phase × Phase => (fP p) ^ 2) ρ :=
    hfP.integrable_sq
  have hQ2 : Integrable (fun p : Phase × Phase => (fQ p) ^ 2) ρ :=
    hfQ.integrable_sq
  have hPQ : Integrable (fun p : Phase × Phase => fP p * fQ p) ρ :=
    hfP.integrable_mul hfQ
  have hExp : (fun p : Phase × Phase => (fP p + fQ p) ^ 2) =
      fun p => (fP p) ^ 2 + 2 * (fP p * fQ p) + (fQ p) ^ 2 := by
    funext p; ring
  have hSqInt : Integrable (fun p : Phase × Phase => (fP p + fQ p) ^ 2) ρ := by
    rw [hExp]
    exact (hP2.add (hPQ.const_mul 2)).add hQ2
  have hIntExp : ∫ p : Phase × Phase, (fP p + fQ p) ^ 2 ∂ρ =
      (∫ p : Phase × Phase, (fP p) ^ 2 ∂ρ) +
        2 * (∫ p : Phase × Phase, fP p * fQ p ∂ρ) +
        (∫ p : Phase × Phase, (fQ p) ^ 2 ∂ρ) := by
    rw [hExp]
    have hAdd1 : Integrable (fun p : Phase × Phase =>
        (fP p) ^ 2 + 2 * (fP p * fQ p)) ρ := hP2.add (hPQ.const_mul 2)
    rw [integral_add hAdd1 hQ2, integral_add hP2 (hPQ.const_mul 2),
      integral_const_mul]
  -- Cauchy–Schwarz on the product measure
  have hpq : Real.HolderConjugate 2 2 := Real.HolderConjugate.two_two
  have hholder := integral_mul_norm_le_Lp_mul_Lq (μ := ρ) (p := (2 : ℝ)) (q := (2 : ℝ))
    hpq (by simpa using hfP) (by simpa using hfQ)
  have hnormP : (fun p : Phase × Phase => ‖fP p‖ ^ (2 : ℝ)) =
      fun p => (fP p) ^ 2 := by
    funext p
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hnormQ : (fun p : Phase × Phase => ‖fQ p‖ ^ (2 : ℝ)) =
      fun p => (fQ p) ^ 2 := by
    funext p
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hprodnorm : (fun p : Phase × Phase => ‖fP p‖ * ‖fQ p‖) =
      fun p => |fP p * fQ p| := by
    funext p
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  have hholder' : ∫ p : Phase × Phase, |fP p * fQ p| ∂ρ ≤
      Real.sqrt (∫ p : Phase × Phase, (fP p) ^ 2 ∂ρ) *
        Real.sqrt (∫ p : Phase × Phase, (fQ p) ^ 2 ∂ρ) := by
    rw [← hprodnorm]
    calc (∫ p : Phase × Phase, ‖fP p‖ * ‖fQ p‖ ∂ρ)
        ≤ (∫ p : Phase × Phase, ‖fP p‖ ^ (2 : ℝ) ∂ρ) ^ (1 / (2 : ℝ)) *
            (∫ p : Phase × Phase, ‖fQ p‖ ^ (2 : ℝ) ∂ρ) ^ (1 / (2 : ℝ)) := hholder
      _ = Real.sqrt (∫ p : Phase × Phase, (fP p) ^ 2 ∂ρ) *
            Real.sqrt (∫ p : Phase × Phase, (fQ p) ^ 2 ∂ρ) := by
          rw [hnormP, hnormQ, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hCS : |∫ p : Phase × Phase, fP p * fQ p ∂ρ| ≤
      Real.sqrt (∫ p : Phase × Phase, (fP p) ^ 2 ∂ρ) *
        Real.sqrt (∫ p : Phase × Phase, (fQ p) ^ 2 ∂ρ) := by
    calc |∫ p : Phase × Phase, fP p * fQ p ∂ρ|
        ≤ ∫ p : Phase × Phase, |fP p * fQ p| ∂ρ := abs_integral_le_integral_abs
      _ ≤ _ := hholder'
  have hA0 : 0 ≤ ∫ p : Phase × Phase, (fP p) ^ 2 ∂ρ :=
    integral_nonneg fun p => sq_nonneg _
  have hB0 : 0 ≤ ∫ p : Phase × Phase, (fQ p) ^ 2 ∂ρ :=
    integral_nonneg fun p => sq_nonneg _
  have hCS' : ∫ p : Phase × Phase, fP p * fQ p ∂ρ ≤
      Real.sqrt (∫ p : Phase × Phase, (fP p) ^ 2 ∂ρ) *
        Real.sqrt (∫ p : Phase × Phase, (fQ p) ^ 2 ∂ρ) :=
    (abs_le.mp hCS).2
  have htarget : kernelHSNormSq μ (fun z z' => P z z' + Q z z') =
      ∫ p : Phase × Phase, (fP p + fQ p) ^ 2 ∂ρ := by
    rfl
  rw [htarget, hIntExp]
  have hRHS : (Real.sqrt (kernelHSNormSq μ P) + Real.sqrt (kernelHSNormSq μ Q)) ^ 2 =
      (∫ p : Phase × Phase, (fP p) ^ 2 ∂ρ) +
        2 * (Real.sqrt (∫ p : Phase × Phase, (fP p) ^ 2 ∂ρ) *
          Real.sqrt (∫ p : Phase × Phase, (fQ p) ^ 2 ∂ρ)) +
        (∫ p : Phase × Phase, (fQ p) ^ 2 ∂ρ) := by
    have hPint : kernelHSNormSq μ P = ∫ p : Phase × Phase, (fP p) ^ 2 ∂ρ := rfl
    have hQint : kernelHSNormSq μ Q = ∫ p : Phase × Phase, (fQ p) ^ 2 ∂ρ := rfl
    rw [hPint, hQint, add_sq, Real.sq_sqrt hA0, Real.sq_sqrt hB0]
    ring
  rw [hRHS]
  nlinarith [hCS']

/-- The regularised pulled-back kernel is a Schur kernel uniformly in the
regularisation scale. -/
lemma soft_regPulled_isSchurKernel (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    IsSchurKernel (vlasovMeasure f 0)
      (regularisedPulledBackKernel 2 χ R f Φ t) := by
  obtain ⟨C1, hC10, hrow⟩ := m14_regKernel_row_lintegral_bound hχ hT0 hf hΦ
  obtain ⟨C2, hC20, hcol⟩ := m14_regKernel_column_lintegral_bound hχ hT0 hf hΦ
  have hcoe1 : ((Real.toNNReal C1 : NNReal) : ENNReal) = ENNReal.ofReal C1 := by
    rw [ENNReal.coe_nnreal_eq, Real.coe_toNNReal]
    exact hC10
  have hcoe2 : ((Real.toNNReal C2 : NNReal) : ENNReal) = ENNReal.ofReal C2 := by
    rw [ENNReal.coe_nnreal_eq, Real.coe_toNNReal]
    exact hC20
  refine ⟨m14_reg_pulled_measurable hf hΦ hT0 hχ hR ht, ?_, ?_⟩
  · refine ⟨Real.toNNReal C1, Filter.Eventually.of_forall fun z => ?_⟩
    rw [hcoe1]
    exact hrow R hR t ht z
  · refine ⟨Real.toNNReal C2, Filter.Eventually.of_forall fun z' => ?_⟩
    rw [hcoe2]
    exact hcol R hR t ht z'

/-! ## Attraction part: the short-time Hilbert–Schmidt kernel bound -/

set_option maxHeartbeats 790000 in
lemma regRaw_timeIntegrated_kernelHSNormSq_le
    {σ : ℝ} (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ)
    (hT0 : 0 < T0) (hχ : SmoothCutoff χ) (hσ0 : 0 < σ) {N : ℕ} (hN : 1 < N)
    (L : ℝ) (hL0 : 0 ≤ L)
    (hTaylor : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      L * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖)
    {K0 : ℝ} (hK00 : 0 ≤ K0)
    (hCross : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0, r ≠ r' →
      L * |r - r'| ^ 2 ≤ 1 →
      ∫ p : Phase × Phase, |regRawPulledBackKernel χ (softCutoffScale σ N) f Φ r p.1 p.2 *
          regRawPulledBackKernel χ (softCutoffScale σ N) f Φ r' p.1 p.2|
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ≤
        K0 / (softCutoffScale σ N + |r - r'|))
    {a b : ℝ} (ha0 : 0 ≤ a) (hbT : b ≤ T0) (hab : a ≤ b)
    (hshort : L * (b - a) ^ 2 ≤ 1) :
    IsHilbertSchmidtKernel (vlasovMeasure f 0)
        (timeIntegratedKernel (fun r => regRawPulledBackKernel χ (softCutoffScale σ N) f Φ r) a b) ∧
      kernelHSNormSq (vlasovMeasure f 0)
        (timeIntegratedKernel (fun r => regRawPulledBackKernel χ (softCutoffScale σ N) f Φ r) a b) ≤
        K0 * (2 * (b - a) * Real.log ((softCutoffScale σ N + (b - a)) /
          softCutoffScale σ N)) := by
  set μ := vlasovMeasure f 0 with hμdef
  haveI hμprob : IsProbabilityMeasure μ :=
    svb_soft_isProbabilityMeasure_vlasovMeasure_zero hbase hT0.le
  set d := softCutoffScale σ N with hddef
  have hd0 : 0 < d := softCutoffScale_pos (by omega)
  set A : ℝ → Phase → Phase → ℝ := fun r => regRawPulledBackKernel χ d f Φ r with hAdef
  set S : Set ℝ := Set.uIoc a b with hSdef
  have hSmeas : MeasurableSet S := measurableSet_uIoc
  have hvolfin : volume S ≠ ⊤ := by
    rw [hSdef, Set.uIoc_of_le hab, Real.volume_Ioc]
    simp
  haveI hSfin : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hvolfin
  have hmeasA : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => A q.1 q.2.1 q.2.2)
      ((volume.restrict S).prod (μ.prod μ)) := by
    refine aeStronglyMeasurable_soft_interval_prod (T0 := T0) (ρ := μ.prod μ) ?_ ha0 hbT hab
    simpa [A, d] using regRaw_continuousOn_joint hbase hframe hT0 hχ hd0
  -- majorant on the time square
  let g : ℝ × ℝ → ℝ := fun s => K0 * ((1 : ℝ) / (d + |s.1 - s.2|))
  have hg0 : ∀ s : ℝ × ℝ, 0 ≤ g s := by
    intro s
    dsimp [g]
    positivity
  have hgint : Integrable g
      ((volume.restrict S).prod (volume.restrict S)) := by
    have h1 : Integrable (fun s : ℝ × ℝ => (1 : ℝ) / (d + |s.1 - s.2|))
        ((volume.restrict S).prod (volume.restrict S)) := by
      simpa [S] using integrable_inv_add_abs_uIoc hd0 hab
    have h2 := h1.const_mul K0
    simpa [g] using h2
  -- a.e. diagonal exclusion
  have hdiag_ae : ∀ᵐ s ∂((volume.restrict S).prod (volume.restrict S)), s.1 ≠ s.2 := by
    let ν : Measure ℝ := volume.restrict S
    have hνsing : ∀ r : ℝ, ν {r} = 0 := by
      intro r
      dsimp [ν]
      rw [Measure.restrict_apply (measurableSet_singleton r)]
      have hsub : ({r} : Set ℝ) ∩ S ⊆ ({r} : Set ℝ) := Set.inter_subset_left
      exact measure_mono_null hsub (Real.volume_singleton (a := r))
    have hset : MeasurableSet {s : ℝ × ℝ | s.1 ≠ s.2} := by
      have hclosed : IsClosed {s : ℝ × ℝ | s.1 = s.2} := isClosed_diagonal
      exact hclosed.measurableSet.compl
    rw [Measure.ae_prod_iff_ae_ae hset]
    filter_upwards with r
    rw [ae_iff]
    have hbad : {r' : ℝ | ¬ r ≠ r'} = {r} := by
      ext r'; simp
    rw [hbad]
    exact hνsing r
  have hae1 : ∀ᵐ s ∂((volume.restrict S).prod (volume.restrict S)), s.1 ∈ S := by
    have hs : MeasurableSet {s : ℝ × ℝ | s.1 ∈ S} := hSmeas.preimage measurable_fst
    exact (Measure.ae_prod_mem_iff_ae_ae_mem hs).2
      ((ae_restrict_mem hSmeas).mono fun x hx => ae_of_all _ fun y => hx)
  have hae2 : ∀ᵐ s ∂((volume.restrict S).prod (volume.restrict S)), s.2 ∈ S := by
    have hs : MeasurableSet {s : ℝ × ℝ | s.2 ∈ S} := hSmeas.preimage measurable_snd
    exact (Measure.ae_prod_mem_iff_ae_ae_mem hs).2
      (ae_of_all _ fun x => (ae_restrict_mem hSmeas).mono fun y hy => hy)
  have hbound : ∀ᵐ s ∂((volume.restrict S).prod (volume.restrict S)),
      ∫⁻ p : Phase × Phase, ‖A s.1 p.1 p.2 * A s.2 p.1 p.2‖ₑ ∂(μ.prod μ) ≤
        ENNReal.ofReal (g s) := by
    filter_upwards [hae1, hae2, hdiag_ae] with s hs1 hs2 hsne
    have hs1I : s.1 ∈ Set.Ioc a b := by
      rw [hSdef, Set.uIoc_of_le hab] at hs1; exact hs1
    have hs2I : s.2 ∈ Set.Ioc a b := by
      rw [hSdef, Set.uIoc_of_le hab] at hs2; exact hs2
    have hr : s.1 ∈ softTimeInterval T0 :=
      uIoc_subset_softTimeInterval ha0 hbT hab (by
        rw [Set.uIoc_of_le hab]; exact hs1I)
    have hr' : s.2 ∈ softTimeInterval T0 :=
      uIoc_subset_softTimeInterval ha0 hbT hab (by
        rw [Set.uIoc_of_le hab]; exact hs2I)
    have hdiff_le : |s.1 - s.2| ≤ b - a := by
      rw [abs_le]
      constructor <;> linarith [hs1I.1, hs1I.2, hs2I.1, hs2I.2]
    have hbma0 : 0 ≤ b - a := sub_nonneg.mpr hab
    have hshort_s : L * |s.1 - s.2| ^ 2 ≤ 1 := by
      have hsq : |s.1 - s.2| ^ 2 ≤ (b - a) ^ 2 := by
        nlinarith [abs_nonneg (s.1 - s.2), hdiff_le, hbma0]
      nlinarith [hL0, hsq, hshort]
    have hcross := hCross s.1 hr s.2 hr' hsne hshort_s
    -- integrability in the phase pair
    have hψ1 : ∀ z : Phase, ‖velocityScore f s.1 (Φ s.1 0 z)‖ ≤
        Classical.choose hbase.score_boundedLipschitz.bounded := by
      intro z
      exact (Classical.choose_spec hbase.score_boundedLipschitz.bounded).2 s.1 hr (Φ s.1 0 z)
    have hψ2 : ∀ z : Phase, ‖velocityScore f s.2 (Φ s.2 0 z)‖ ≤
        Classical.choose hbase.score_boundedLipschitz.bounded := by
      intro z
      exact (Classical.choose_spec hbase.score_boundedLipschitz.bounded).2 s.2 hr' (Φ s.2 0 z)
    let Bc : ℝ := Classical.choose hbase.score_boundedLipschitz.bounded
    have hBc0 : 0 ≤ Bc := (Classical.choose_spec hbase.score_boundedLipschitz.bounded).1
    have hAbound : ∀ p : Phase × Phase,
        |A s.1 p.1 p.2 * A s.2 p.1 p.2| ≤ (Bc * d ^ (-2 : ℝ)) ^ 2 := by
      intro p
      rw [abs_mul]
      have h1 := abs_regRaw_le_inv_sq (f := f) (Φ := Φ) hχ hd0 (B := Bc) hBc0 hψ1 p.1 p.2
      have h2 := abs_regRaw_le_inv_sq (f := f) (Φ := Φ) hχ hd0 (B := Bc) hBc0 hψ2 p.1 p.2
      have hC0 : 0 ≤ Bc * d ^ (-2 : ℝ) :=
        mul_nonneg hBc0 (Real.rpow_nonneg hd0.le _)
      have hprod := mul_le_mul h1 h2 (abs_nonneg _) hC0
      simpa [A, sq] using hprod
    have hAm1 : Measurable (Function.uncurry (A s.1)) := by
      simpa [A, d] using regRaw_measurable_time hbase hframe hT0 hχ hd0 hr
    have hAm2 : Measurable (Function.uncurry (A s.2)) := by
      simpa [A, d] using regRaw_measurable_time hbase hframe hT0 hχ hd0 hr'
    have hprod_meas : AEStronglyMeasurable
        (fun p : Phase × Phase => |A s.1 p.1 p.2 * A s.2 p.1 p.2|) (μ.prod μ) :=
      (Continuous.comp_aestronglyMeasurable continuous_abs
        (hAm1.aestronglyMeasurable.mul hAm2.aestronglyMeasurable))
    have hInt_abs : Integrable
        (fun p : Phase × Phase => |A s.1 p.1 p.2 * A s.2 p.1 p.2|) (μ.prod μ) := by
      refine Integrable.of_bound hprod_meas ((Bc * d ^ (-2 : ℝ)) ^ 2) ?_
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_abs]
      exact hAbound p
    have hlin_eq : ∫⁻ p : Phase × Phase,
        ‖A s.1 p.1 p.2 * A s.2 p.1 p.2‖ₑ ∂(μ.prod μ) =
        ENNReal.ofReal (∫ p : Phase × Phase,
          |A s.1 p.1 p.2 * A s.2 p.1 p.2| ∂(μ.prod μ)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hInt_abs
        (Filter.Eventually.of_forall fun p => abs_nonneg _)]
      refine lintegral_congr fun p => ?_
      simpa [Real.eNorm_eq_ofReal_abs]
    rw [hlin_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∫ p : Phase × Phase, |A s.1 p.1 p.2 * A s.2 p.1 p.2| ∂(μ.prod μ)
        ≤ K0 / (d + |s.1 - s.2|) := hcross
      _ = g s := by
          dsimp [g]
          ring
  obtain ⟨hKint, hKbound⟩ :=
    kernelHSNormSq_timeIntegratedKernel_le_of_lintegral_majorant
      (μ := μ) (K := A) (a := a) (b := b) hab hmeasA hg0 hgint hbound
  refine ⟨hKint, ?_⟩
  refine hKbound.trans ?_
  have hlinear := interval_integral_linear_bound (d := d) hd0 hab
  have hg_eq : (∫ r in a..b, ∫ r' in a..b, g (r, r')) =
      K0 * (∫ r in a..b, ∫ r' in a..b, (1 : ℝ) / (d + |r - r'|) ∂volume) := by
    dsimp [g]
    simp_rw [intervalIntegral.integral_const_mul]
  rw [hg_eq]
  exact mul_le_mul_of_nonneg_left hlinear hK00

/-! ## Centring part: bounded time integral -/

set_option maxHeartbeats 600000 in
lemma regCentring_timeIntegrated_kernelHSNormSq_le
    {σ : ℝ} (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ)
    (hT0 : 0 < T0) (hχ : SmoothCutoff χ) {N : ℕ} (hN : 1 < N)
    {B CE : ℝ} (hB0 : 0 ≤ B) (hCE0 : 0 ≤ CE)
    (hBscore : ∀ r ∈ softTimeInterval T0, ∀ z : Phase,
      ‖velocityScore f r z‖ ≤ B)
    (hEbound : ∀ r ∈ softTimeInterval T0, ∀ x : Pos,
      ‖regularisedRieszField 2 χ (softCutoffScale σ N) f r x‖ ≤ CE)
    {a b : ℝ} (ha0 : 0 ≤ a) (hbT : b ≤ T0) (hab : a ≤ b) :
    IsHilbertSchmidtKernel (vlasovMeasure f 0)
        (timeIntegratedKernel
          (fun r => regCentringPulledBackKernel χ (softCutoffScale σ N) f Φ r) a b) ∧
      kernelHSNormSq (vlasovMeasure f 0)
        (timeIntegratedKernel
          (fun r => regCentringPulledBackKernel χ (softCutoffScale σ N) f Φ r) a b) ≤
        (B * CE) ^ 2 * (b - a) ^ 2 := by
  set μ := vlasovMeasure f 0 with hμdef
  haveI hμprob : IsProbabilityMeasure μ :=
    svb_soft_isProbabilityMeasure_vlasovMeasure_zero hbase hT0.le
  set d := softCutoffScale σ N with hddef
  have hd0 : 0 < d := softCutoffScale_pos (by omega)
  set E : ℝ → Phase → Phase → ℝ := fun r => regCentringPulledBackKernel χ d f Φ r with hEdef
  set S : Set ℝ := Set.uIoc a b with hSdef
  have hSmeas : MeasurableSet S := measurableSet_uIoc
  have hvolfin : volume S ≠ ⊤ := by
    rw [hSdef, Set.uIoc_of_le hab, Real.volume_Ioc]
    simp
  haveI hSfin : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hvolfin
  haveI hprod_fin : IsFiniteMeasure ((volume.restrict S).prod (volume.restrict S)) :=
    inferInstance
  have hmeasE : AEStronglyMeasurable
      (fun q : ℝ × (Phase × Phase) => E q.1 q.2.1 q.2.2)
      ((volume.restrict S).prod (μ.prod μ)) := by
    refine aeStronglyMeasurable_soft_interval_prod (T0 := T0) (ρ := μ.prod μ) ?_ ha0 hbT hab
    simpa [E, d] using regCentring_continuousOn_joint hbase hframe hT0 hχ hd0
  let g : ℝ × ℝ → ℝ := fun _s => (B * CE) ^ 2
  have hg0 : ∀ s : ℝ × ℝ, 0 ≤ g s := by
    intro s
    dsimp [g]
    positivity
  have hgint : Integrable g
      ((volume.restrict S).prod (volume.restrict S)) :=
    integrable_const ((B * CE) ^ 2)
  have hae1 : ∀ᵐ s ∂((volume.restrict S).prod (volume.restrict S)), s.1 ∈ S := by
    have hs : MeasurableSet {s : ℝ × ℝ | s.1 ∈ S} := hSmeas.preimage measurable_fst
    exact (Measure.ae_prod_mem_iff_ae_ae_mem hs).2
      ((ae_restrict_mem hSmeas).mono fun x hx => ae_of_all _ fun y => hx)
  have hae2 : ∀ᵐ s ∂((volume.restrict S).prod (volume.restrict S)), s.2 ∈ S := by
    have hs : MeasurableSet {s : ℝ × ℝ | s.2 ∈ S} := hSmeas.preimage measurable_snd
    exact (Measure.ae_prod_mem_iff_ae_ae_mem hs).2
      (ae_of_all _ fun x => (ae_restrict_mem hSmeas).mono fun y hy => hy)
  have hbound : ∀ᵐ s ∂((volume.restrict S).prod (volume.restrict S)),
      ∫⁻ p : Phase × Phase, ‖E s.1 p.1 p.2 * E s.2 p.1 p.2‖ₑ ∂(μ.prod μ) ≤
        ENNReal.ofReal (g s) := by
    filter_upwards [hae1, hae2] with s hs1 hs2
    have hr : s.1 ∈ softTimeInterval T0 :=
      uIoc_subset_softTimeInterval ha0 hbT hab (by rwa [hSdef] at hs1)
    have hr' : s.2 ∈ softTimeInterval T0 :=
      uIoc_subset_softTimeInterval ha0 hbT hab (by rwa [hSdef] at hs2)
    have hpt : ∀ p : Phase × Phase,
        ‖E s.1 p.1 p.2 * E s.2 p.1 p.2‖ₑ ≤ ENNReal.ofReal ((B * CE) ^ 2) := by
      intro p
      have h1 : |E s.1 p.1 p.2| ≤ B * CE := by
        simpa [E, d] using
          (abs_regCentring_le (χ := χ) (R := d) (f := f) (Φ := Φ) (t := s.1)
            (B := B) (CE := CE) hB0 hCE0
            (fun z => hBscore s.1 hr (Φ s.1 0 z))
            (fun x => hEbound s.1 hr x) p.1 p.2)
      have h2 : |E s.2 p.1 p.2| ≤ B * CE := by
        simpa [E, d] using
          (abs_regCentring_le (χ := χ) (R := d) (f := f) (Φ := Φ) (t := s.2)
            (B := B) (CE := CE) hB0 hCE0
            (fun z => hBscore s.2 hr' (Φ s.2 0 z))
            (fun x => hEbound s.2 hr' x) p.1 p.2)
      rw [Real.eNorm_eq_ofReal_abs, abs_mul]
      apply ENNReal.ofReal_le_ofReal
      have hBC0 : 0 ≤ B * CE := mul_nonneg hB0 hCE0
      calc |E s.1 p.1 p.2| * |E s.2 p.1 p.2|
          ≤ (B * CE) * (B * CE) :=
            mul_le_mul h1 h2 (abs_nonneg _) hBC0
        _ = (B * CE) ^ 2 := by ring
    have hmono : ∫⁻ p : Phase × Phase, ‖E s.1 p.1 p.2 * E s.2 p.1 p.2‖ₑ ∂(μ.prod μ) ≤
        ∫⁻ _p : Phase × Phase, ENNReal.ofReal ((B * CE) ^ 2) ∂(μ.prod μ) :=
      lintegral_mono hpt
    rw [lintegral_const, measure_univ, mul_one] at hmono
    simpa [g] using hmono
  obtain ⟨hKint, hKbound⟩ :=
    kernelHSNormSq_timeIntegratedKernel_le_of_lintegral_majorant
      (μ := μ) (K := E) (a := a) (b := b) hab hmeasE hg0 hgint hbound
  refine ⟨hKint, ?_⟩
  refine hKbound.trans ?_
  have hconst : (∫ r in a..b, ∫ r' in a..b, g (r, r')) =
      (B * CE) ^ 2 * (b - a) ^ 2 := by
    dsimp [g]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [hconst]

/-! ## Full regularised kernel: short-time Hilbert–Schmidt kernel norm -/

set_option maxHeartbeats 790000 in
lemma regPulled_timeIntegrated_kernelHSNorm_le_short
    {σ : ℝ} (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ)
    (hT0 : 0 < T0) (hχ : SmoothCutoff χ) (hσ0 : 0 < σ) {N : ℕ} (hN : 1 < N)
    (L : ℝ) (hL0 : 0 ≤ L)
    (hTaylor : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      L * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖)
    {K0 : ℝ} (hK00 : 0 ≤ K0)
    (hCross : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0, r ≠ r' →
      L * |r - r'| ^ 2 ≤ 1 →
      ∫ p : Phase × Phase, |regRawPulledBackKernel χ (softCutoffScale σ N) f Φ r p.1 p.2 *
          regRawPulledBackKernel χ (softCutoffScale σ N) f Φ r' p.1 p.2|
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ≤
        K0 / (softCutoffScale σ N + |r - r'|))
    {B CE : ℝ} (hB0 : 0 ≤ B) (hCE0 : 0 ≤ CE)
    (hBscore : ∀ r ∈ softTimeInterval T0, ∀ z : Phase,
      ‖velocityScore f r z‖ ≤ B)
    (hEbound : ∀ r ∈ softTimeInterval T0, ∀ x : Pos,
      ‖regularisedRieszField 2 χ (softCutoffScale σ N) f r x‖ ≤ CE)
    {a b : ℝ} (ha0 : 0 ≤ a) (hbT : b ≤ T0) (hab : a ≤ b)
    (hshort : L * (b - a) ^ 2 ≤ 1) :
    IsHilbertSchmidtKernel (vlasovMeasure f 0)
        (timeIntegratedKernel
          (fun r => regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ r) a b) ∧
      kernelHSNorm (vlasovMeasure f 0)
        (timeIntegratedKernel
          (fun r => regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ r) a b) ≤
        Real.sqrt (K0 * (2 * (b - a) *
            Real.log ((softCutoffScale σ N + (b - a)) / softCutoffScale σ N))) +
          B * CE * (b - a) := by
  set μ := vlasovMeasure f 0 with hμdef
  haveI hμprob : IsProbabilityMeasure μ :=
    svb_soft_isProbabilityMeasure_vlasovMeasure_zero hbase hT0.le
  set d := softCutoffScale σ N with hddef
  have hd0 : 0 < d := softCutoffScale_pos (by omega)
  set K : ℝ → Phase → Phase → ℝ := fun r =>
    regularisedPulledBackKernel 2 χ d f Φ r with hKdef
  set A : ℝ → Phase → Phase → ℝ := fun r => regRawPulledBackKernel χ d f Φ r with hAdef
  set E : ℝ → Phase → Phase → ℝ := fun r => regCentringPulledBackKernel χ d f Φ r with hEdef
  obtain ⟨hAint, hAboundSq⟩ :=
    regRaw_timeIntegrated_kernelHSNormSq_le (T0 := T0) (f := f) (Φ := Φ) (χ := χ)
      hbase hframe hT0 hχ hσ0 hN L hL0 hTaylor hK00 hCross ha0 hbT hab hshort
  obtain ⟨hEint, hEboundSq⟩ :=
    regCentring_timeIntegrated_kernelHSNormSq_le (T0 := T0) (f := f) (Φ := Φ) (χ := χ)
      hbase hframe hT0 hχ hN hB0 hCE0 hBscore hEbound ha0 hbT hab
  -- `timeIntegratedKernel K = timeIntegratedKernel A + timeIntegratedKernel E`
  have hK_eq : timeIntegratedKernel K a b =
      fun z z' => timeIntegratedKernel A a b z z' + timeIntegratedKernel E a b z z' := by
    funext z z'
    dsimp [timeIntegratedKernel]
    have hsub_uIcc : Set.uIcc a b ⊆ softTimeInterval T0 := by
      rw [Set.uIcc_of_le hab]
      intro r hr
      exact ⟨le_trans ha0 hr.1, le_trans hr.2 hbT⟩
    have hEcont : ContinuousOn (fun r : ℝ => E r z z') (Set.uIcc a b) :=
      (regCentring_continuousOn_time (T0 := T0) (f := f) (Φ := Φ) (χ := χ)
        hbase hframe hT0 hχ hd0 z z').mono hsub_uIcc
    have hKcont : ContinuousOn (fun r : ℝ => K r z z') (Set.uIcc a b) :=
      (regPulled_continuousOn_time_soft (T0 := T0) (f := f) (Φ := Φ) (χ := χ)
        hbase hframe hT0 hχ hd0 z z').mono hsub_uIcc
    have hAcont : ContinuousOn (fun r : ℝ => A r z z') (Set.uIcc a b) := by
      refine (hKcont.sub hEcont).congr ?_
      intro r _hr
      dsimp [K, A, E]
      have h := regularisedPulledBackKernel_eq_regRaw_add_regCentring
        (χ := χ) (f := f) (Φ := Φ) d r z z'
      linarith
    have hAint_r : IntervalIntegrable (fun r : ℝ => A r z z') volume a b :=
      hAcont.intervalIntegrable
    have hEint_r : IntervalIntegrable (fun r : ℝ => E r z z') volume a b :=
      hEcont.intervalIntegrable
    rw [← intervalIntegral.integral_add hAint_r hEint_r]
    refine intervalIntegral.integral_congr fun r _hr => ?_
    exact regularisedPulledBackKernel_eq_regRaw_add_regCentring (χ := χ) (f := f) (Φ := Φ) d r z z'
  -- combine the two kernels
  have hcomb := kernelHSNormSq_add_le (μ := μ)
    (P := timeIntegratedKernel A a b) (Q := timeIntegratedKernel E a b)
    (by simpa [IsHilbertSchmidtKernel] using hAint)
    (by simpa [IsHilbertSchmidtKernel] using hEint)
  refine ⟨?_, ?_⟩
  · have hmem := hcomb.1
    rwa [hK_eq]
  · have hsq_le : kernelHSNormSq μ (timeIntegratedKernel K a b) ≤
        (Real.sqrt (kernelHSNormSq μ (timeIntegratedKernel A a b)) +
          Real.sqrt (kernelHSNormSq μ (timeIntegratedKernel E a b))) ^ 2 := by
      rw [hK_eq]
      exact hcomb.2
    have hsq_nonneg : 0 ≤ Real.sqrt (kernelHSNormSq μ (timeIntegratedKernel A a b)) +
        Real.sqrt (kernelHSNormSq μ (timeIntegratedKernel E a b)) := by positivity
    have hnorm_le : kernelHSNorm μ (timeIntegratedKernel K a b) ≤
        Real.sqrt (kernelHSNormSq μ (timeIntegratedKernel A a b)) +
          Real.sqrt (kernelHSNormSq μ (timeIntegratedKernel E a b)) := by
      dsimp [kernelHSNorm]
      calc Real.sqrt (kernelHSNormSq μ (timeIntegratedKernel K a b))
          ≤ Real.sqrt ((Real.sqrt (kernelHSNormSq μ (timeIntegratedKernel A a b)) +
              Real.sqrt (kernelHSNormSq μ (timeIntegratedKernel E a b))) ^ 2) :=
            Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt (kernelHSNormSq μ (timeIntegratedKernel A a b)) +
              Real.sqrt (kernelHSNormSq μ (timeIntegratedKernel E a b)) :=
            Real.sqrt_sq hsq_nonneg
    have hA_sqrt : Real.sqrt (kernelHSNormSq μ (timeIntegratedKernel A a b)) ≤
        Real.sqrt (K0 * (2 * (b - a) *
          Real.log ((d + (b - a)) / d))) :=
      Real.sqrt_le_sqrt hAboundSq
    have hbma0 : 0 ≤ b - a := sub_nonneg.mpr hab
    have hBC0 : 0 ≤ B * CE := mul_nonneg hB0 hCE0
    have hE_sqrt : Real.sqrt (kernelHSNormSq μ (timeIntegratedKernel E a b)) ≤
        B * CE * (b - a) := by
      calc Real.sqrt (kernelHSNormSq μ (timeIntegratedKernel E a b))
          ≤ Real.sqrt ((B * CE) ^ 2 * (b - a) ^ 2) := Real.sqrt_le_sqrt hEboundSq
        _ = B * CE * (b - a) := by
            have hEq : (B * CE) ^ 2 * (b - a) ^ 2 = (B * CE * (b - a)) ^ 2 := by ring
            rw [hEq, Real.sqrt_sq (mul_nonneg hBC0 hbma0)]
    exact hnorm_le.trans (add_le_add hA_sqrt hE_sqrt)

/-! ## Short-interval operator Hilbert–Schmidt bound -/

set_option maxHeartbeats 790000 in
lemma regPulled_timeIntegrated_hs_bound_short
    {σ : ℝ} (hbase : SoftProfileCoulomb T0 f) (hframe : SoftVlasovFrameFields T0 f Φ)
    (hT0 : 0 < T0) (hχ : SmoothCutoff χ) (hσ0 : 0 < σ) {N : ℕ} (hN : 1 < N)
    (L : ℝ) (hL0 : 0 ≤ L)
    (hTaylor : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      L * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖)
    {K0 : ℝ} (hK00 : 0 ≤ K0)
    (hCross : ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0, r ≠ r' →
      L * |r - r'| ^ 2 ≤ 1 →
      ∫ p : Phase × Phase, |regRawPulledBackKernel χ (softCutoffScale σ N) f Φ r p.1 p.2 *
          regRawPulledBackKernel χ (softCutoffScale σ N) f Φ r' p.1 p.2|
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) ≤
        K0 / (softCutoffScale σ N + |r - r'|))
    {B CE : ℝ} (hB0 : 0 ≤ B) (hCE0 : 0 ≤ CE)
    (hBscore : ∀ r ∈ softTimeInterval T0, ∀ z : Phase,
      ‖velocityScore f r z‖ ≤ B)
    (hEbound : ∀ r ∈ softTimeInterval T0, ∀ x : Pos,
      ‖regularisedRieszField 2 χ (softCutoffScale σ N) f r x‖ ≤ CE)
    (Td : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)))
    (hTdRep : ∀ r ∈ softTimeInterval T0,
      RepresentsIntegralOperator
        (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ r) (Td r))
    {a b : ℝ} (ha0 : 0 ≤ a) (hbT : b ≤ T0) (hab : a ≤ b)
    (hshort : L * (b - a) ^ 2 ≤ 1) :
    ∃ h : IsHilbertSchmidt (∫ r in a..b, Td r),
      hsNorm (∫ r in a..b, Td r) h ≤
        Real.sqrt (K0 * (2 * (b - a) *
            Real.log ((softCutoffScale σ N + (b - a)) / softCutoffScale σ N))) +
          B * CE * (b - a) := by
  let μ : Measure Phase := vlasovMeasure f 0
  haveI hμprob : IsProbabilityMeasure μ :=
    svb_soft_isProbabilityMeasure_vlasovMeasure_zero hbase hT0.le
  set d := softCutoffScale σ N with hddef
  have hd0 : 0 < d := softCutoffScale_pos (by omega)
  set K : ℝ → Phase → Phase → ℝ := fun r =>
    regularisedPulledBackKernel 2 χ d f Φ r with hKdef
  have hKbound := regPulled_timeIntegrated_kernelHSNorm_le_short
    (T0 := T0) (f := f) (Φ := Φ) (χ := χ)
    hbase hframe hT0 hχ hσ0 hN L hL0 hTaylor hK00 hCross hB0 hCE0 hBscore hEbound
    ha0 hbT hab hshort
  obtain ⟨hKint, hKnorm⟩ := hKbound
  -- the pointwise integrated kernel is Hilbert–Schmidt for μ
  -- the iterated integral over time is a Schur operator
  set S : Set ℝ := Set.uIoc a b with hSdef
  have hSmeas : MeasurableSet S := measurableSet_uIoc
  have hvolfin : volume S ≠ ⊤ := by
    rw [hSdef, Set.uIoc_of_le hab, Real.volume_Ioc]
    simp
  haveI hSfin : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hvolfin
  have hIcc_sub : Set.Icc a b ⊆ softTimeInterval T0 := by
    intro r hr
    exact ⟨le_trans ha0 hr.1, le_trans hr.2 hbT⟩
  have hTcont : ContinuousOn Td (Set.Icc a b) := by
    have hc := m14_regTR_continuousOn (T0 := T0) (f := f) (Φ := Φ) (χ := χ)
      hbase hframe hT0 hχ hd0 hTdRep
    exact hc.mono hIcc_sub
  have hrepIcc : ∀ r ∈ Set.Icc a b,
      RepresentsIntegralOperator (K r) (Td r) :=
    fun r hr => hTdRep r (hIcc_sub hr)
  have hschur : ∀ r ∈ Set.Icc a b, IsSchurKernel μ (K r) := by
    intro r hr
    simpa [K] using soft_regPulled_isSchurKernel (T0 := T0) (f := f) (Φ := Φ) (χ := χ)
      hbase hframe hT0 hχ hd0 (hIcc_sub hr)
  -- joint integrability for the operator representation
  have hjoint : ∀ f' g' : Lp ℝ 2 μ,
      Integrable (fun q : ℝ × (Phase × Phase) =>
        K q.1 q.2.1 q.2.2 * (f' : Phase → ℝ) q.2.2 * (g' : Phase → ℝ) q.2.1)
        ((volume.restrict (Set.uIoc a b)).prod (μ.prod μ)) := by
    intro f' g'
    -- measurability of the time–phase integrand
    have hKmeas : AEStronglyMeasurable
        (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2)
        ((volume.restrict S).prod (μ.prod μ)) := by
      refine aeStronglyMeasurable_soft_interval_prod (T0 := T0) (ρ := μ.prod μ) ?_ ha0 hbT hab
      simpa [K, d] using regPulled_continuousOn_joint hbase hframe hT0 hχ hd0
    have hf_p : AEStronglyMeasurable (fun p : Phase × Phase => (f' : Phase → ℝ) p.2)
        (μ.prod μ) := (Lp.aestronglyMeasurable f').comp_snd
    have hg_p : AEStronglyMeasurable (fun p : Phase × Phase => (g' : Phase → ℝ) p.1)
        (μ.prod μ) := (Lp.aestronglyMeasurable g').comp_fst
    have hf_lift : AEStronglyMeasurable
        (fun q : ℝ × (Phase × Phase) => (f' : Phase → ℝ) q.2.2)
        ((volume.restrict S).prod (μ.prod μ)) :=
      hf_p.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := volume.restrict S) (ν := μ.prod μ))
    have hg_lift : AEStronglyMeasurable
        (fun q : ℝ × (Phase × Phase) => (g' : Phase → ℝ) q.2.1)
        ((volume.restrict S).prod (μ.prod μ)) :=
      hg_p.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := volume.restrict S) (ν := μ.prod μ))
    have hFmeas : AEStronglyMeasurable
        (fun q : ℝ × (Phase × Phase) =>
          K q.1 q.2.1 q.2.2 * (f' : Phase → ℝ) q.2.2 * (g' : Phase → ℝ) q.2.1)
        ((volume.restrict S).prod (μ.prod μ)) :=
      (hKmeas.mul hf_lift).mul hg_lift
    -- integrable spatial majorant
    let CK : ℝ := B * d ^ (-2 : ℝ) + B * CE
    have hCK0 : 0 ≤ CK := by
      dsimp [CK]
      positivity
    have hf_int : Integrable (fun z : Phase => |(f' : Phase → ℝ) z|) μ :=
      ((Lp.memLp f').integrable one_le_two).abs
    have hg_int : Integrable (fun z : Phase => |(g' : Phase → ℝ) z|) μ :=
      ((Lp.memLp g').integrable one_le_two).abs
    have hfg_int : Integrable
        (fun p : Phase × Phase => |(g' : Phase → ℝ) p.1| * |(f' : Phase → ℝ) p.2|)
        (μ.prod μ) :=
      hg_int.mul_prod hf_int
    have hg0_int : Integrable
        (fun p : Phase × Phase => CK * (|(g' : Phase → ℝ) p.1| * |(f' : Phase → ℝ) p.2|))
        (μ.prod μ) :=
      hfg_int.const_mul CK
    have hpoint : ∀ r ∈ Set.uIoc a b, ∀ p : Phase × Phase,
        |K r p.1 p.2 * (f' : Phase → ℝ) p.2 * (g' : Phase → ℝ) p.1| ≤
          CK * (|(g' : Phase → ℝ) p.1| * |(f' : Phase → ℝ) p.2|) := by
      intro r hr p
      have hrT : r ∈ softTimeInterval T0 :=
        uIoc_subset_softTimeInterval ha0 hbT hab hr
      have hA := abs_regRaw_le_inv_sq (f := f) (Φ := Φ) hχ hd0 hB0
        (fun z => hBscore r hrT (Φ r 0 z)) p.1 p.2
      have hE := abs_regCentring_le (χ := χ) (R := d) (f := f) (Φ := Φ) (t := r)
        (B := B) (CE := CE) hB0 hCE0
        (fun z => hBscore r hrT (Φ r 0 z)) (fun x => hEbound r hrT x) p.1 p.2
      have hK : |K r p.1 p.2| ≤ CK := by
        dsimp [K, CK]
        have h := regularisedPulledBackKernel_eq_regRaw_add_regCentring
          (χ := χ) (f := f) (Φ := Φ) d r p.1 p.2
        calc |regularisedPulledBackKernel 2 χ d f Φ r p.1 p.2|
            = |regRawPulledBackKernel χ d f Φ r p.1 p.2 +
                regCentringPulledBackKernel χ d f Φ r p.1 p.2| := by rw [h]
          _ ≤ |regRawPulledBackKernel χ d f Φ r p.1 p.2| +
                |regCentringPulledBackKernel χ d f Φ r p.1 p.2| := abs_add_le _ _
          _ ≤ B * d ^ (-2 : ℝ) + B * CE := add_le_add hA hE
      rw [abs_mul, abs_mul]
      have hBC0 : 0 ≤ B * CE := mul_nonneg hB0 hCE0
      calc |K r p.1 p.2| * |(f' : Phase → ℝ) p.2| * |(g' : Phase → ℝ) p.1|
          = |K r p.1 p.2| * (|(g' : Phase → ℝ) p.1| * |(f' : Phase → ℝ) p.2|) := by ring
        _ ≤ CK * (|(g' : Phase → ℝ) p.1| * |(f' : Phase → ℝ) p.2|) :=
            mul_le_mul_of_nonneg_right hK (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    exact integrable_timeRestrict_prod_of_bound
      (ν := μ.prod μ)
      (F := fun q : ℝ × (Phase × Phase) =>
        K q.1 q.2.1 q.2.2 * (f' : Phase → ℝ) q.2.2 * (g' : Phase → ℝ) q.2.1)
      hSmeas hFmeas hg0_int hpoint
  have hRep : RepresentsIntegralOperator
      (timeIntegratedKernel K a b) (∫ r in a..b, Td r) :=
    representsIntegralOperator_intervalIntegral_of_schur
      (μ := μ) (K := K) (T := Td) hab hTcont hrepIcc hschur hjoint hKint
  have hHS : IsHilbertSchmidt (∫ r in a..b, Td r) :=
    isHilbertSchmidt_of_representsIntegralOperator_proof hKint hRep
  refine ⟨hHS, ?_⟩
  exact (hsNorm_le_kernelHSNorm_of_representsIntegralOperator hKint hRep hHS).trans hKnorm

end RieszChaos.ProofsB
