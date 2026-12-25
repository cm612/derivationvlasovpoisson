module

public import RieszChaos.ProofsB.M3DiscardedCore
public import RieszChaos.ProofsB.M3SoftCentring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option maxHeartbeats 790000

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

lemma integrable_full_rieszKernel_cutoff_diff {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {a : ℝ} (ha : 0 < a) :
    Integrable (fun h : Pos => ‖rieszKernel 2 h - regularisedKernel 2 χ a h‖)
      (volume : Measure Pos) := by
  have hbase := integrable_rieszKernel_two_ball_indicator (2 * a)
  refine hbase.mono' ?_ (Filter.Eventually.of_forall fun h => ?_)
  · have h1 : Measurable (rieszKernel 2) := RieszChaos.Proofs.pr_rieszKernel_measurable 2
    have h2 : Continuous (regularisedKernel 2 χ a) := continuous_regularisedKernel_two hχ ha
    exact (h1.sub h2.measurable).norm.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_norm]
    rw [norm_sub_rev]
    exact norm_regularisedKernel_two_sub_le hχ ha h

lemma full_rieszKernel_cutoff_diff_neg_norm {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {a : ℝ} (ha : 0 ≤ a) (x : Pos) :
    ‖rieszKernel 2 (-x) - regularisedKernel 2 χ a (-x)‖ =
      ‖rieszKernel 2 x - regularisedKernel 2 χ a x‖ := by
  have hK : rieszKernel 2 (-x) = -rieszKernel 2 x := by
    rw [rieszKernel_neg]
  have hKa : regularisedKernel 2 χ a (-x) = -regularisedKernel 2 χ a x :=
    regularisedKernel_neg hχ ha x
  rw [hK, hKa]
  have : -rieszKernel 2 x - -regularisedKernel 2 χ a x =
      -(rieszKernel 2 x - regularisedKernel 2 χ a x) := by abel
  rw [this, norm_neg]

/-- `L¹` bound in the phase variable against `f_s` for `K - K^a`. -/
lemma lintegral_full_rieszKernel_cutoff_diff_mu_left {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {s a Cρ : ℝ} (hs : s ∈ softTimeInterval T0) (ha : 0 < a)
    (hCρ0 : 0 ≤ Cρ) (hρb : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ)
    (hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1)
    (x0 : Pos) :
    (∫⁻ z : Phase, ENNReal.ofReal
        ‖rieszKernel 2 (x0 - position z) - regularisedKernel 2 χ a (x0 - position z)‖
        ∂(vlasovMeasure f s)) ≤ ENNReal.ofReal (Cρ * tailBallR a) := by
  have hmeas_pos : Measurable (fun x : Pos => ENNReal.ofReal
      ‖rieszKernel 2 (x0 - x) - regularisedKernel 2 χ a (x0 - x)‖) := by
    have h1 : Measurable (fun x : Pos => rieszKernel 2 (x0 - x)) :=
      (RieszChaos.Proofs.pr_rieszKernel_measurable 2).comp (measurable_const.sub measurable_id)
    have h2 : Continuous (fun x : Pos => regularisedKernel 2 χ a (x0 - x)) :=
      (continuous_regularisedKernel_two hχ ha).comp (continuous_const.sub continuous_id)
    exact ENNReal.measurable_ofReal.comp (h1.sub h2.measurable).norm
  have hmeas : Measurable (fun z : Phase => ENNReal.ofReal
      ‖rieszKernel 2 (x0 - position z) - regularisedKernel 2 χ a (x0 - position z)‖) :=
    hmeas_pos.comp (measurable_fst : Measurable fun z : Phase => position z)
  rw [lintegral_vlasovMeasure_eq hf hs hmeas]
  simp only [position]
  rw [lintegral_density_mul_position hf hs hmeas_pos]
  calc (∫⁻ x : Pos, ENNReal.ofReal (spatialDensity f s x) *
        ENNReal.ofReal ‖rieszKernel 2 (x0 - x) -
          regularisedKernel 2 χ a (x0 - x)‖ ∂(volume : Measure Pos))
      ≤ ∫⁻ x : Pos, ENNReal.ofReal Cρ *
          ENNReal.ofReal ‖rieszKernel 2 (x0 - x) -
            regularisedKernel 2 χ a (x0 - x)‖ ∂(volume : Measure Pos) := by
        refine lintegral_mono (μ := (volume : Measure Pos)) fun x => ?_
        have hb : ENNReal.ofReal (spatialDensity f s x) ≤ ENNReal.ofReal Cρ :=
          ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hρb x))
        exact mul_le_mul_of_nonneg_right hb zero_le
    _ = ENNReal.ofReal Cρ * ∫⁻ x : Pos,
          ENNReal.ofReal ‖rieszKernel 2 (x0 - x) -
            regularisedKernel 2 χ a (x0 - x)‖ ∂(volume : Measure Pos) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal Cρ * ∫⁻ h : Pos,
          ENNReal.ofReal ‖rieszKernel 2 h -
            regularisedKernel 2 χ a h‖ ∂(volume : Measure Pos) := by
        rw [lintegral_sub_left_eq_self (μ := (volume : Measure Pos))
          (fun h : Pos => ENNReal.ofReal ‖rieszKernel 2 h -
            regularisedKernel 2 χ a h‖) x0]
    _ ≤ ENNReal.ofReal Cρ * ENNReal.ofReal (tailBallR a) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        have hbase := integrable_rieszKernel_two_ball_indicator (2 * a)
        have hstep1 : (∫⁻ h : Pos, ENNReal.ofReal
              ‖rieszKernel 2 h - regularisedKernel 2 χ a h‖ ∂(volume : Measure Pos))
            ≤ ∫⁻ h : Pos, ENNReal.ofReal
                (Set.indicator (Metric.ball (0 : Pos) (2 * a)) (fun y => ‖rieszKernel 2 y‖) h)
                ∂(volume : Measure Pos) := by
          refine lintegral_mono (μ := (volume : Measure Pos)) fun h => ?_
          refine ENNReal.ofReal_le_ofReal ?_
          rw [norm_sub_rev]
          exact norm_regularisedKernel_two_sub_le hχ ha h
        have hnonneg : ∀ h : Pos, 0 ≤ Set.indicator (Metric.ball (0 : Pos) (2 * a))
            (fun y => ‖rieszKernel 2 y‖) h := by
          intro h
          by_cases hmem : h ∈ Metric.ball (0 : Pos) (2 * a)
          · rw [Set.indicator_of_mem hmem]; exact norm_nonneg _
          · rw [Set.indicator_of_notMem hmem]
        have hstep2 : (∫⁻ h : Pos, ENNReal.ofReal
                (Set.indicator (Metric.ball (0 : Pos) (2 * a)) (fun y => ‖rieszKernel 2 y‖) h)
                ∂(volume : Measure Pos)) =
            ENNReal.ofReal (∫ h : Pos,
                Set.indicator (Metric.ball (0 : Pos) (2 * a)) (fun y => ‖rieszKernel 2 y‖) h
                ∂(volume : Measure Pos)) := by
          rw [ofReal_integral_eq_lintegral_ofReal hbase
            (Filter.Eventually.of_forall hnonneg)]
        have hstep3 : (∫ h : Pos,
              Set.indicator (Metric.ball (0 : Pos) (2 * a)) (fun y => ‖rieszKernel 2 y‖) h
              ∂(volume : Measure Pos)) = tailBallR a := by
          unfold tailBallR
          exact integral_indicator Metric.isOpen_ball.measurableSet
        rw [hstep2, hstep3] at hstep1
        exact hstep1
    _ = ENNReal.ofReal (Cρ * tailBallR a) := by
        rw [← ENNReal.ofReal_mul hCρ0]

lemma lintegral_full_rieszKernel_cutoff_diff_mu_right {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {s a Cρ : ℝ} (hs : s ∈ softTimeInterval T0) (ha : 0 < a)
    (hCρ0 : 0 ≤ Cρ) (hρb : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ)
    (hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1)
    (x0 : Pos) :
    (∫⁻ z : Phase, ENNReal.ofReal
        ‖rieszKernel 2 (position z - x0) - regularisedKernel 2 χ a (position z - x0)‖
        ∂(vlasovMeasure f s)) ≤ ENNReal.ofReal (Cρ * tailBallR a) := by
  have heq : (fun z : Phase => ENNReal.ofReal
      ‖rieszKernel 2 (position z - x0) - regularisedKernel 2 χ a (position z - x0)‖) =
      (fun z : Phase => ENNReal.ofReal
        ‖rieszKernel 2 (x0 - position z) - regularisedKernel 2 χ a (x0 - position z)‖) := by
    funext z
    have h := full_rieszKernel_cutoff_diff_neg_norm hχ ha.le (position z - x0)
    have h1 : -(position z - x0) = x0 - position z := by abel
    rw [h1] at h
    exact congrArg ENNReal.ofReal h.symm
  rw [heq]
  exact lintegral_full_rieszKernel_cutoff_diff_mu_left hf hχ hs ha hCρ0 hρb hρint x0

lemma integrable_of_lintegral_ofReal_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (hm : Measurable g) {C : ℝ} (hC0 : 0 ≤ C)
    (h : ∫⁻ x, ENNReal.ofReal |g x| ∂μ ≤ ENNReal.ofReal C) : Integrable g μ := by
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  show ∫⁻ x, ‖g x‖ₑ ∂μ < ⊤
  have heq : (fun x => ‖g x‖ₑ) = fun x => ENNReal.ofReal |g x| := by
    funext x; rw [Real.eNorm_eq_ofReal_abs]
  rw [heq]
  exact lt_of_le_of_lt h ENNReal.ofReal_lt_top


/-- Pointwise bound of `Qdisc = T - T^a` by the cutoff kernel difference. -/
lemma abs_linearisedKernel_full_cutoff_diff_le {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {s a Cρ Bψ : ℝ} (hs : s ∈ softTimeInterval T0) (ha : 0 < a)
    (hCρ0 : 0 ≤ Cρ) (hρb : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ)
    (hBψ0 : 0 ≤ Bψ) (hψb : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ)
    (u v : Phase) :
    |linearisedKernel 2 f s u v - regularisedLinearisedKernel 2 χ a f s u v| ≤
      Bψ * (‖rieszKernel 2 (position u - position v) -
          regularisedKernel 2 χ a (position u - position v)‖ +
        Cρ * tailBallR a) :=
  abs_linearisedKernel_sub_le hχ hf hs ha hCρ0 hρb hBψ0 hψb u v

/-- Column `L¹` bound against `f_s dz` for `Qdisc` (the first variable `u` is
integrated with the second variable `v` fixed). -/
lemma lintegral_linearisedKernel_full_cutoff_diff_col_le {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {s a Cρ Bψ : ℝ} (hs : s ∈ softTimeInterval T0) (ha : 0 < a)
    (hCρ0 : 0 ≤ Cρ) (hρb : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ)
    (hBψ0 : 0 ≤ Bψ) (hψb : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ)
    (hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1)
    (v : Phase) :
    (∫⁻ u : Phase, ENNReal.ofReal
        |linearisedKernel 2 f s u v - regularisedLinearisedKernel 2 χ a f s u v|
        ∂(vlasovMeasure f s)) ≤ ENNReal.ofReal (2 * (Bψ * (Cρ * tailBallR a))) := by
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure hf hT0 hΦ hs
  let c : ℝ := Cρ * tailBallR a
  have hc0 : 0 ≤ c := mul_nonneg hCρ0 (tailBallR_nonneg a)
  have hpt : ∀ u : Phase, ENNReal.ofReal
        |linearisedKernel 2 f s u v - regularisedLinearisedKernel 2 χ a f s u v| ≤
      ENNReal.ofReal Bψ * (ENNReal.ofReal
          ‖rieszKernel 2 (position u - position v) -
            regularisedKernel 2 χ a (position u - position v)‖ + ENNReal.ofReal c) := by
    intro u
    have h := abs_linearisedKernel_full_cutoff_diff_le hf hχ hs ha hCρ0 hρb hBψ0 hψb u v
    calc ENNReal.ofReal |linearisedKernel 2 f s u v -
          regularisedLinearisedKernel 2 χ a f s u v|
        ≤ ENNReal.ofReal (Bψ * (‖rieszKernel 2 (position u - position v) -
              regularisedKernel 2 χ a (position u - position v)‖ + c)) :=
          ENNReal.ofReal_le_ofReal h
      _ = ENNReal.ofReal Bψ * ENNReal.ofReal
            (‖rieszKernel 2 (position u - position v) -
              regularisedKernel 2 χ a (position u - position v)‖ + c) := by
          rw [ENNReal.ofReal_mul hBψ0]
      _ = ENNReal.ofReal Bψ * (ENNReal.ofReal
            ‖rieszKernel 2 (position u - position v) -
              regularisedKernel 2 χ a (position u - position v)‖ + ENNReal.ofReal c) := by
          rw [ENNReal.ofReal_add (norm_nonneg _) hc0]
  have hmeasK : Measurable (fun u : Phase => ENNReal.ofReal
      ‖rieszKernel 2 (position u - position v) -
        regularisedKernel 2 χ a (position u - position v)‖) := by
    have h1 : Measurable (fun z : Phase => rieszKernel 2 (position z - position v)) :=
      (RieszChaos.Proofs.pr_rieszKernel_measurable 2).comp
        ((measurable_fst : Measurable fun z : Phase => position z).sub measurable_const)
    have h2 : Continuous (fun z : Phase => regularisedKernel 2 χ a (position z - position v)) :=
      (continuous_regularisedKernel_two hχ ha).comp
        ((continuous_fst : Continuous fun z : Phase => position z).sub continuous_const)
    exact ENNReal.measurable_ofReal.comp (h1.sub h2.measurable).norm
  have hle := lintegral_mono (μ := vlasovMeasure f s) hpt
  have hsplit : (∫⁻ u : Phase, ENNReal.ofReal Bψ *
      (ENNReal.ofReal ‖rieszKernel 2 (position u - position v) -
          regularisedKernel 2 χ a (position u - position v)‖ + ENNReal.ofReal c)
      ∂(vlasovMeasure f s)) =
      ENNReal.ofReal Bψ *
        ((∫⁻ u : Phase, ENNReal.ofReal
            ‖rieszKernel 2 (position u - position v) -
              regularisedKernel 2 χ a (position u - position v)‖
            ∂(vlasovMeasure f s)) + ENNReal.ofReal c) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    rw [lintegral_add_left hmeasK (fun _ => ENNReal.ofReal c)]
    rw [lintegral_const, measure_univ, mul_one]
  have hKbound := lintegral_full_rieszKernel_cutoff_diff_mu_right hf hχ hs ha hCρ0 hρb hρint
    (position v)
  have hsum : (∫⁻ u : Phase, ENNReal.ofReal Bψ *
      (ENNReal.ofReal ‖rieszKernel 2 (position u - position v) -
          regularisedKernel 2 χ a (position u - position v)‖ + ENNReal.ofReal c)
      ∂(vlasovMeasure f s)) ≤ ENNReal.ofReal (2 * (Bψ * c)) := by
    rw [hsplit]
    have hinner : (∫⁻ u : Phase, ENNReal.ofReal
          ‖rieszKernel 2 (position u - position v) -
            regularisedKernel 2 χ a (position u - position v)‖
          ∂(vlasovMeasure f s)) + ENNReal.ofReal c ≤
        ENNReal.ofReal c + ENNReal.ofReal c :=
      add_le_add hKbound le_rfl
    refine (mul_le_mul_of_nonneg_left hinner zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_add hc0 hc0, ← ENNReal.ofReal_mul hBψ0]
    congr 1
    ring
  exact hle.trans hsum

/-- Every discarded quadratic kernel has the integrability required for the
linearity identity `exactCoulombBackwardErrorDisc_eq_decomposition`, because
`Qdisc` has a `C/d`-bounded column integral and `Pkernel` is bounded. -/
lemma exactCoulomb_quadraticIntegrableOn_discarded {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    {N : ℕ} (hN : 1 ≤ N) {s t : ℝ} (hs : s ∈ softTimeInterval T0)
    (ht : t ∈ softTimeInterval T0) (z z' : Phase) :
    ExactCoulombQuadraticIntegrableOn D N s t z z'
      (exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s) := by
  have hσ0 : 0 < σ := D.base.hσ0
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hNpos : 0 < N := by omega
  have ha : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  have hd : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  obtain ⟨Cp, hCp0, hCp⟩ := D.ops.Pkernel_bounded
  obtain ⟨Bψ, hBψ0, hψb⟩ := hf.score_boundedLipschitz.bounded
  obtain ⟨Cρ, hCρ0, hρb⟩ := soft_exists_spatialDensity_bound hf
  have hρs : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ := fun x => hρb s hs x
  have hψs : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ := fun z => hψb s hs z
  have hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1 :=
    soft_spatialDensity_integral_eq_one hf hT0 D.frame hs
  -- integrability of `Qdisc` in its first variable against `μ_s`
  have hQcol : Integrable (fun w : Phase =>
      exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z') (vlasovMeasure f s) := by
    have hlint := lintegral_linearisedKernel_full_cutoff_diff_col_le hf hT0 D.frame hχ
      hs ha hCρ0 hρs hBψ0 hψs hρint z'
    have hmeas : Measurable (fun w : Phase =>
        exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z') := by
      have h1 := measurable_linearisedKernel_soft hf hs
      have h2 := measurable_regularisedLinearisedKernel_soft hχ hf hs ha.le
      have hsub : Measurable (fun p : Phase × Phase =>
          linearisedKernel 2 f s p.1 p.2 -
            regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s p.1 p.2) :=
        h1.sub h2
      simpa [Function.comp_def, exactCoulombBackwardQDiscarded] using
        hsub.comp (measurable_id.prodMk measurable_const)
    exact integrable_of_lintegral_ofReal_le hmeas
      (mul_nonneg (by norm_num) (mul_nonneg hBψ0 (mul_nonneg hCρ0 (tailBallR_nonneg _)))) hlint
  have hQcol2 : Integrable (fun w : Phase =>
      exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z) (vlasovMeasure f s) := by
    have hlint := lintegral_linearisedKernel_full_cutoff_diff_col_le hf hT0 D.frame hχ
      hs ha hCρ0 hρs hBψ0 hψs hρint z
    have hmeas : Measurable (fun w : Phase =>
        exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s w z) := by
      have h1 := measurable_linearisedKernel_soft hf hs
      have h2 := measurable_regularisedLinearisedKernel_soft hχ hf hs ha.le
      have hsub : Measurable (fun p : Phase × Phase =>
          linearisedKernel 2 f s p.1 p.2 -
            regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s p.1 p.2) :=
        h1.sub h2
      simpa [Function.comp_def, exactCoulombBackwardQDiscarded] using
        hsub.comp (measurable_id.prodMk measurable_const)
    exact integrable_of_lintegral_ofReal_le hmeas
      (mul_nonneg (by norm_num) (mul_nonneg hBψ0 (mul_nonneg hCρ0 (tailBallR_nonneg _)))) hlint
  have hPbound : ∀ w : Phase,
      |D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s w)| ≤ Cp / softCutoffScale σ N := by
    intro w
    have h := hCp N hN s hs t ht (D.Φ 0 s z) (D.Φ 0 s w)
    simpa [div_eq_mul_inv] using h
  have hPbound2 : ∀ w : Phase,
      |D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s z')| ≤ Cp / softCutoffScale σ N := by
    intro w
    have h := hCp N hN s hs t ht (D.Φ 0 s w) (D.Φ 0 s z')
    simpa [div_eq_mul_inv] using h
  have hΦm : Measurable (fun w : Phase => D.Φ 0 s w) :=
    (D.frame.pushes_measure_backward s hs).measurable
  have hPmeas : AEStronglyMeasurable (fun w : Phase =>
      D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s w)) (vlasovMeasure f s) := by
    have hPpair : Measurable (Function.uncurry (D.ops.Pkernel N s t)) :=
      measurable_Pkernel_operator D.ops N hs ht
    have hpairm : Measurable (fun w : Phase =>
        (D.Φ 0 s z, D.Φ 0 s w)) :=
      (measurable_const : Measurable fun _ : Phase => D.Φ 0 s z).prodMk (hΦm.comp measurable_id)
    exact (hPpair.comp hpairm).aestronglyMeasurable
  have hPmeas2 : AEStronglyMeasurable (fun w : Phase =>
      D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s z')) (vlasovMeasure f s) := by
    have hPpair : Measurable (Function.uncurry (D.ops.Pkernel N s t)) :=
      measurable_Pkernel_operator D.ops N hs ht
    have hpairm : Measurable (fun w : Phase =>
        (D.Φ 0 s w, D.Φ 0 s z')) :=
      (hΦm.comp measurable_id).prodMk
        (measurable_const : Measurable fun _ : Phase => D.Φ 0 s z')
    exact (hPpair.comp hpairm).aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · have hInt := hQcol.bdd_mul hPmeas (c := Cp / softCutoffScale σ N)
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs]
        exact hPbound w)
    simpa [mul_comm] using hInt
  · have hInt := hQcol2.bdd_mul hPmeas2 (c := Cp / softCutoffScale σ N)
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs]
        exact hPbound2 w)
    exact hInt.congr (Filter.Eventually.of_forall fun w => by ring)

lemma m3_frameFields {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (h : IsSoftVlasovFrameOn T0 f Φ) :
    SoftVlasovFrameFields T0 f Φ where
  identity := h.identity
  composition := h.composition
  contDiffOn := h.contDiffOn
  contDiffOn_backward := h.contDiffOn_backward
  deriv := h.deriv
  pushes_measure := h.pushes_measure
  pushes_measure_backward := h.pushes_measure_backward

/-- Crude uniform bound on a regularised linearised kernel under the soft
profile and frame assumptions. -/
lemma abs_regularisedLinearisedKernel_le {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {s R Cρ Bψ : ℝ}
    (hs : s ∈ softTimeInterval T0) (hR : 0 < R)
    (hCρ0 : 0 ≤ Cρ) (hρb : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ)
    (hBψ0 : 0 ≤ Bψ) (hψb : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ)
    (hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1)
    (u v : Phase) :
    |regularisedLinearisedKernel 2 χ R f s u v| ≤ Bψ * (2 * R ^ (-2 : ℝ)) := by
  let hΦf : SoftVlasovFrameFields T0 f Φ := m3_frameFields hΦ
  have hKb : ∀ y : Pos, ‖regularisedKernel 2 χ R y‖ ≤ R ^ (-2 : ℝ) :=
    fun y => norm_regularisedKernel_le hχ hR.le y
  have hEb : ‖∫ y : Pos, spatialDensity f s y • regularisedKernel 2 χ R (position u - y)‖ ≤
      R ^ (-2 : ℝ) :=
    ecm1_kernel_field_bound hf hΦf hT0 hs hKb (position u)
  have hforce : ‖regularisedForceKernel 2 χ R f s u v‖ ≤ 2 * R ^ (-2 : ℝ) := by
    unfold regularisedForceKernel regularisedRieszField
    refine (norm_sub_le _ _).trans ?_
    have hsum := add_le_add (hKb (position u - position v)) hEb
    simpa [two_mul] using hsum
  have hinner : regularisedLinearisedKernel 2 χ R f s u v =
      ⟪velocityScore f s u, regularisedForceKernel 2 χ R f s u v⟫_ℝ := rfl
  rw [hinner]
  have h := abs_real_inner_le_norm (velocityScore f s u) (regularisedForceKernel 2 χ R f s u v)
  calc |⟪velocityScore f s u, regularisedForceKernel 2 χ R f s u v⟫_ℝ|
      ≤ ‖velocityScore f s u‖ * ‖regularisedForceKernel 2 χ R f s u v‖ := h
    _ ≤ Bψ * (2 * R ^ (-2 : ℝ)) := by
        exact mul_le_mul (hψb u) hforce (norm_nonneg _) hBψ0

lemma exactCoulomb_quadraticIntegrableOn_truncated {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    {N : ℕ} (hN : 1 ≤ N) {s t : ℝ} (hs : s ∈ softTimeInterval T0)
    (ht : t ∈ softTimeInterval T0) (z z' : Phase) :
    ExactCoulombQuadraticIntegrableOn D N s t z z'
      (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s) := by
  have hσ0 : 0 < σ := D.base.hσ0
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hNpos : 0 < N := by omega
  have ha : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  have hd : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  have hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure hf hT0 D.frame hs
  obtain ⟨Cp, hCp0, hCp⟩ := D.ops.Pkernel_bounded
  obtain ⟨Bψ, hBψ0, hψb⟩ := hf.score_boundedLipschitz.bounded
  obtain ⟨Cρ, hCρ0, hρb⟩ := soft_exists_spatialDensity_bound hf
  have hρs : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ := fun x => hρb s hs x
  have hψs : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ := fun z => hψb s hs z
  have hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1 :=
    soft_spatialDensity_integral_eq_one hf hT0 D.frame hs
  have hQmeas : Measurable (fun w : Phase =>
      exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s w z') := by
    have h1 := measurable_regularisedLinearisedKernel_soft hχ hf hs ha.le
    have h2 := measurable_regularisedLinearisedKernel_soft hχ hf hs hd.le
    have hsub : Measurable (fun p : Phase × Phase =>
        regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s p.1 p.2 -
          regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s p.1 p.2) :=
      h1.sub h2
    simpa [Function.comp_def, exactCoulombBackwardQTruncated] using
      hsub.comp (measurable_id.prodMk measurable_const)
  have hQcol : Integrable (fun w : Phase =>
      exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s w z')
      (vlasovMeasure f s) := by
    let Cb : ℝ := Bψ * (2 * exactTruncationScale N ^ (-2 : ℝ)) +
      Bψ * (2 * softCutoffScale σ N ^ (-2 : ℝ))
    have hCb0 : 0 ≤ Cb := by
      have ha2 : 0 ≤ exactTruncationScale N ^ (-2 : ℝ) :=
        Real.rpow_nonneg (exactTruncationScale_nonneg N) _
      have hd2 : 0 ≤ softCutoffScale σ N ^ (-2 : ℝ) :=
        Real.rpow_nonneg (softCutoffScale_nonneg σ N) _
      positivity
    have hbd : ∀ w : Phase,
        ‖exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s w z'‖ ≤ Cb := by
      intro w
      have h1 := abs_regularisedLinearisedKernel_le hf hT0 D.frame hχ hs ha hCρ0 hρs hBψ0 hψs hρint w z'
      have h2 := abs_regularisedLinearisedKernel_le hf hT0 D.frame hχ hs hd hCρ0 hρs hBψ0 hψs hρint w z'
      have hsum : |regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s w z' -
            regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s w z'| ≤
          Bψ * (2 * exactTruncationScale N ^ (-2 : ℝ)) +
            Bψ * (2 * softCutoffScale σ N ^ (-2 : ℝ)) := by
        exact (abs_sub _ _).trans (add_le_add h1 h2)
      rw [Real.norm_eq_abs]
      exact hsum
    exact Integrable.of_bound hQmeas.aestronglyMeasurable Cb
      (Filter.Eventually.of_forall hbd)
  have hQcol2 : Integrable (fun w : Phase =>
      exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s w z)
      (vlasovMeasure f s) := by
    let Cb : ℝ := Bψ * (2 * exactTruncationScale N ^ (-2 : ℝ)) +
      Bψ * (2 * softCutoffScale σ N ^ (-2 : ℝ))
    have hCb0 : 0 ≤ Cb := by
      have ha2 : 0 ≤ exactTruncationScale N ^ (-2 : ℝ) :=
        Real.rpow_nonneg (exactTruncationScale_nonneg N) _
      have hd2 : 0 ≤ softCutoffScale σ N ^ (-2 : ℝ) :=
        Real.rpow_nonneg (softCutoffScale_nonneg σ N) _
      positivity
    have hQmeas2 : Measurable (fun w : Phase =>
        exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s w z) := by
      have h1 := measurable_regularisedLinearisedKernel_soft hχ hf hs ha.le
      have h2 := measurable_regularisedLinearisedKernel_soft hχ hf hs hd.le
      have hsub : Measurable (fun p : Phase × Phase =>
          regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s p.1 p.2 -
            regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s p.1 p.2) :=
        h1.sub h2
      simpa [Function.comp_def, exactCoulombBackwardQTruncated] using
        hsub.comp (measurable_id.prodMk measurable_const)
    have hbd : ∀ w : Phase,
        ‖exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s w z‖ ≤ Cb := by
      intro w
      have h1 := abs_regularisedLinearisedKernel_le hf hT0 D.frame hχ hs ha hCρ0 hρs hBψ0 hψs hρint w z
      have h2 := abs_regularisedLinearisedKernel_le hf hT0 D.frame hχ hs hd hCρ0 hρs hBψ0 hψs hρint w z
      have hsum : |regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s w z -
            regularisedLinearisedKernel 2 χ (softCutoffScale σ N) f s w z| ≤
          Bψ * (2 * exactTruncationScale N ^ (-2 : ℝ)) +
            Bψ * (2 * softCutoffScale σ N ^ (-2 : ℝ)) := by
        exact (abs_sub _ _).trans (add_le_add h1 h2)
      rw [Real.norm_eq_abs]
      exact hsum
    exact Integrable.of_bound hQmeas2.aestronglyMeasurable Cb
      (Filter.Eventually.of_forall hbd)
  have hΦm : Measurable (fun w : Phase => D.Φ 0 s w) :=
    (D.frame.pushes_measure_backward s hs).measurable
  have hPb : ∀ w : Phase,
      |D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s w)| ≤ Cp / softCutoffScale σ N := by
    intro w
    have h := hCp N hN s hs t ht (D.Φ 0 s z) (D.Φ 0 s w)
    simpa [div_eq_mul_inv] using h
  have hPb2 : ∀ w : Phase,
      |D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s z')| ≤ Cp / softCutoffScale σ N := by
    intro w
    have h := hCp N hN s hs t ht (D.Φ 0 s w) (D.Φ 0 s z')
    simpa [div_eq_mul_inv] using h
  have hPmeas : AEStronglyMeasurable (fun w : Phase =>
      D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s w)) (vlasovMeasure f s) := by
    have hPpair : Measurable (Function.uncurry (D.ops.Pkernel N s t)) :=
      measurable_Pkernel_operator D.ops N hs ht
    have hpairm : Measurable (fun w : Phase => (D.Φ 0 s z, D.Φ 0 s w)) :=
      (measurable_const : Measurable fun _ : Phase => D.Φ 0 s z).prodMk (hΦm.comp measurable_id)
    exact (hPpair.comp hpairm).aestronglyMeasurable
  have hPmeas2 : AEStronglyMeasurable (fun w : Phase =>
      D.ops.Pkernel N s t (D.Φ 0 s w) (D.Φ 0 s z')) (vlasovMeasure f s) := by
    have hPpair : Measurable (Function.uncurry (D.ops.Pkernel N s t)) :=
      measurable_Pkernel_operator D.ops N hs ht
    have hpairm : Measurable (fun w : Phase => (D.Φ 0 s w, D.Φ 0 s z')) :=
      (hΦm.comp measurable_id).prodMk
        (measurable_const : Measurable fun _ : Phase => D.Φ 0 s z')
    exact (hPpair.comp hpairm).aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · have hInt := hQcol.bdd_mul hPmeas (c := Cp / softCutoffScale σ N)
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs]
        exact hPb w)
    simpa [mul_comm] using hInt
  · have hInt := hQcol2.bdd_mul hPmeas2 (c := Cp / softCutoffScale σ N)
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs]
        exact hPb2 w)
    exact hInt.congr (Filter.Eventually.of_forall fun w => by ring)

lemma integrable_abs_prod_of_lintegral_le {μ : Measure Phase} [SFinite μ]
    {Q : Phase → Phase → ℝ}
    (hQm : Measurable (Function.uncurry Q)) {B : ℝ}
    (hQlin : (∫⁻ z : Phase, ∫⁻ z' : Phase, ENNReal.ofReal |Q z z'| ∂μ ∂μ) ≤
      ENNReal.ofReal B) :
    Integrable (fun p : Phase × Phase => |Q p.1 p.2|) (μ.prod μ) := by
  have hQmeas : Measurable (fun p : Phase × Phase => ENNReal.ofReal |Q p.1 p.2|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hQm)
  have hQprod : (∫⁻ p : Phase × Phase, ENNReal.ofReal |Q p.1 p.2| ∂(μ.prod μ)) ≤
      ENNReal.ofReal B := by
    rw [lintegral_prod _ hQmeas.aemeasurable]
    exact hQlin
  have hQabs_meas : Measurable (fun p : Phase × Phase => |Q p.1 p.2|) :=
    continuous_abs.measurable.comp hQm
  refine ⟨hQabs_meas.aestronglyMeasurable, ?_⟩
  show (∫⁻ p : Phase × Phase, ‖|Q p.1 p.2|‖ₑ ∂(μ.prod μ)) < ⊤
  have heq : (∫⁻ p : Phase × Phase, ‖|Q p.1 p.2|‖ₑ ∂(μ.prod μ)) =
      ∫⁻ p : Phase × Phase, ENNReal.ofReal |Q p.1 p.2| ∂(μ.prod μ) := by
    refine lintegral_congr fun p => ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_abs]
  rw [heq]
  exact lt_of_le_of_lt hQprod ENNReal.ofReal_lt_top

lemma integrable_mul_prod_of_bound_lintegral {μ : Measure Phase} [SFinite μ]
    {P Q : Phase → Phase → ℝ} {A B : ℝ} (hA0 : 0 ≤ A)
    (hPm : Measurable (Function.uncurry P)) (hQm : Measurable (Function.uncurry Q))
    (hP : ∀ z z', |P z z'| ≤ A)
    (hQlin : (∫⁻ z : Phase, ∫⁻ z' : Phase, ENNReal.ofReal |Q z z'| ∂μ ∂μ) ≤
      ENNReal.ofReal B) :
    Integrable (fun p : Phase × Phase => P p.1 p.2 * Q p.1 p.2) (μ.prod μ) := by
  have hQint := integrable_abs_prod_of_lintegral_le hQm hQlin
  have hPQmeas : Measurable (fun p : Phase × Phase => |P p.1 p.2 * Q p.1 p.2|) :=
    continuous_abs.measurable.comp (hPm.mul hQm)
  have hPQint : Integrable (fun p : Phase × Phase => |P p.1 p.2 * Q p.1 p.2|) (μ.prod μ) := by
    refine (hQint.const_mul A).mono' hPQmeas.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hP p.1 p.2) (abs_nonneg _)
  have hInt : Integrable (fun p : Phase × Phase => P p.1 p.2 * Q p.1 p.2) (μ.prod μ) := by
    have hmeas : AEStronglyMeasurable
        (fun p : Phase × Phase => P p.1 p.2 * Q p.1 p.2) (μ.prod μ) :=
      (hPm.mul hQm).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    have hfin : (∫⁻ p : Phase × Phase, ‖|P p.1 p.2 * Q p.1 p.2|‖ₑ ∂(μ.prod μ)) < ⊤ :=
      hPQint.2
    have heq : (fun p : Phase × Phase => ‖P p.1 p.2 * Q p.1 p.2‖ₑ) =
        fun p => ‖|P p.1 p.2 * Q p.1 p.2|‖ₑ := by
      funext p
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_abs]
    show (∫⁻ p : Phase × Phase, ‖P p.1 p.2 * Q p.1 p.2‖ₑ ∂(μ.prod μ)) < ⊤
    rw [heq]
    exact hfin
  exact hInt

/-- Linearity of `kernelPairing` in its second kernel. -/
lemma kernelPairing_sub_right {μ : Measure Phase} [SFinite μ]
    {P Q₁ Q₂ : Phase → Phase → ℝ}
    (h₁ : Integrable (fun p : Phase × Phase => P p.1 p.2 * Q₁ p.1 p.2) (μ.prod μ))
    (h₂ : Integrable (fun p : Phase × Phase => P p.1 p.2 * Q₂ p.1 p.2) (μ.prod μ)) :
    kernelPairing μ P (fun z z' => Q₁ z z' - Q₂ z z') =
      kernelPairing μ P Q₁ - kernelPairing μ P Q₂ := by
  unfold kernelPairing
  have hF1 : Integrable (fun z : Phase => ∫ z' : Phase, P z z' * Q₁ z z' ∂μ) μ :=
    h₁.integral_prod_left
  have hF2 : Integrable (fun z : Phase => ∫ z' : Phase, P z z' * Q₂ z z' ∂μ) μ :=
    h₂.integral_prod_left
  have hslice1 : ∀ᵐ z ∂μ, Integrable (fun z' : Phase => P z z' * Q₁ z z') μ :=
    h₁.prod_right_ae
  have hslice2 : ∀ᵐ z ∂μ, Integrable (fun z' : Phase => P z z' * Q₂ z z') μ :=
    h₂.prod_right_ae
  have hae : ∀ᵐ z ∂μ,
      (∫ z' : Phase, P z z' * (Q₁ z z' - Q₂ z z') ∂μ) =
        (∫ z' : Phase, P z z' * Q₁ z z' ∂μ) - (∫ z' : Phase, P z z' * Q₂ z z' ∂μ) := by
    filter_upwards [hslice1, hslice2] with z hz1 hz2
    have hfun : (fun z' : Phase => P z z' * (Q₁ z z' - Q₂ z z')) =
        fun z' => P z z' * Q₁ z z' - P z z' * Q₂ z z' := by
      funext z'; ring
    rw [hfun, integral_sub hz1 hz2]
  rw [integral_congr_ae hae, integral_sub hF1 hF2]

/-- **Pointwise decomposition of the discarded error** into transport,
pairing and discarded-quadratic terms, valid for every configuration. -/
theorem exactCoulombBackwardErrorDisc_eq_parts {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f)
    (T : ℝ) {N : ℕ} (hN : 1 ≤ N) {s t : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) (Z : Config N) :
    exactCoulombBackwardErrorDisc D T N s t Z =
      exactCoulombDiscTransportTerm D T N s t Z +
        exactCoulombDiscPairingTerm D N s t +
        exactCoulombDiscQuadraticTerm D N s t Z := by
  have hQuad : ∀ i j : Fin N, i < j →
      ExactCoulombQuadraticIntegrableOn D N s t (Z i) (Z j)
          (exactCoulombBackwardQDiscarded (χ := χ) (f := f) N s) ∧
        ExactCoulombQuadraticIntegrableOn D N s t (Z i) (Z j)
          (exactCoulombBackwardQTruncated (σ := σ) (χ := χ) (f := f) N s) :=
    fun i j _ => ⟨exactCoulomb_quadraticIntegrableOn_discarded D hN hs ht (Z i) (Z j),
      exactCoulomb_quadraticIntegrableOn_truncated D hN hs ht (Z i) (Z j)⟩
  have hσ0 : 0 < σ := D.base.hσ0
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hNpos : 0 < N := by omega
  have ha : 0 < exactTruncationScale N := exactTruncationScale_pos hNpos
  have hd : 0 < softCutoffScale σ N := softCutoffScale_pos hNpos
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    soft_isProbabilityMeasure_zero hf hT0
  obtain ⟨Cp, hCp0, hCp⟩ := D.ops.Pkernel_bounded
  obtain ⟨Bψ, hBψ0, hψb⟩ := hf.score_boundedLipschitz.bounded
  obtain ⟨Cρ, hCρ0, hρb⟩ := soft_exists_spatialDensity_bound hf
  have hρs : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ := fun x => hρb s hs x
  have hψs : ∀ z : Phase, ‖velocityScore f s z‖ ≤ Bψ := fun z => hψb s hs z
  have hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1 :=
    soft_spatialDensity_integral_eq_one hf hT0 D.frame hs
  let μ0 := vlasovMeasure f 0
  let P := D.ops.Pkernel N s t
  let Q₁ : Phase → Phase → ℝ := fun z z' =>
    pulledBackKernel 2 f D.Φ s z z' -
      regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s z z'
  let Q₂ : Phase → Phase → ℝ := fun z z' =>
    regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s z z'
  have hPm : Measurable (Function.uncurry P) := measurable_Pkernel_operator D.ops N hs ht
  have hPb : ∀ z z', |P z z'| ≤ Cp / softCutoffScale σ N := by
    intro z z'
    have h := hCp N hN s hs t ht z z'
    simpa [div_eq_mul_inv] using h
  have hQ₁m : Measurable (Function.uncurry Q₁) :=
    measurable_pulledBackKernel_diff_soft hχ hf D.frame hs ha.le
  have hQ₁lin : (∫⁻ z : Phase, ∫⁻ z' : Phase, ENNReal.ofReal |Q₁ z z'| ∂μ0 ∂μ0) ≤
      ENNReal.ofReal (2 * (Bψ * (Cρ * tailBallR (exactTruncationScale N)))) := by
    have h := lintegral_pulledBackKernel_diff_le hχ hf hT0 D.frame hs ha
      hCρ0 hρs hBψ0 hψs hρint
    simpa [μ0, Q₁] using h
  have hInt₁ : Integrable (fun p : Phase × Phase => P p.1 p.2 * Q₁ p.1 p.2) (μ0.prod μ0) :=
    integrable_mul_prod_of_bound_lintegral
      (div_nonneg hCp0 hd.le) hPm hQ₁m hPb hQ₁lin
  have hQ₂m : Measurable (Function.uncurry Q₂) := by
    have h := measurable_regularisedLinearisedKernel_comp_flow hχ hf D.frame hs ha.le
    change Measurable (fun p : Phase × Phase =>
      regularisedLinearisedKernel 2 χ (exactTruncationScale N) f s (D.Φ s 0 p.1) (D.Φ s 0 p.2))
    exact h
  let Cb : ℝ := Bψ * (2 * exactTruncationScale N ^ (-2 : ℝ))
  have hCb0 : 0 ≤ Cb := by
    have ha2 : 0 ≤ exactTruncationScale N ^ (-2 : ℝ) :=
      Real.rpow_nonneg (exactTruncationScale_nonneg N) _
    positivity
  have hQ₂pt : ∀ z z' : Phase, |Q₂ z z'| ≤ Cb := by
    intro z z'
    have h := abs_regularisedLinearisedKernel_le hf hT0 D.frame hχ hs ha hCρ0 hρs
      hBψ0 hψs hρint (D.Φ s 0 z) (D.Φ s 0 z')
    simpa [Q₂, regularisedPulledBackKernel, Cb] using h
  have hQ₂lin : (∫⁻ z : Phase, ∫⁻ z' : Phase, ENNReal.ofReal |Q₂ z z'| ∂μ0 ∂μ0) ≤
      ENNReal.ofReal Cb := by
    have h1 : ∀ z : Phase, (∫⁻ z' : Phase, ENNReal.ofReal |Q₂ z z'| ∂μ0) ≤
        ENNReal.ofReal Cb := by
      intro z
      calc (∫⁻ z' : Phase, ENNReal.ofReal |Q₂ z z'| ∂μ0)
          ≤ ∫⁻ _z' : Phase, ENNReal.ofReal Cb ∂μ0 := by
            refine lintegral_mono (μ := μ0) fun z' => ENNReal.ofReal_le_ofReal (hQ₂pt z z')
        _ = ENNReal.ofReal Cb := by
            rw [lintegral_const, measure_univ, mul_one]
    calc (∫⁻ z : Phase, ∫⁻ z' : Phase, ENNReal.ofReal |Q₂ z z'| ∂μ0 ∂μ0)
        ≤ ∫⁻ _z : Phase, ENNReal.ofReal Cb ∂μ0 :=
          lintegral_mono (μ := μ0) fun z => h1 z
      _ = ENNReal.ofReal Cb := by
          rw [lintegral_const, measure_univ, mul_one]
  have hInt₂ : Integrable (fun p : Phase × Phase => P p.1 p.2 * Q₂ p.1 p.2) (μ0.prod μ0) :=
    integrable_mul_prod_of_bound_lintegral
      (div_nonneg hCp0 hd.le) hPm hQ₂m hPb hQ₂lin
  have hIntA : Integrable (fun p : Phase × Phase =>
      P p.1 p.2 * (pulledBackKernel 2 f D.Φ s p.1 p.2)) (μ0.prod μ0) := by
    have hsum := hInt₁.add hInt₂
    refine hsum.congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp [Q₁, Q₂]
    ring
  rw [exactCoulombBackwardErrorDisc_eq_decomposition D T N s t Z hQuad]
  have hpairrw : kernelPairing μ0 P (fun z z' =>
        pulledBackKernel 2 f D.Φ s z z' -
          regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s z z') =
      kernelPairing μ0 P (fun z z' => pulledBackKernel 2 f D.Φ s z z') -
        kernelPairing μ0 P (fun z z' =>
          regularisedPulledBackKernel 2 χ (exactTruncationScale N) f D.Φ s z z') :=
    kernelPairing_sub_right hIntA hInt₂
  unfold exactCoulombDiscTransportTerm exactCoulombDiscPairingTerm exactCoulombDiscQuadraticTerm
  rw [hpairrw]

end RieszChaos.ProofsB
