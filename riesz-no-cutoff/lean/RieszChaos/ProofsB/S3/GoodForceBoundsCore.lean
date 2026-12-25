module

public import RieszChaos.ProofsB.S3.GoodBounds
public import RieszChaos.ProofsB.S1.CurlExplicit
public import Mathlib.Analysis.Convex.Integral

/-!
# Bounds of the integrated force pair and the bias

Conditional second moment of `predictionCenteredForcePair` (from the S2
estimate `E_k (∫ |Q_l|)^2 ≲_* h`), the deterministic bound on one
summand (from `eq:caps`), and the bias bound comparing the conditional
mean with `∫_0^u E_{s+r}(X^0(r)) dr`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace BigOperators ENNReal

namespace RieszChaos

lemma intervalIntegrable_norm_of {f : ℝ → Pos} {a b : ℝ}
    (h : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun r : ℝ => ‖f r‖) volume a b :=
  ⟨h.1.norm, h.2.norm⟩

/-- Jensen-type bound: for a probability measure and an integrable
square-integrable `E`-valued function, the mean-square distance to the
mean is at most four times the second moment. -/
lemma integral_norm_sub_mean_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → E}
    (hA : Integrable A μ) (hA2 : Integrable (fun ω => ‖A ω‖ ^ 2) μ) :
    ∫ ω, ‖A ω - ∫ x, A x ∂μ‖ ^ 2 ∂μ ≤ 4 * ∫ ω, ‖A ω‖ ^ 2 ∂μ := by
  have hN : Integrable (fun ω => ‖A ω‖) μ := hA.norm
  set m := ∫ x, A x ∂μ
  set C := ∫ x, ‖A x‖ ∂μ
  have hCnonneg : 0 ≤ C := integral_nonneg (fun _ => norm_nonneg _)
  have hnorm_int : ‖m‖ ≤ C := norm_integral_le_integral_norm A
  have hjensen : C ^ 2 ≤ ∫ ω, ‖A ω‖ ^ 2 ∂μ := by
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ 2) :=
      convexOn_pow 2
    have hcont : ContinuousOn (fun x : ℝ => x ^ 2) (Set.Ici (0 : ℝ)) :=
      (continuous_pow 2).continuousOn
    have hclosed : IsClosed (Set.Ici (0 : ℝ)) := isClosed_Ici
    have hae : ∀ᵐ ω ∂μ, ‖A ω‖ ∈ Set.Ici (0 : ℝ) :=
      Filter.Eventually.of_forall fun ω => norm_nonneg (A ω)
    have h := ConvexOn.map_integral_le hconv hcont hclosed hae hN hA2
    simpa [C] using h
  have hdom : ∀ ω, ‖A ω - m‖ ^ 2 ≤ (‖A ω‖ + C) ^ 2 := by
    intro ω
    have h1 : ‖A ω - m‖ ≤ ‖A ω‖ + ‖m‖ := norm_sub_le _ _
    have h2 : ‖A ω‖ + ‖m‖ ≤ ‖A ω‖ + C := by linarith
    have h12 : ‖A ω - m‖ ≤ ‖A ω‖ + C := le_trans h1 h2
    exact pow_le_pow_left₀ (norm_nonneg _) h12 2
  have hexpand : (fun ω => (‖A ω‖ + C) ^ 2) =
      fun ω => ‖A ω‖ ^ 2 + 2 * C * ‖A ω‖ + C ^ 2 := by
    funext ω; ring
  have hint_rhs : Integrable (fun ω => (‖A ω‖ + C) ^ 2) μ := by
    rw [hexpand]
    exact (hA2.add (hN.const_mul (2 * C))).add (integrable_const (C ^ 2))
  have hmeas_left : AEStronglyMeasurable (fun ω => ‖A ω - m‖ ^ 2) μ := by
    have hmeasA : AEStronglyMeasurable (fun ω => A ω - m) μ :=
      AEStronglyMeasurable.sub hA.aestronglyMeasurable aestronglyMeasurable_const
    exact AEStronglyMeasurable.pow (AEStronglyMeasurable.norm hmeasA) 2
  have hint_left : Integrable (fun ω => ‖A ω - m‖ ^ 2) μ :=
    hint_rhs.mono' hmeas_left (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hdom ω)
  have hmono : ∫ ω, ‖A ω - m‖ ^ 2 ∂μ ≤ ∫ ω, (‖A ω‖ + C) ^ 2 ∂μ :=
    integral_mono hint_left hint_rhs hdom
  have hval : ∫ ω, (‖A ω‖ + C) ^ 2 ∂μ =
      (∫ ω, ‖A ω‖ ^ 2 ∂μ) + 2 * C * C + C ^ 2 := by
    have h1 : (fun ω => (‖A ω‖ + C) ^ 2) =
        fun ω => (‖A ω‖ ^ 2 + 2 * C * ‖A ω‖) + C ^ 2 := by
      funext ω; ring
    rw [h1]
    have hstep1 : (∫ ω, ((‖A ω‖ ^ 2 + 2 * C * ‖A ω‖) + C ^ 2) ∂μ)
        = ∫ ω, (‖A ω‖ ^ 2 + 2 * C * ‖A ω‖) ∂μ + ∫ ω, (C ^ 2 : ℝ) ∂μ := by
      simpa only [Pi.add_apply] using
        integral_add ((hA2.add (hN.const_mul (2 * C))) : Integrable
          (fun ω => ‖A ω‖ ^ 2 + 2 * C * ‖A ω‖) μ) (integrable_const (C ^ 2))
    rw [hstep1]
    have hstep2 : (∫ ω, (‖A ω‖ ^ 2 + 2 * C * ‖A ω‖) ∂μ)
        = (∫ ω, ‖A ω‖ ^ 2 ∂μ) + 2 * C * C := by
      have h2 : (fun ω => ‖A ω‖ ^ 2 + 2 * C * ‖A ω‖) =
          fun ω => ‖A ω‖ ^ 2 + (fun x => 2 * C * ‖A x‖) ω := rfl
      rw [h2]
      have := integral_add hA2 (hN.const_mul (2 * C))
      rw [this, integral_const_mul]
    rw [hstep2, integral_const]
    simp [C, measure_univ]
  linarith

/-! ## Deterministic bound on one integrated force summand -/

lemma intervalIntegral_norm_le_cap {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (flow : IndependentVlasovFlow α T f) (hT : 0 < T)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (z z' : Phase)
    {C_Q : ℝ}
    (hcap : ∫ r in (0 : ℝ)..(signH row N),
      ‖predictionQ α χ row N lval
        (position (independentRel flow.Φ s r z z'))
        (velocity (independentRel flow.Φ s r z z'))‖ ≤
      C_Q * lval ^ (-1 + (row.d : ℝ))) :
    ‖∫ r in (0 : ℝ)..u,
      predictionQ α χ row N lval
        (position (independentRel flow.Φ s r z z'))
        (velocity (independentRel flow.Φ s r z z'))‖ ≤
      C_Q * lval ^ (-1 + (row.d : ℝ)) := by
  have hhpos : 0 < signH row N := signH_pos row hN
  have hfi_h : IntervalIntegrable (fun r : ℝ =>
      ‖predictionQ α χ row N lval
        (position (independentRel flow.Φ s r z z'))
        (velocity (independentRel flow.Φ s r z z'))‖) volume (0 : ℝ) (signH row N) :=
    intervalIntegrable_norm_of (intervalIntegrable_forceSummand hχ row N lval flow hT hs
      ⟨hhpos.le, le_rfl⟩ hrow hN z z')
  have hle : ‖∫ r in (0 : ℝ)..u,
      predictionQ α χ row N lval
        (position (independentRel flow.Φ s r z z'))
        (velocity (independentRel flow.Φ s r z z'))‖ ≤
      ∫ r in (0 : ℝ)..u,
        ‖predictionQ α χ row N lval
          (position (independentRel flow.Φ s r z z'))
          (velocity (independentRel flow.Φ s r z z'))‖ :=
    intervalIntegral.norm_integral_le_integral_norm hu.1
  have hmono : (∫ r in (0 : ℝ)..u,
        ‖predictionQ α χ row N lval
          (position (independentRel flow.Φ s r z z'))
          (velocity (independentRel flow.Φ s r z z'))‖) ≤
      ∫ r in (0 : ℝ)..(signH row N),
        ‖predictionQ α χ row N lval
          (position (independentRel flow.Φ s r z z'))
          (velocity (independentRel flow.Φ s r z z'))‖ :=
    intervalIntegral.integral_mono_interval (le_refl (0 : ℝ)) hu.1 hu.2
      (Filter.Eventually.of_forall fun r => norm_nonneg _) hfi_h
  exact hle.trans (hmono.trans hcap)

/-- Deterministic bound on one summand of the integrated force, from
`eq:caps`. -/
lemma predictionForcePair_norm_le {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (lval : ℝ)
    (flow : IndependentVlasovFlow α T f) (hT : 0 < T)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hrow : IsSignScaleRow row) (z z' : Phase)
    {C_Q : ℝ}
    (hcap : ∫ r in (0 : ℝ)..(signH row N),
      ‖predictionQ α χ row N lval
        (position (independentRel flow.Φ s r z z'))
        (velocity (independentRel flow.Φ s r z z'))‖ ≤
      C_Q * lval ^ (-1 + (row.d : ℝ))) :
    ‖predictionForcePair α χ row N lval flow.Φ s u z z'‖ ≤
      (1 / (N : ℝ)) * (C_Q * lval ^ (-1 + (row.d : ℝ))) := by
  unfold predictionForcePair
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral_norm_le_cap hχ row N lval flow hT hs hu hrow hN z z' hcap)
    (by positivity)

lemma predictionForcePairMean_norm_le {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (flow : IndependentVlasovFlow α T f) (hT : 0 < T)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hrow : IsSignScaleRow row) (μ : Measure Phase) [IsProbabilityMeasure μ]
    {C_Q : ℝ} (hCQ : 0 ≤ C_Q)
    (hcap : ∀ z z' : Phase, ∫ r in (0 : ℝ)..(signH row N),
      ‖predictionQ α χ row N lval
        (position (independentRel flow.Φ s r z z'))
        (velocity (independentRel flow.Φ s r z z'))‖ ≤
      C_Q * lval ^ (-1 + (row.d : ℝ)))
    (z : Phase) :
    ‖predictionForcePairMean α χ row N lval flow.Φ s u μ z‖ ≤
      (1 / (N : ℝ)) * (C_Q * lval ^ (-1 + (row.d : ℝ))) := by
  set b := (1 / (N : ℝ)) * (C_Q * lval ^ (-1 + (row.d : ℝ))) with hbdef
  have hb0 : 0 ≤ b := by
    rw [hbdef]
    have hpow0 : 0 ≤ lval ^ (-1 + (row.d : ℝ)) := Real.rpow_nonneg hl.le _
    positivity
  have hbound : ∀ z' : Phase,
      ‖predictionForcePair α χ row N lval flow.Φ s u z z'‖ ≤ b := by
    intro z'
    exact predictionForcePair_norm_le hχ row hN lval flow hT hs hu hrow z z' (hcap z z')
  have hle_norm : ‖∫ z', predictionForcePair α χ row N lval flow.Φ s u z z' ∂μ‖ ≤
      ∫ z', ‖predictionForcePair α χ row N lval flow.Φ s u z z'‖ ∂μ :=
    norm_integral_le_integral_norm _
  have hle_int : (∫ z', ‖predictionForcePair α χ row N lval flow.Φ s u z z'‖ ∂μ) ≤
      ∫ _ : Phase, b ∂μ :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (integrable_const b) (Filter.Eventually.of_forall hbound)
  have hconst : (∫ _ : Phase, b ∂μ) = b := by
    rw [integral_const]
    simp [measure_univ]
  unfold predictionForcePairMean
  exact hle_norm.trans (hle_int.trans (le_of_eq hconst))

lemma predictionCenteredForcePair_norm_le {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (flow : IndependentVlasovFlow α T f) (hT : 0 < T)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hrow : IsSignScaleRow row) (μ : Measure Phase) [IsProbabilityMeasure μ]
    {C_Q : ℝ} (hCQ : 0 ≤ C_Q)
    (hcap : ∀ z z' : Phase, ∫ r in (0 : ℝ)..(signH row N),
      ‖predictionQ α χ row N lval
        (position (independentRel flow.Φ s r z z'))
        (velocity (independentRel flow.Φ s r z z'))‖ ≤
      C_Q * lval ^ (-1 + (row.d : ℝ)))
    (z z' : Phase) :
    ‖predictionCenteredForcePair α χ row N lval flow.Φ s u μ z z'‖ ≤
      2 * ((1 / (N : ℝ)) * (C_Q * lval ^ (-1 + (row.d : ℝ)))) := by
  have hA := predictionForcePair_norm_le hχ row hN lval flow hT hs hu hrow z z' (hcap z z')
  have hm := predictionForcePairMean_norm_le hχ row hN hl flow hT hs hu hrow μ hCQ hcap z
  unfold predictionCenteredForcePair
  have htri := norm_sub_le (predictionForcePair α χ row N lval flow.Φ s u z z')
    (predictionForcePairMean α χ row N lval flow.Φ s u μ z)
  linarith

/-! ## Conditional second moment of the integrated force summand -/

lemma measurable_flow0_joint {α T : ℝ} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f) (s : ℝ) :
    Measurable (fun p : ℝ × Phase => flow.Φ (s + p.1) 0 p.2) := by
  have hmap : Measurable (fun p : ℝ × Phase => ((s + p.1, (0 : ℝ)), p.2)) :=
    ((measurable_const.add measurable_fst).prodMk measurable_const).prodMk measurable_snd
  exact flow.measurable.comp hmap

lemma intervalIntegrable_Q_flow0 {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (lval : ℝ)
    (flow : IndependentVlasovFlow α T f) (hT : 0 < T)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hu : u ∈ Set.Icc (0 : ℝ) (signH row N))
    (hrow : IsSignScaleRow row) (w w' : Phase) :
    IntervalIntegrable (fun r : ℝ =>
      predictionQ α χ row N lval
        (position (flow.Φ (s + r) 0 w - flow.Φ (s + r) 0 w'))
        (velocity (flow.Φ (s + r) 0 w - flow.Φ (s + r) 0 w')))
      volume (0 : ℝ) u := by
  have hh1 : signH row N ≤ 1 := signH_le_one (row := row) hrow hN
  have hrel : ContinuousOn (fun r : ℝ =>
      flow.Φ (s + r) 0 w - flow.Φ (s + r) 0 w') (Set.Icc (0 : ℝ) u) := by
    have hsub : Set.Icc (0 : ℝ) u ⊆ (fun r : ℝ => s + r) ⁻¹' profileTimeInterval T := by
      intro r hr
      have hu1 : r ≤ 1 := le_trans hr.2 (le_trans hu.2 hh1)
      exact s_add_mem_profileTimeInterval hs ⟨hr.1, hu1⟩
    have hleft0 : ContinuousOn (fun r : ℝ => flow.Φ (s + r) 0 w)
        ((fun r : ℝ => s + r) ⁻¹' profileTimeInterval T) := by
      have hmap : Continuous (fun r : ℝ => (s + r, w)) :=
        (continuous_const.add continuous_id).prodMk continuous_const
      exact (continuousOn_flow_left flow.characteristic).comp hmap.continuousOn
        (fun r hr => ⟨hr, Set.mem_univ _⟩)
    have hright0 : ContinuousOn (fun r : ℝ => flow.Φ (s + r) 0 w')
        ((fun r : ℝ => s + r) ⁻¹' profileTimeInterval T) := by
      have hmap : Continuous (fun r : ℝ => (s + r, w')) :=
        (continuous_const.add continuous_id).prodMk continuous_const
      exact (continuousOn_flow_left flow.characteristic).comp hmap.continuousOn
        (fun r hr => ⟨hr, Set.mem_univ _⟩)
    exact (hleft0.mono hsub).sub (hright0.mono hsub)
  have hpair : ContinuousOn (fun r : ℝ =>
      (position (flow.Φ (s + r) 0 w - flow.Φ (s + r) 0 w'),
       velocity (flow.Φ (s + r) 0 w - flow.Φ (s + r) 0 w'))) (Set.Icc (0 : ℝ) u) :=
    ((continuous_fst.comp_continuousOn hrel).prodMk (continuous_snd.comp_continuousOn hrel))
  exact ((continuous_predictionQ (α := α) hχ row N lval).comp_continuousOn hpair).intervalIntegrable_of_Icc hu.1

/-- Conditional second moment of one summand `(1/N) ∫_0^u Q_l`, from
the S2 estimate `E_k (∫_0^h |Q_l|)^2 ≲_* h`. -/
lemma measurable_norm_integral_Q_rel {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (flow : IndependentVlasovFlow α T f) (s : ℝ) (z : Phase) :
    Measurable (fun z' : Phase =>
      ∫ r in (0 : ℝ)..(signH row N),
        ‖predictionQ α χ row N lval
          (position (independentRel flow.Φ s r z z'))
          (velocity (independentRel flow.Φ s r z z'))‖) := by
  have h1 : Measurable (fun p : ℝ × Phase =>
      independentRel flow.Φ s p.1 z p.2) := by
    have harg : Measurable (fun p : ℝ × Phase =>
        (((s + p.1, s), z), p.2)) :=
      ((measurable_const.add measurable_fst).prodMk measurable_const).prodMk measurable_const |>.prodMk measurable_snd
    -- build from the two path maps
    have hleft : Measurable (fun p : ℝ × Phase => flow.Φ (s + p.1) s z) := by
      have hm : Measurable (fun p : ℝ × Phase => ((s + p.1, s), z)) :=
        ((measurable_const.add measurable_fst).prodMk measurable_const).prodMk measurable_const
      exact flow.measurable.comp hm
    have hright : Measurable (fun p : ℝ × Phase => flow.Φ (s + p.1) s p.2) := by
      have hm : Measurable (fun p : ℝ × Phase => ((s + p.1, s), p.2)) :=
        ((measurable_const.add measurable_fst).prodMk measurable_const).prodMk measurable_snd
      exact flow.measurable.comp hm
    exact hleft.sub hright
  have hpair : Measurable (fun p : ℝ × Phase =>
      (position (independentRel flow.Φ s p.1 z p.2),
       velocity (independentRel flow.Φ s p.1 z p.2))) :=
    (measurable_fst.comp h1).prodMk (measurable_snd.comp h1)
  have hQ := (measurable_predictionQ (α := α) hχ row N lval).comp hpair
  have hint := measurable_intervalIntegral_zero
    (f := fun (r : ℝ) (z' : Phase) =>
      ‖predictionQ α χ row N lval
        (position (independentRel flow.Φ s r z z'))
        (velocity (independentRel flow.Φ s r z z'))‖) hQ.norm
  have hmap : Measurable (fun z' : Phase => (signH row N, z')) :=
    measurable_const.prodMk measurable_id
  exact hint.comp hmap

lemma measurable_norm_integral_Q_flow0 {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (flow : IndependentVlasovFlow α T f) (s : ℝ) (w' : Phase) :
    Measurable (fun w : Phase =>
      ∫ r in (0 : ℝ)..(signH row N),
        ‖predictionQ α χ row N lval
          (position (flow.Φ (s + r) 0 w' - flow.Φ (s + r) 0 w))
          (velocity (flow.Φ (s + r) 0 w' - flow.Φ (s + r) 0 w))‖) := by
  have hleft : Measurable (fun p : ℝ × Phase => flow.Φ (s + p.1) 0 w') := by
    have hm2 : Measurable (fun p : ℝ × Phase => ((s + p.1, (0 : ℝ)), w')) :=
      ((measurable_const.add measurable_fst).prodMk measurable_const).prodMk measurable_const
    exact flow.measurable.comp hm2
  have hright : Measurable (fun p : ℝ × Phase => flow.Φ (s + p.1) 0 p.2) := by
    have hm2 : Measurable (fun p : ℝ × Phase => ((s + p.1, (0 : ℝ)), p.2)) :=
      ((measurable_const.add measurable_fst).prodMk measurable_const).prodMk measurable_snd
    exact flow.measurable.comp hm2
  have hrel : Measurable (fun p : ℝ × Phase =>
      flow.Φ (s + p.1) 0 w' - flow.Φ (s + p.1) 0 p.2) := hleft.sub hright
  have hpair : Measurable (fun p : ℝ × Phase =>
      (position (flow.Φ (s + p.1) 0 w' - flow.Φ (s + p.1) 0 p.2),
       velocity (flow.Φ (s + p.1) 0 w' - flow.Φ (s + p.1) 0 p.2))) :=
    (measurable_fst.comp hrel).prodMk (measurable_snd.comp hrel)
  have hQ := (measurable_predictionQ (α := α) hχ row N lval).comp hpair
  have hint := measurable_intervalIntegral_zero
    (f := fun (r : ℝ) (w : Phase) =>
      ‖predictionQ α χ row N lval
        (position (flow.Φ (s + r) 0 w' - flow.Φ (s + r) 0 w))
        (velocity (flow.Φ (s + r) 0 w' - flow.Φ (s + r) 0 w))‖) hQ.norm
  have hmap : Measurable (fun w : Phase => (signH row N, w)) :=
    measurable_const.prodMk measurable_id
  exact hint.comp hmap

/-! ## Parity of `Q_l` under simultaneous negation of position and velocity -/


end RieszChaos
