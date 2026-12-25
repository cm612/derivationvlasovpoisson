module

public import RieszChaos.ProofsB.InfoGram.Short
public import RieszChaos.ProofsB.InfoGram.AffinityTV
public import RieszChaos.ProofsB.InfoGram.FiniteDataGrid

/-! # Short-time consequences directly from affinity averages -/

@[expose] public section
namespace RieszChaos
open Set Filter MeasureTheory
open scoped ENNReal Topology

/-- A positive gap in averaged affinity on a subsequence for finite
regularity data contradicts universal vanishing total variation. -/
theorem infoGram_short_finite_affinity_contradiction (M : ℕ) (t : ℕ → ℝ) (ht : IsShortTimeNullSequence t)
    {T : ℝ} (hT : 0 < T) (L : InfoGramFiniteDataLaw M T)
    (s : ℕ → ℕ) (hs : StrictMono s) (d : ℝ) (hd : 0 < d)
    (hTVm : letI : MeasurableSpace L.Ω := L.mΩ
      ∀ j, AEStronglyMeasurable (fun ω => fixedTVLaw (s j) .pure (L.datum ω) (t (s j))) L.μ)
    (hi : letI : MeasurableSpace L.Ω := L.mΩ
      ∀ᶠ j in atTop, Integrable (fun ω =>
        fixedAffinity (s j) .pure (L.flows ω (s j)) (L.profile ω) (t (s j))) L.μ)
    (havg : ∀ᶠ j in atTop, (∫ ω, fixedAffinity (s j) .pure (L.flows ω (s j))
      (L.profile ω) (t (s j)) ∂L.μ) ≤ 1-d) :
    ¬ ShortTVLimitZero M t := by
  classical
  intro hAll
  letI : MeasurableSpace L.Ω := L.mΩ
  letI : IsProbabilityMeasure L.μ := L.prob
  let g (j : ℕ) (ω : L.Ω) := fixedTVLaw (s j) .pure (L.datum ω) (t (s j))
  have hLim : ∀ᵐ ω ∂L.μ, Tendsto (fun j => g j ω) atTop (𝓝 0) := by
    filter_upwards [L.datum_ae] with ω hω
    exact (hAll T hT _ hω .pure).comp hs.tendsto_atTop
  have htime : ∀ᶠ j in atTop, t (s j) ∈ fixedTimeInterval T := by
    filter_upwards [(ht.tendsto_zero.comp hs.tendsto_atTop).eventually (gt_mem_nhds hT)] with j hj
    exact ⟨(ht.positive _).le,hj.le⟩
  have hB : ∀ᶠ j in atTop, ∀ᵐ ω ∂L.μ, ‖g j ω‖ ≤ (1:ℝ) := by
    filter_upwards [htime] with j hj
    filter_upwards [L.datum_ae] with ω hω
    rw [Real.norm_eq_abs,abs_of_nonneg (fixedTVLaw_nonneg _ _ _ _)]
    exact fixedTVLaw_le_one _ hω.toFixedDatumCore _ _ hj
  have H := tendsto_integral_filter_of_dominated_convergence (fun _ : L.Ω => (1:ℝ))
    (Eventually.of_forall hTVm) hB (integrable_const _) hLim
  rw [integral_zero] at H
  have hL : ∀ᶠ j in atTop, d ≤ ∫ ω, g j ω ∂L.μ := by
    filter_upwards [htime,havg,hi,hB] with j hTj hA hI hjB
    have hg : Integrable (g j) L.μ := (integrable_const (1:ℝ)).mono' (hTVm j) hjB
    have hpt : ∀ᵐ ω ∂L.μ,
        1-fixedAffinity (s j) .pure (L.flows ω (s j)) (L.profile ω) (t (s j)) ≤ g j ω := by
      filter_upwards [L.datum_ae] with ω hω
      exact infoGram_one_sub_affinity_le_tv _ hω .pure _ hTj
    have hcmp := integral_mono_ae ((integrable_const (1:ℝ)).sub hI) hg hpt
    change (∫ ω, (1:ℝ)-fixedAffinity (s j) .pure (L.flows ω (s j))
      (L.profile ω) (t (s j)) ∂L.μ) ≤ _ at hcmp
    rw [integral_sub (integrable_const _) hI] at hcmp
    simpa using (show d ≤ _ from by
      have hh : (∫ _ : L.Ω, (1:ℝ) ∂L.μ) = 1 := by simp
      rw [hh] at hcmp
      linarith)
  obtain ⟨j,hj,hj'⟩ := (hL.and ((tendsto_order.1 H).2 d hd)).exists
  exact (not_lt_of_ge hj) hj'

/-- Summably small short-time affinity averages supply the bad-event
summability premise of the short-time common-datum selection. -/
theorem infoGram_short_small_events_of_affinity (t : ℕ → ℝ)
    {T : ℝ} (L : FixedDataLaw T) (s : ℕ → ℕ)
    (ht : ∀ j, t (s j) ∈ fixedTimeInterval T)
    (hM : letI : MeasurableSpace L.Ω := L.mΩ
      ∀ j choice, Measurable fun ω => fixedAffinity (s j) choice (L.flows ω (s j))
        (L.profile ω) (t (s j)))
    (b : ℕ → ℝ≥0∞)
    (hSum : (∑' j, b j) ≠ ⊤)
    (hAvg : ∀ j choice, (∫⁻ ω, ENNReal.ofReal (fixedAffinity (s j) choice
      (L.flows ω (s j)) (L.profile ω) (t (s j))) ∂L.μ) ≤
        ENNReal.ofReal (1/((j:ℝ)+1))*b j) :
    ∀ choice : FixedQChoice, (∑' j, L.μ {ω | (1:ℝ)/(j+1) < 1-fixedTVLaw (s j) choice
      ((L.initial ω,L.profile ω,L.flows ω) : FixedDatumRaw) (t (s j))}) ≠ ⊤ := by
  letI : MeasurableSpace L.Ω := L.mΩ
  intro choice
  apply ne_top_of_le_ne_top hSum
  apply ENNReal.tsum_le_tsum
  intro j
  let E := {ω | (1:ℝ)/(j+1) < 1-fixedTVLaw (s j) choice
      ((L.initial ω,L.profile ω,L.flows ω) : FixedDatumRaw) (t (s j))}
  let δ := (1:ℝ)/((j:ℝ)+1)
  let A := fun ω => ENNReal.ofReal (fixedAffinity (s j) choice (L.flows ω (s j))
    (L.profile ω) (t (s j)))
  have hpos : 0 < δ := by dsimp [δ]; positivity
  have hsub : E ≤ᵐ[L.μ] {ω | ENNReal.ofReal δ ≤ A ω} := by
    filter_upwards [L.datum_ae] with ω hω hw
    have h := infoGram_one_sub_affinity_le_tv _ (hω.toFinite 6) choice (s j) (ht j)
    have hw' : δ < 1-fixedTVLaw (s j) choice
      ((L.initial ω,L.profile ω,L.flows ω) : FixedDatumRaw) (t (s j)) := hw
    exact ENNReal.ofReal_le_ofReal (by
      dsimp only [fixedDatumFlows,fixedDatumProfile] at h
      linarith)
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr hpos)
    ENNReal.ofReal_ne_top).mp
  calc
    _ ≤ ENNReal.ofReal δ * L.μ {ω | ENNReal.ofReal δ ≤ A ω} :=
      mul_le_mul' le_rfl (measure_mono_ae hsub)
    _ ≤ _ := (mul_meas_ge_le_lintegral (ENNReal.measurable_ofReal.comp (hM j choice))
      (ENNReal.ofReal δ)).trans (hAvg j choice)

end RieszChaos
