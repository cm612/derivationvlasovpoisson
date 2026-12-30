module

public import RieszChaos.Information.ShortDenseDefs
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Short-time conclusions from the averaged information estimates -/

@[expose] public section
namespace RieszChaos
open Set Filter MeasureTheory
open scoped ENNReal Topology

/-- The analytic inputs are the subsequence-averaged fixed-data lower bound
and the summable affinity bad events on a rapidly growing subsequence.
All common-datum selection and limit arguments are proved here. -/
theorem infoGram_short_of_average (M : ℕ) (t : ℕ → ℝ) (ht : IsShortTimeNullSequence t)
    (hLower : ¬ Tendsto (shortScale t) atTop (𝓝 0) →
      ∃ (T : ℝ) (L : FixedDataLaw T) (s : ℕ → ℕ) (δ : ℝ),
        letI : MeasurableSpace L.Ω := L.mΩ
        0 < T ∧ StrictMono s ∧ 0 < δ ∧
        (∀ j, AEStronglyMeasurable (fun ω =>
          fixedTVLaw (s j) .pure ((L.initial ω,L.profile ω,L.flows ω) : FixedDatumRaw) (t (s j))) L.μ) ∧
        ∀ᶠ j in atTop, δ ≤ ∫ ω,
          fixedTVLaw (s j) .pure ((L.initial ω,L.profile ω,L.flows ω) : FixedDatumRaw) (t (s j)) ∂L.μ)
    (hSmall : ShortScaleUnbounded t →
      ∃ (T : ℝ) (L : FixedDataLaw T) (s : ℕ → ℕ),
        0 < T ∧ StrictMono s ∧
        ∀ choice : FixedQChoice, (∑' j, L.μ {ω |
          (1 : ℝ)/(j+1) < 1 - fixedTVLaw (s j) choice
            ((L.initial ω,L.profile ω,L.flows ω) : FixedDatumRaw) (t (s j))}) ≠ ⊤) :
    (ShortTVLimitZero M t → Tendsto (shortScale t) atTop (𝓝 0)) ∧
    (ShortScaleUnbounded t →
      ∃ (T : ℝ) (x : FixedDatumRaw) (s : ℕ → ℕ),
        0 < T ∧ IsSmoothFixedDatum T x ∧ StrictMono s ∧
          ∀ choice : FixedQChoice, ShortTVLimitOneAlong t s choice x) := by
  constructor
  · intro hAll
    by_contra hNo
    obtain ⟨T,L,s,δ,hT,hs,hδ,hm,hMean⟩ := hLower hNo
    letI : MeasurableSpace L.Ω := L.mΩ
    letI : IsProbabilityMeasure L.μ := L.prob
    let g (j : ℕ) (ω : L.Ω) :=
      fixedTVLaw (s j) .pure ((L.initial ω,L.profile ω,L.flows ω) : FixedDatumRaw) (t (s j))
    have hLim : ∀ᵐ ω ∂L.μ, Tendsto (fun j => g j ω) atTop (𝓝 0) := by
      filter_upwards [L.datum_ae] with ω hω
      exact (hAll T hT _ (hω.toFinite M) .pure).comp hs.tendsto_atTop
    have hB : ∀ᶠ j in atTop, ∀ᵐ ω ∂L.μ, ‖g j ω‖ ≤ (1:ℝ) := by
      have htime := (ht.tendsto_zero.comp hs.tendsto_atTop).eventually (gt_mem_nhds hT)
      filter_upwards [htime] with j hj
      filter_upwards [L.datum_ae] with ω hω
      rw [Real.norm_eq_abs,abs_of_nonneg (fixedTVLaw_nonneg _ _ _ _)]
      exact fixedTVLaw_le_one _ hω.toFixedDatumCore _ _ ⟨(ht.positive _).le,hj.le⟩
    have H := tendsto_integral_filter_of_dominated_convergence (fun _ : L.Ω => (1 : ℝ))
      (Eventually.of_forall hm) hB (integrable_const _) hLim
    rw [integral_zero] at H
    have hLt := (tendsto_order.1 H).2 δ hδ
    obtain ⟨j,hj,hj'⟩ := (hMean.and hLt).exists
    exact (not_le_of_gt hj') hj
  · intro hUnbd
    obtain ⟨T,L,s,hT,hs,H⟩ := hSmall hUnbd
    letI : MeasurableSpace L.Ω := L.mΩ
    letI : IsProbabilityMeasure L.μ := L.prob
    have hAE (choice : FixedQChoice) : ∀ᵐ ω ∂L.μ, ∀ᶠ j in atTop,
        1 - fixedTVLaw (s j) choice
          ((L.initial ω,L.profile ω,L.flows ω) : FixedDatumRaw) (t (s j)) ≤ (1 : ℝ)/(j+1) := by
      simpa only [mem_setOf_eq, not_lt] using ae_eventually_notMem (μ := L.μ) (H choice)
    obtain ⟨ω,hω,hpure,hmix⟩ := (L.datum_ae.and ((hAE .pure).and (hAE .mixture))).exists
    let x : FixedDatumRaw := (L.initial ω,L.profile ω,L.flows ω)
    refine ⟨T,x,s,hT,hω,hs,fun choice => ?_⟩
    have hl : ∀ᶠ j in atTop, 1 - (1:ℝ)/(j+1) ≤ fixedTVLaw (s j) choice x (t (s j)) := by
      cases choice
      · filter_upwards [hpure] with j hj
        change 1 - fixedTVLaw (s j) .pure x (t (s j)) ≤ _ at hj
        linarith
      · filter_upwards [hmix] with j hj
        change 1 - fixedTVLaw (s j) .mixture x (t (s j)) ≤ _ at hj
        linarith
    have hU : ∀ᶠ j in atTop, fixedTVLaw (s j) choice x (t (s j)) ≤ 1 := by
      have htime := (ht.tendsto_zero.comp hs.tendsto_atTop).eventually (gt_mem_nhds hT)
      filter_upwards [htime] with j hj
      exact fixedTVLaw_le_one x hω.toFixedDatumCore choice _ ⟨(ht.positive _).le, hj.le⟩
    have heps : Tendsto (fun j : ℕ => (1:ℝ)/(j+1)) atTop (𝓝 0) := by
      have hc : Tendsto (fun j : ℕ => ((j+1:ℕ):ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      simpa only [Nat.cast_add,Nat.cast_one,one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hc
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_const_nhds.sub heps) tendsto_const_nhds hl hU

end RieszChaos
