module

public import RieszChaos.ProofsB.InfoGram.ShortAffinity

/-! # Exact short-time conclusion with affinity inputs on independent data -/

@[expose] public section
namespace RieszChaos
open Set Filter MeasureTheory
open scoped ENNReal Topology

/-- The two analytic inputs are now stated as averaged affinities, which
are precisely the output of the posterior estimates. The lower obstruction
needs only finite data regularity; only the rapid subsequence uses a
smooth data law. -/
theorem infoGram_short_of_affinity (M : ℕ) (t : ℕ → ℝ) (ht : IsShortTimeNullSequence t)
    (hLower : ¬ Tendsto (shortScale t) atTop (𝓝 0) →
      ∃ (T : ℝ) (L : InfoGramFiniteDataLaw M T) (s : ℕ → ℕ) (d : ℝ),
        letI : MeasurableSpace L.Ω := L.mΩ
        0 < T ∧ StrictMono s ∧ 0 < d ∧
        (∀ j, AEStronglyMeasurable (fun ω => fixedTVLaw (s j) .pure (L.datum ω) (t (s j))) L.μ) ∧
        (∀ᶠ j in atTop, Integrable (fun ω =>
          fixedAffinity (s j) .pure (L.flows ω (s j)) (L.profile ω) (t (s j))) L.μ) ∧
        (∀ᶠ j in atTop, (∫ ω, fixedAffinity (s j) .pure (L.flows ω (s j)) (L.profile ω)
          (t (s j)) ∂L.μ) ≤ 1-d))
    (hUpper : ShortScaleUnbounded t →
      ∃ (T : ℝ) (L : FixedDataLaw T) (s : ℕ → ℕ) (b : ℕ → ℝ≥0∞),
        letI : MeasurableSpace L.Ω := L.mΩ
        0 < T ∧ StrictMono s ∧ (∀ j, t (s j) ∈ fixedTimeInterval T) ∧
        (∀ j choice, Measurable fun ω => fixedAffinity (s j) choice (L.flows ω (s j))
          (L.profile ω) (t (s j))) ∧ (∑' j, b j) ≠ ⊤ ∧
        (∀ j choice, (∫⁻ ω, ENNReal.ofReal (fixedAffinity (s j) choice (L.flows ω (s j))
          (L.profile ω) (t (s j))) ∂L.μ) ≤ ENNReal.ofReal (1/((j:ℝ)+1))*b j)) :
    (ShortTVLimitZero M t → Tendsto (shortScale t) atTop (𝓝 0)) ∧
    (ShortScaleUnbounded t →
      ∃ (T : ℝ) (x : FixedDatumRaw) (s : ℕ → ℕ), 0 < T ∧ IsSmoothFixedDatum T x ∧
        StrictMono s ∧ ∀ choice : FixedQChoice, ShortTVLimitOneAlong t s choice x) := by
  constructor
  · intro hAll
    by_contra hNo
    obtain ⟨T,L,s,d,hT,hs,hd,hM,hi,hA⟩ := hLower hNo
    exact infoGram_short_finite_affinity_contradiction M t ht hT L s hs d hd hM hi hA hAll
  · intro hUnbd
    obtain ⟨T,L,s,b,hT,hs,htime,hM,hSum,hAvg⟩ := hUpper hUnbd
    have H := infoGram_short_small_events_of_affinity t L s htime hM b hSum hAvg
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
