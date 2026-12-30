module

public import RieszChaos.ProofsB.InfoGram.ShortClosure
public import RieszChaos.ProofsB.InfoGram.ShortRates
public import RieszChaos.ProofsB.InfoGram.AffinityBounds

/-! # Exact short-time conclusions from the two posterior rates -/

@[expose] public section
namespace RieszChaos
open Filter Set MeasureTheory
open scoped ENNReal Topology

/-- The finite input needs only a positive information gap; the smooth
input uses the quadratic gain along the sparse strictly increasing
choices of observation counts. No TV convergence premise is assumed for
a selected datum. -/
theorem infoGram_short_from_rates (M : ℕ) (t : ℕ → ℝ) (ht : IsShortTimeNullSequence t)
    (hLower : ¬ Tendsto (shortScale t) atTop (𝓝 0) →
      ∃ (T : ℝ) (L : InfoGramFiniteDataLaw M T) (s : ℕ → ℕ) (c : ℝ) (ρ : ℕ → ℝ),
        letI : MeasurableSpace L.Ω := L.mΩ
        0 < T ∧ StrictMono s ∧ 0 < c ∧ Tendsto ρ atTop (𝓝 0) ∧ (∀ j, 0 ≤ ρ j) ∧
        (∀ j, t (s j) ∈ fixedTimeInterval T) ∧
        (∀ j, AEStronglyMeasurable (fun ω=>fixedTVLaw (s j) .pure (L.datum ω) (t (s j))) L.μ) ∧
        (∀ j, Measurable (fun ω=>fixedAffinity (s j) .pure (L.flows ω (s j)) (L.profile ω) (t (s j)))) ∧
        (∀ᶠ j in atTop, (∫⁻ ω, ENNReal.ofReal
          (fixedAffinity (s j) .pure (L.flows ω (s j)) (L.profile ω) (t (s j))) ∂L.μ) ≤
            ENNReal.ofReal ((1+ρ j)*Real.exp (-c))))
    (hUpper : ShortScaleUnbounded t →
      ∃ (T : ℝ) (L : FixedDataLaw T) (s : ℕ → ℕ) (c : ℝ),
        letI : MeasurableSpace L.Ω := L.mΩ
        0 < T ∧ StrictMono s ∧ 0 < c ∧ (∀ j, t (s j) ∈ fixedTimeInterval T) ∧
        (∀ j choice, Measurable fun ω=>fixedAffinity (s j) choice (L.flows ω (s j))
          (L.profile ω) (t (s j))) ∧
        (∀ j choice, (∫⁻ ω, ENNReal.ofReal
          (fixedAffinity (s j) choice (L.flows ω (s j)) (L.profile ω) (t (s j))) ∂L.μ) ≤
            ENNReal.ofReal (2*Real.exp (-(c*((j:ℝ)+1)^2))))) :
    (ShortTVLimitZero M t → Tendsto (shortScale t) atTop (𝓝 0)) ∧
    (ShortScaleUnbounded t →
      ∃ (T : ℝ) (x : FixedDatumRaw) (s : ℕ → ℕ), 0 < T ∧ IsSmoothFixedDatum T x ∧
        StrictMono s ∧ ∀ choice : FixedQChoice, ShortTVLimitOneAlong t s choice x) := by
  apply infoGram_short_of_affinity M t ht
  · intro hNo
    obtain ⟨T,L,s,c,ρ,hT,hs,hc,hρ,hρ₀,htime,hTV,hMass,hAvg⟩ := hLower hNo
    letI : MeasurableSpace L.Ω := L.mΩ
    letI : IsProbabilityMeasure L.μ := L.prob
    obtain ⟨d,hd,hD⟩ := infoGram_short_constant_gap hρ hc
    let f (j : ℕ) := fun ω => fixedAffinity (s j) .pure (L.flows ω (s j))
      (L.profile ω) (t (s j))
    have hnn (j : ℕ) : ∀ᵐ ω ∂L.μ, 0≤f j ω := ae_of_all _ fun _=>rnAffinityReal_nonneg _ _ _
    have hInt (j : ℕ) : Integrable (f j) L.μ := (integrable_const (1:ℝ)).mono'
      (hMass j).aestronglyMeasurable (by
        filter_upwards [L.datum_ae,hnn j] with ω hω h0
        rw [Real.norm_eq_abs,abs_of_nonneg h0]
        exact infoGram_fixed_affinity_le_one _ hω (htime j) (s j) .pure)
    refine ⟨T,L,s,d,hT,hs,hd,hTV,Eventually.of_forall hInt,?_⟩
    filter_upwards [hAvg,hD] with j h hj
    change (∫ ω, f j ω ∂L.μ)≤1-d
    rw [integral_eq_lintegral_of_nonneg_ae (hnn j) (hInt j).aestronglyMeasurable]
    have hp : 0 ≤ (1+ρ j)*Real.exp (-c) :=
      mul_nonneg (add_nonneg zero_le_one (hρ₀ j)) (Real.exp_pos _).le
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans
      ((ENNReal.toReal_ofReal hp).le.trans hj)
  · intro hU
    obtain ⟨T,L,s,c,hT,hs,hc,htime,hMeas,havg⟩ := hUpper hU
    obtain ⟨b,hb,hstep⟩ := infoGram_short_quadratic_weights hc
    exact ⟨T,L,s,b,hT,hs,htime,hMeas,hb,fun j choice => (havg j choice).trans (hstep j)⟩

end RieszChaos
