module

public import RieszChaos.ProofsB.InfoGram.ShortUpperClosure
public import RieszChaos.ProofsB.InfoGram.ShortFromBlocks

/-! # The checked sparse upper half and the exact remaining finite-data input -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped Topology ENNReal

/-- The remaining finite-data construction for the short corollary.
It is needed only when the short scale is bounded but does not tend to
zero: an unbounded scale is already handled by the smooth upper proof. -/
def ShortBoundedScaleFiniteInput (M : ℕ) (t : ℕ→ℝ) : Prop :=
  BddAbove (Set.range (shortScale t)) →
  ¬ Tendsto (shortScale t) atTop (𝓝 0) →
  ∃ (T : ℝ) (L : InfoGramFiniteDataLaw M T) (s : ℕ→ℕ) (d : ℝ),
    letI : MeasurableSpace L.Ω := L.mΩ
    0<T ∧ StrictMono s ∧ 0<d ∧
    (∀ j,AEStronglyMeasurable (fun ω=> fixedTVLaw (s j) .pure (L.datum ω) (t (s j))) L.μ) ∧
    (∀ᶠ j in atTop,Integrable (fun ω=>fixedAffinity (s j) .pure (L.flows ω (s j)) (L.profile ω) (t (s j))) L.μ) ∧
    ∀ᶠ j in atTop,(∫ ω,fixedAffinity (s j) .pure (L.flows ω (s j)) (L.profile ω) (t (s j)) ∂L.μ)≤1-d

theorem fixed_short_corollary_of_bounded_scale (M : ℕ) (t : ℕ→ℝ)
    (ht : IsShortTimeNullSequence t) (hLower : ShortBoundedScaleFiniteInput M t) :
    (ShortTVLimitZero M t → Tendsto (shortScale t) atTop (𝓝 0)) ∧
    (ShortScaleUnbounded t →
      ∃ (T : ℝ) (x : FixedDatumRaw) (s : ℕ→ℕ),0<T ∧ IsSmoothFixedDatum T x ∧
        StrictMono s ∧ ∀ choice : FixedQChoice,ShortTVLimitOneAlong t s choice x) := by
  have hUpper := fixed_short_upper_proof t ht
  refine ⟨?_,hUpper⟩
  intro hAll
  by_contra hNo
  by_cases hB : BddAbove (Set.range (shortScale t))
  · obtain ⟨T,L,s,d,hT,hs,hd,hm,hi,hAvg⟩ := hLower hB hNo
    exact infoGram_short_finite_affinity_contradiction M t ht hT L s hs d hd hm hi hAvg hAll
  · obtain ⟨T,x,s,hT,hx,hs,hLim⟩ := hUpper hB
    have hZero := hAll T hT x (hx.toFinite M) .pure
    have hZero' := hZero.comp hs.tendsto_atTop
    have hOne := hLim .pure
    exact (zero_ne_one : (0:ℝ)≠1) (tendsto_nhds_unique hZero' hOne)

end RieszChaos.ProofsB
