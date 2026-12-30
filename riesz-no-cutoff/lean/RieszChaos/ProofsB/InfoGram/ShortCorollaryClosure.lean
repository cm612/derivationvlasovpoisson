module

public import RieszChaos.ProofsB.InfoGram.ShortLowerClosure

/-! # Closure of the frozen short-time corollary -/

@[expose] public section
namespace RieszChaos.ProofsB
open Filter
open scoped Topology

theorem corollary_short_proof (M : ℕ) (hM : 6≤M) (t : ℕ→ℝ) (ht : IsShortTimeNullSequence t) :
    (ShortTVLimitZero M t → Tendsto (shortScale t) atTop (𝓝 0)) ∧
    (ShortScaleUnbounded t →
      ∃ (T : ℝ) (x : FixedDatumRaw) (s : ℕ→ℕ),
        0<T ∧ IsSmoothFixedDatum T x ∧ StrictMono s ∧
          ∀ choice : FixedQChoice,ShortTVLimitOneAlong t s choice x) :=
  ⟨fun h => by_contradiction fun hNo => fixed_short_lower_proof M hM t ht hNo h,
    fixed_short_upper_proof t ht⟩

end RieszChaos.ProofsB
