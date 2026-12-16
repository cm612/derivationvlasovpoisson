module

public import CoulombCutoff.Short.S2Log.Transfer
public import CoulombCutoff.Short.S2Log.FixedTime

/-!
# The stopped argument (Theorem 1, step 2)

Realises step 2 of the proof of rev4 Theorem 1 (node A.S2.9): start at a deterministic time `s`
with `λ(s) ≤ Bp`, stop when `λ` reaches `2Bp`, use `eq:fixed` with `A = 3B`; by `eq:transfer`
the probability of a failure at time `t` before stopping is at most `e^{-Bp}`.

Differs from the paper (Q5, Q6): no stopping time machinery is needed, the statement is the
event `{λ(s) ≤ Bp, λ(u) < 2Bp for u ∈ [s,t], Z(t) ∈ FixedTimeBad}` (the stop has not occurred
by time `t`), whose `initialLaw`-measure is bounded by `e^{2Bp} · e^{-3Bp}`; `eq:transfer`
is applied at level `2B`.  The fixed-time bound `hG` (the measurable set `G` of `FixedTimeEstimate`, F31; the event is
stated for `(t, Φ_t Z₀) ∈ G`, which contains `FixedTimeBad`) and the law of `Z(u)` (`hlaw`,
Liouville) are hypotheses.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- rev4 Theorem 1, step 2 (A.S2.9): for `β ≥ 1`, `A = 3β`, the failure of `eq:fixed` at time
`t ≥ s` before the stop (`(t, Φ_t Z₀)` in the measurable set `G` of `FixedTimeEstimate`, with
slices of mass `≤ e^{-3βp}`) has probability `≤ e^{-β p}`. The measurability of `Φ t` and
`f t` is implicit in the paper (the particle flow and the classical solution are continuous);
without it the push-forward in `hlaw` may vanish and the statement fails. -/
theorem stopped_failure_prob_le {c M B : ℝ} {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin)
    {f : ℝ → Phase → ℝ} {N : ℕ} {Φ : ℝ → Config N → Config N}
    {G : Set (ℝ × Config N)} {s t β : ℝ} (hG : MeasurableSet G) (hβ : 1 ≤ β) (hst : s ≤ t)
    (hΦm : Measurable (Φ t)) (hfm : Measurable (f t))
    (hpos : ∀ u ∈ Set.Icc s t, ∀ z, 0 < f u z)
    (hlaw : ∀ u ∈ Set.Icc s t, (initialLaw fin N).map (Φ u) =
      volume.withDensity (fun Z => ENNReal.ofReal (jointDensity Φ fin u Z)))
    (hP : ∀ u ∈ Set.Icc s t,
      Measure.pi (fun _ : Fin N => vlasovMeasure f u) (Prod.mk u ⁻¹' G) ≤
        ENNReal.ofReal (Real.exp (-(3 * β * pScale N)))) :
    initialLaw fin N {Z₀ | logRatio Φ f fin s Z₀ ≤ β * pScale N ∧
        (∀ u ∈ Set.Icc s t, logRatio Φ f fin u Z₀ < 2 * β * pScale N) ∧
        (t, Φ t Z₀) ∈ G} ≤
      ENNReal.ofReal (Real.exp (-(β * pScale N))) := by
  sorry

end CoulombCutoff
