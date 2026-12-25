module

public import RieszChaos.ProofsB.Dense.ActualMarginalAffinity

/-! # Clipped rescaled marginal affinities dominate the likelihood events -/

@[expose] public section
namespace RieszChaos
open Filter MeasureTheory
open scoped Topology

noncomputable def denseProfileAffinity (k : ℕ → ℕ) (X : CbSmoothProfile → FixedDatumRaw)
    (u : CbSmoothProfile) (N : ℕ) (choice : FixedQChoice) (t : ℝ) : ℝ :=
  denseActualMarginalAffinity choice N (k N) (fixedDatumFlows (X u) N) (fixedDatumProfile (X u)) t

theorem dense_profile_affinity_nonneg (k : ℕ→ℕ) (X : CbSmoothProfile → FixedDatumRaw)
    (u : CbSmoothProfile) (N : ℕ) (choice : FixedQChoice) (t : ℝ) :
    0 ≤ denseProfileAffinity k X u N choice t := by
  unfold denseProfileAffinity denseActualMarginalAffinity
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

theorem dense_event_le_clipped_affinity {M N k : ℕ} {T t r b j : ℝ} {x : FixedDatumRaw}
    (hx : IsFiniteFixedDatum M T x) (hN : 1 ≤ N) (hk : k ≤ N)
    (ht : t ∈ fixedTimeInterval T) (hr : 0 < r) (hb : b/2 ≤ j) (choice : FixedQChoice) :
    denseMarginalRatioEventProbability choice N k (fixedDatumFlows x N) (fixedDatumProfile x) r t b
      ≤ min 1 (Real.exp (j*r) *
        denseActualMarginalAffinity choice N k (fixedDatumFlows x N) (fixedDatumProfile x) t) := by
  let S := fixedDatumFlows x N
  let f := fixedDatumProfile x
  letI : IsProbabilityMeasure (particleLaw S (f 0) t) := hx.particleLaw_isProbability_profile N t
  letI := isProbabilityMeasure_marginalLaw hk S (f 0) t
  refine le_min (denseMarginalRatioEventProbability_le_one hk r t b) ?_
  refine (dense_marginal_ratio_le_actual_affinity hx hN hk ht hr choice b).trans ?_
  apply mul_le_mul_of_nonneg_right
  · apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hb hr.le
    linarith
  · unfold denseActualMarginalAffinity
    rw [dite_eq_left hk]
    exact ENNReal.toReal_nonneg

/-- No measurability of the likelihood-event family is needed for this
pointwise squeeze: joint measurability can be proved on the affinity side. -/
theorem dense_events_tendsto_from_clips
    {T : ℝ} (k : ℕ→ℕ) (r : ℕ→ℝ) (X : CbSmoothProfile → FixedDatumRaw)
    (u : CbSmoothProfile) (hx : IsSmoothFixedDatum T (X u))
    (s j : ℕ→ℕ) (hs : StrictMono s) (hj : StrictMono j)
    (hk : ∀ N, k N≤N) (hr : ∀ᶠ N in atTop, 0 < r N)
    (choice : FixedQChoice) {t : ℝ} (ht : t∈fixedTimeInterval T)
    (h : Tendsto (fun q : ℕ => min 1
      (Real.exp ((j q : ℝ)*r (s q)) * denseProfileAffinity k X u (s q) choice t))
      atTop (𝓝 0)) (b : ℝ) :
    Tendsto (fun q => denseMarginalRatioEventProbability choice (s q) (k (s q))
      (fixedDatumFlows (X u) (s q)) (fixedDatumProfile (X u)) (r (s q)) t b) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun q =>
    denseMarginalRatioEventProbability_nonneg choice _ _ _ _ _ _ _) ?_ h
  filter_upwards [hs.tendsto_atTop.eventually_ge_atTop (1:ℕ),hs.tendsto_atTop.eventually hr,
    (tendsto_natCast_atTop_atTop.comp hj.tendsto_atTop).eventually_ge_atTop (b/2)]
      with q hN hR hB
  exact dense_event_le_clipped_affinity (hx.toFinite 6) hN (hk (s q)) ht hR hB choice

end RieszChaos
