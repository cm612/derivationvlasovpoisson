module

public import RieszChaos.ProofsB.Dense.CanonicalFlow

/-! # A universal fixed flow family for all perturbation parameters -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter
open scoped Topology

noncomputable def denseCanonicalNewton (N : ℕ) : ℝ→Config N→Config N :=
  Classical.choose (exists_rieszParticleFlow 2 (by norm_num [IsRieszExponent]) N)

theorem dense_canonical_newton_isFlow (N : ℕ) :
    IsRieszParticleFlow 2 (denseCanonicalNewton N) :=
  Classical.choose_spec (exists_rieszParticleFlow 2 (by norm_num [IsRieszExponent]) N)

noncomputable def denseCanonicalDatum (x : FixedDatumRaw) : FixedDatumRaw :=
  (fixedDatumInitial x,fixedDatumProfile x,denseCanonicalNewton)

theorem dense_canonical_datum_smooth {T : ℝ} {x : FixedDatumRaw}
    (hx : IsSmoothFixedDatum T x) : IsSmoothFixedDatum T (denseCanonicalDatum x) where
  toFixedDatumCore :=
    { hT := hx.hT
      initial_eq := hx.initial_eq
      positive := hx.positive
      classical := hx.classical
      mass_one := hx.mass_one
      field_boundedLipschitz := hx.field_boundedLipschitz
      score_boundedLipschitz := hx.score_boundedLipschitz
      flows := dense_canonical_newton_isFlow }
  contDiff_initial := hx.contDiff_initial
  contDiff_time := hx.contDiff_time
  rapid_decay := hx.rapid_decay

theorem dense_canonical_ratio_event {T : ℝ} {x : FixedDatumRaw}
    (hx : IsSmoothFixedDatum T x) {N k : ℕ} (hN : 2 ≤ N)
    (choice : FixedQChoice) (r t b : ℝ) :
    denseMarginalRatioEventProbability choice N k (denseCanonicalNewton N) (fixedDatumProfile x) r t b =
    denseMarginalRatioEventProbability choice N k (fixedDatumFlows x N) (fixedDatumProfile x) r t b := by
  let f := fixedDatumProfile x
  have hf : Measurable (f 0) := by
    change Measurable (fixedDatumProfile x 0)
    rw [hx.initial_eq]
    exact hx.contDiff_initial.continuous.measurable
  have he := dense_riesz_particle_law_unique (by norm_num) hN
    (dense_canonical_newton_isFlow N) (hx.flows N) hf t
  unfold denseMarginalRatioEventProbability
  split_ifs
  · unfold fixedMarginalLogLikelihood marginalLaw
    rw [he]
  · rfl

/-- The limit property transfers back to every allowed collision-set
totalisation. Counts below 2 have no effect along an increasing sequence. -/
theorem dense_canonical_subsequence_transfer {T : ℝ} {k : ℕ→ℕ} {r : ℕ→ℝ}
    {D : Set ℝ} {X : CbSmoothProfile→FixedDatumRaw} {u : CbSmoothProfile}
    (hx : IsSmoothFixedDatum T (X u))
    (h : CorDenseSubsequenceProperty T k r D (denseCanonicalDatum ∘ X) u) :
    CorDenseSubsequenceProperty T k r D X u := by
  obtain ⟨s,hs,hD,hAE⟩ := h
  have step (t : ℝ) (h : denseTendsToInfinityInProbability k r
      (denseCanonicalDatum ∘ X) u s t) : denseTendsToInfinityInProbability k r X u s t := by
    intro c b
    apply (h c b).congr'
    filter_upwards [hs.tendsto_atTop.eventually_ge_atTop 2] with j hj
    exact dense_canonical_ratio_event hx hj c _ t b
  exact ⟨s,hs,fun t ht=>step t (hD t ht),hAE.mono step⟩

end RieszChaos.ProofsB
