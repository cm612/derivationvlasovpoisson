module

public import VPFPChaos.Tracking.L.TimeZeroPointwise

/-!
# Block L: time-zero continuity of the reference field along trajectories

This file proves the time-zero continuity input of the lower bound in
`eq:track`: under `IsData`, for almost every datum `q` with respect to
`oneLaw fIn W`,
`E s (γ q s).1 → E 0 (q.1).1` as `s ↓ 0`.

The proof combines:

* the spatial-law pointwise convergence `E s x → E 0 x` for `μ`-almost every
  `x`, pulled back along the initial-position marginal `(q.1).1`;
* the uniform spatial Lipschitz bound `field_lip` to replace
  `(γ q s).1` by the fixed initial position `(q.1).1`;
* the continuity of the reference trajectory `γ q` on `[0,T]` and the identity
  `(γ q 0).1 = (q.1).1` from `IsRef.position`.
-/

@[expose] public section

namespace VPFPChaos.Tracking

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.X2

/-- **Time-zero continuity of the reference field along almost every reference
trajectory.**  Under `IsData`,
`∀ᵐ q ∂(oneLaw fIn W), Tendsto (fun s => E s (γ q s).1) (𝓝[>] 0) (𝓝 (E 0 (q.1).1))`. -/
theorem trkL_tz_timeZero_continuity
    (T C₀ m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (ν : ℝ) {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) :
    ∀ᵐ q ∂(oneLaw fIn W),
      Tendsto (fun s : ℝ => E s (γ q s).1) (𝓝[>] (0 : ℝ)) (𝓝 (E 0 (q.1).1)) := by
  set P : Measure (Phase × C(ℝ≥0, Pos)) := oneLaw fIn W with hP
  set μ : Measure Pos := trkL_spatialMeasure fIn with hμ
  have hT0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  have hWprob : IsProbabilityMeasure W := hdata.wiener.isProbabilityMeasure
  have hmap : P.map (fun q : Phase × C(ℝ≥0, Pos) => (q.1).1) = μ :=
    trkL_tz_map_initial_pos (fIn := fIn) (W := W) hWprob
  have hμ_ae : ∀ᵐ x : Pos ∂μ,
      Tendsto (fun s : ℝ => E s x) (𝓝[>] (0 : ℝ)) (𝓝 (E 0 x)) :=
    trkL_tz_E_ae_tendsto hT hm hκ hdata
  have hmap_ae : ∀ᵐ q ∂P,
      Tendsto (fun s : ℝ => E s (q.1).1) (𝓝[>] (0 : ℝ)) (𝓝 (E 0 (q.1).1)) := by
    have hmeas : AEMeasurable (fun q : Phase × C(ℝ≥0, Pos) => (q.1).1) P :=
      (measurable_fst.comp measurable_fst).aemeasurable
    have h := MeasureTheory.ae_of_ae_map (μ := P)
      (f := fun q : Phase × C(ℝ≥0, Pos) => (q.1).1) hmeas
      (p := fun x : Pos => Tendsto (fun s : ℝ => E s x) (𝓝[>] (0 : ℝ)) (𝓝 (E 0 x)))
      (by simpa [hmap] using hμ_ae)
    simpa using h
  filter_upwards [hdata.solves, hmap_ae] with q hq hxAe
  have hpos0 : (γ q 0).1 = (q.1).1 := by
    simpa using hq.position 0 hT0
  have hmem_nhds : Icc (0 : ℝ) T ∈ 𝓝[>] (0 : ℝ) := by
    apply mem_of_superset (Ioo_mem_nhdsGT hT)
    intro x hx
    exact ⟨hx.1.le, hx.2.le⟩
  have hle_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) T] (0 : ℝ) :=
    nhdsWithin_le_iff.mpr hmem_nhds
  have hcont0 : ContinuousWithinAt (fun s : ℝ => (γ q s).1) (Icc (0 : ℝ) T) 0 :=
    (continuous_fst.comp_continuousOn hq.continuousOn).continuousWithinAt hT0
  have hγtendsto : Tendsto (fun s : ℝ => (γ q s).1) (𝓝[>] (0 : ℝ)) (𝓝 ((q.1).1)) := by
    have h := hcont0.tendsto.mono_left hle_nhds
    simpa [hpos0] using h
  have hsub_tendsto : Tendsto (fun s : ℝ => (γ q s).1 - (q.1).1)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hγtendsto.sub_const (q.1).1
    simpa using h
  have hnorm_sub_tendsto : Tendsto (fun s : ℝ => ‖(γ q s).1 - (q.1).1‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hsub_tendsto.norm
  have hdist_tendsto : Tendsto (fun s : ℝ => C₀ * ‖(γ q s).1 - (q.1).1‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hnorm_sub_tendsto.const_mul C₀
  have hdiff_tendsto : Tendsto
      (fun s : ℝ => ‖E s (γ q s).1 - E s (q.1).1‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) ?_ hdist_tendsto
    filter_upwards [Ioo_mem_nhdsGT hT] with s hs
    exact hdata.field_lip s ⟨hs.1.le, hs.2.le⟩ (γ q s).1 (q.1).1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hxnorm : Tendsto (fun s : ℝ => ‖E s (q.1).1 - E 0 (q.1).1‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := (tendsto_iff_norm_sub_tendsto_zero.mp hxAe)
  have hsum_tendsto : Tendsto
      (fun s : ℝ => ‖E s (γ q s).1 - E s (q.1).1‖ + ‖E s (q.1).1 - E 0 (q.1).1‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hdiff_tendsto.add hxnorm
    simpa using h
  refine squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) ?_ hsum_tendsto
  refine Eventually.of_forall fun s => ?_
  have hEq : E s (γ q s).1 - E 0 (q.1).1
      = (E s (γ q s).1 - E s (q.1).1) + (E s (q.1).1 - E 0 (q.1).1) := by abel
  calc ‖E s (γ q s).1 - E 0 (q.1).1‖
      = ‖(E s (γ q s).1 - E s (q.1).1) + (E s (q.1).1 - E 0 (q.1).1)‖ :=
        congrArg norm hEq
    _ ≤ ‖E s (γ q s).1 - E s (q.1).1‖ + ‖E s (q.1).1 - E 0 (q.1).1‖ :=
        norm_add_le (E s (γ q s).1 - E s (q.1).1) (E s (q.1).1 - E 0 (q.1).1)

end VPFPChaos.Tracking
