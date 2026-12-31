module
public import VPFPChaos.Tracking.L.TruncatedCoulomb
public import VPFPChaos.Tracking.L.InitialForce
public import VPFPChaos.Tracking.L.ActualTimeZero

/-!
# Block L: conditional time-zero reduction from uniform spatial density bounds

This file combines the truncated-Coulomb convergence lemma with the reference spatial laws
`trkL_refSpatialLaw fIn W γ s = (oneLaw fIn W).map (fun p => (γ p s).1)`.  The only input
kept explicit is a uniform density bound `trkL_densityBoundedBy M` for these laws on
`[0,T]`.  Under that bound we prove

* `E s x → E 0 x` for every fixed `x` as `s ↓ 0`;
* along almost every reference trajectory, `E s (γ q s).1 → E 0 (q.1).1`, which is the
  time-zero continuity input of `L/InitialForce.lean`.

The proof of the density bound from Part C / S2 is not repeated here.
-/

@[expose] public section

namespace VPFPChaos.Tracking

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- Under `IsData`, the time-`s` reference position is almost surely measurable. -/
lemma trkL_refPos_aemeasurable {T C₀ m κ ν : ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    AEMeasurable (fun p : Phase × C(ℝ≥0, Pos) => (γ p s).1) (oneLaw fIn W) :=
  measurable_fst.comp_aemeasurable (hdata.aemeasurable s hs)

/-- The reference spatial law at time `s ∈ [0,T]` is a probability measure. -/
lemma trkL_refSpatialLaw_isProbability {T C₀ m κ ν : ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    IsProbabilityMeasure (trkL_refSpatialLaw fIn W γ s) := by
  haveI hμ : IsProbabilityMeasure (initialMeasure fIn) :=
    trkL_initialMeasure_isProbabilityMeasure hdata.measurable hdata.nonneg hdata.mass
  haveI hW : IsProbabilityMeasure W := hdata.wiener.isProbabilityMeasure
  haveI hone : IsProbabilityMeasure (oneLaw fIn W) := by
    unfold oneLaw
    infer_instance
  constructor
  unfold trkL_refSpatialLaw
  rw [Measure.map_apply_of_aemeasurable (trkL_refPos_aemeasurable hdata hs)
    MeasurableSet.univ, preimage_univ, measure_univ]

/-- The reference spatial laws at time `s ∈ [0,T]` have finite mass. -/
lemma trkL_refSpatialLaw_isFiniteMeasure {T C₀ m κ ν : ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    IsFiniteMeasure (trkL_refSpatialLaw fIn W γ s) := by
  haveI : IsProbabilityMeasure (trkL_refSpatialLaw fIn W γ s) :=
    trkL_refSpatialLaw_isProbability hdata hs
  infer_instance

/-- **Weak convergence of the reference spatial laws.** For every continuous bounded test
function along the truncated kernel, the expectations under `trkL_refSpatialLaw` converge
as `s ↓ 0` to the time-zero value. -/
lemma trkL_refSpatialLaw_cutoffKernel_tendsto {T C₀ m κ ν : ℝ} (hT : 0 < T)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ) (x : Pos) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun s : ℝ => ∫ y, trkL_cutoffKernel x r y
        ∂(trkL_refSpatialLaw fIn W γ s)) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ y, trkL_cutoffKernel x r y
        ∂(trkL_refSpatialLaw fIn W γ 0))) := by
  haveI hμ : IsProbabilityMeasure (initialMeasure fIn) :=
    trkL_initialMeasure_isProbabilityMeasure hdata.measurable hdata.nonneg hdata.mass
  haveI hW : IsProbabilityMeasure W := hdata.wiener.isProbabilityMeasure
  haveI hone : IsProbabilityMeasure (oneLaw fIn W) := by
    unfold oneLaw
    infer_instance
  let g : Phase → Pos := fun z => trkL_cutoffKernel x r z.1
  have hg : Continuous g :=
    (trkL_cutoffKernel_continuous hr).comp continuous_fst
  have hmem : Set.Ioo (0 : ℝ) T ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hT
  have hT0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  have hle_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) T] (0 : ℝ) := by
    rw [nhdsWithin_le_iff]
    exact Filter.mem_of_superset hmem (fun s hs => ⟨hs.1.le, hs.2.le⟩)
  have hmeas_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun p : Phase × C(ℝ≥0, Pos) => g (γ p s)) (oneLaw fIn W) := by
    filter_upwards [hmem] with s hs
    have hsI : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le⟩
    exact (hg.measurable.comp_aemeasurable (hdata.aemeasurable s hsI)).aestronglyMeasurable
  have hbound : ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∀ᵐ p ∂(oneLaw fIn W), ‖g (γ p s)‖ ≤ C :=
    ⟨4 / r ^ 2, Filter.Eventually.of_forall fun s =>
      Filter.Eventually.of_forall fun p => trkL_cutoffKernel_norm_le_const hr (γ p s).1⟩
  have hlim : ∀ᵐ p ∂(oneLaw fIn W),
      Tendsto (fun s : ℝ => g (γ p s)) (𝓝[>] (0 : ℝ)) (𝓝 (g (γ p 0))) := by
    filter_upwards [hdata.solves] with p hp
    have hwithin : ContinuousWithinAt (γ p) (Icc (0 : ℝ) T) 0 :=
      hp.continuousOn.continuousWithinAt hT0
    have htend : Tendsto (fun s : ℝ => γ p s) (𝓝[>] (0 : ℝ)) (𝓝 (γ p 0)) :=
      hwithin.tendsto.mono_left hle_nhds
    exact (hg.tendsto (γ p 0)).comp htend
  have hDCT := tendsto_integral_filter_of_norm_le_const
    (μ := oneLaw fIn W) (l := 𝓝[>] (0 : ℝ))
    (F := fun s p => g (γ p s)) (f := fun p => g (γ p 0))
    hmeas_ev hbound hlim
  have hEq_event : (fun s : ℝ => ∫ p, g (γ p s) ∂(oneLaw fIn W)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun s : ℝ => ∫ y, trkL_cutoffKernel x r y ∂(trkL_refSpatialLaw fIn W γ s) := by
    filter_upwards [hmem] with s hs
    have hsI : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le⟩
    exact (integral_map (trkL_refPos_aemeasurable hdata hsI)
      (trkL_cutoffKernel_continuous hr).aestronglyMeasurable).symm
  have hLimEq : ∫ p, g (γ p 0) ∂(oneLaw fIn W)
      = ∫ y, trkL_cutoffKernel x r y ∂(trkL_refSpatialLaw fIn W γ 0) := by
    simpa [g, trkL_refSpatialLaw] using (integral_map
      (φ := fun p : Phase × C(ℝ≥0, Pos) => (γ p 0).1)
      (f := fun y : Pos => trkL_cutoffKernel x r y)
      (trkL_refPos_aemeasurable hdata hT0)
      (trkL_cutoffKernel_continuous hr).aestronglyMeasurable).symm
  have hDCT' : Tendsto (fun s : ℝ => ∫ p, g (γ p s) ∂(oneLaw fIn W))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ p, g (γ p 0) ∂(oneLaw fIn W))) := hDCT
  rw [hLimEq] at hDCT'
  exact hDCT'.congr' hEq_event

/-- **Fixed-position time-zero continuity of the reference field.** Under a uniform density
bound `M` for the reference spatial laws on `[0,T]`, `E s x → E 0 x` as `s ↓ 0` for every
`x : Pos`. -/
theorem trkL_field_tendsto_zero_of_density
    {T C₀ m κ ν : ℝ} (hT : 0 < T)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ)
    (M : ℝ) (hM : 0 ≤ M)
    (hdens : ∀ s ∈ Icc (0 : ℝ) T,
      trkL_densityBoundedBy M (trkL_refSpatialLaw fIn W γ s))
    (x : Pos) :
    Tendsto (fun s : ℝ => E s x) (𝓝[>] (0 : ℝ)) (𝓝 (E 0 x)) := by
  classical
  have hT0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  let ρ0 : Pos → ℝ := Classical.choose (hdens 0 hT0)
  have hρ0_spec : Measurable ρ0 ∧ (∀ y, 0 ≤ ρ0 y ∧ ρ0 y ≤ M) ∧
      trkL_refSpatialLaw fIn W γ 0 =
        volume.withDensity (fun y => ENNReal.ofReal (ρ0 y)) :=
    Classical.choose_spec (hdens 0 hT0)
  let ρs : ℝ → Pos → ℝ := fun s =>
    if hs : s ∈ Icc (0 : ℝ) T then Classical.choose (hdens s hs) else ρ0
  have hρs_spec : ∀ s (hs : s ∈ Icc (0 : ℝ) T), Measurable (ρs s) ∧
      (∀ y, 0 ≤ ρs s y ∧ ρs s y ≤ M) ∧
      trkL_refSpatialLaw fIn W γ s =
        volume.withDensity (fun y => ENNReal.ofReal (ρs s y)) := by
    intro s hs
    have hif : ρs s = Classical.choose (hdens s hs) := by
      unfold ρs
      rw [dif_pos hs]
    rw [hif]
    exact Classical.choose_spec (hdens s hs)
  let μs : ℝ → Measure Pos := fun s => trkL_refSpatialLaw fIn W γ s
  let μ0 : Measure Pos := trkL_refSpatialLaw fIn W γ 0
  have hmem : Set.Ioo (0 : ℝ) T ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hT
  have hρs_meas_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), Measurable (ρs s) := by
    filter_upwards [hmem] with s hs
    exact (hρs_spec s ⟨hs.1.le, hs.2.le⟩).1
  have hρs_le_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y, ρs s y ≤ M := by
    filter_upwards [hmem] with s hs
    intro y
    exact ((hρs_spec s ⟨hs.1.le, hs.2.le⟩).2.1 y).2
  have hμs_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      μs s = volume.withDensity (fun y => ENNReal.ofReal (ρs s y)) := by
    filter_upwards [hmem] with s hs
    exact (hρs_spec s ⟨hs.1.le, hs.2.le⟩).2.2
  have hfin_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsFiniteMeasure (μs s) := by
    filter_upwards [hmem] with s hs
    exact trkL_refSpatialLaw_isFiniteMeasure hdata ⟨hs.1.le, hs.2.le⟩
  have hfin0 : IsFiniteMeasure μ0 := trkL_refSpatialLaw_isFiniteMeasure hdata hT0
  have hconv := trkL_kernel_integral_tendsto_of_density
    (α := ℝ) (l := 𝓝[>] (0 : ℝ)) (μs := μs) (μ0 := μ0)
    (ρs := ρs) (ρ0 := ρ0) hM hρs_meas_ev hρs_le_ev hμs_ev
    hρ0_spec.1 (fun y => (hρ0_spec.2.1 y).2) hρ0_spec.2.2 hfin_ev hfin0 x ?_
  · have hEq_ev : (fun s : ℝ => ∫ y, kC (x - y) ∂μs s) =ᶠ[𝓝[>] (0 : ℝ)]
        fun s : ℝ => E s x := by
      filter_upwards [hmem] with s hs
      exact (hdata.field_eq s ⟨hs.1.le, hs.2.le⟩ x).symm
    have hLim : ∫ y, kC (x - y) ∂μ0 = E 0 x :=
      (hdata.field_eq 0 hT0 x).symm
    rw [hLim] at hconv
    exact hconv.congr' hEq_ev
  · intro r hr
    simpa [μs, μ0] using trkL_refSpatialLaw_cutoffKernel_tendsto hT hdata x hr

/-- **Time-zero continuity along almost every reference trajectory.** Under the uniform
density bound, `E s (γ q s).1 → E 0 (q.1).1` for almost every `q`.  This is exactly the
`hcont` hypothesis of `L/InitialForce.lean`. -/
theorem trkL_field_tendsto_zero_along_path_of_density
    {T C₀ m κ ν : ℝ} (hT : 0 < T)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hdata : IsData T C₀ m κ ν fIn W E γ)
    (M : ℝ) (hM : 0 ≤ M)
    (hdens : ∀ s ∈ Icc (0 : ℝ) T,
      trkL_densityBoundedBy M (trkL_refSpatialLaw fIn W γ s)) :
    ∀ᵐ q ∂(oneLaw fIn W),
      Tendsto (fun s : ℝ => E s (γ q s).1) (𝓝[>] (0 : ℝ)) (𝓝 (E 0 (q.1).1)) := by
  have hT0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  have hEx := trkL_field_tendsto_zero_of_density hT hdata M hM hdens
  have hC₀nonneg : 0 ≤ C₀ :=
    (norm_nonneg (E 0 0)).trans (hdata.field_le 0 hT0 0)
  have hmem : Set.Ioo (0 : ℝ) T ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hT
  have hle_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) T] (0 : ℝ) := by
    rw [nhdsWithin_le_iff]
    exact Filter.mem_of_superset hmem (fun s hs => ⟨hs.1.le, hs.2.le⟩)
  filter_upwards [hdata.solves] with q hq
  have hwithin : ContinuousWithinAt (γ q) (Icc (0 : ℝ) T) 0 :=
    hq.continuousOn.continuousWithinAt hT0
  have hgamma_tend : Tendsto (fun s : ℝ => γ q s) (𝓝[>] (0 : ℝ)) (𝓝 (γ q 0)) :=
    hwithin.tendsto.mono_left hle_nhds
  have hpos_tend : Tendsto (fun s : ℝ => (γ q s).1) (𝓝[>] (0 : ℝ)) (𝓝 (γ q 0).1) :=
    (continuous_fst.tendsto (γ q 0)).comp hgamma_tend
  have hq0 : (γ q 0).1 = (q.1).1 := by
    have hp := hq.position 0 hT0
    simpa using hp
  have hγ_to_q : Tendsto (fun s : ℝ => (γ q s).1) (𝓝[>] (0 : ℝ)) (𝓝 (q.1).1) := by
    simpa [hq0] using hpos_tend
  have hnorm_tend : Tendsto (fun s : ℝ => ‖(γ q s).1 - (q.1).1‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℝ => (q.1).1) (𝓝[>] (0 : ℝ)) (𝓝 (q.1).1) :=
      tendsto_const_nhds
    have hsub := (hγ_to_q.sub hconst).norm
    simpa using hsub
  have hmul_tend : Tendsto (fun s : ℝ => C₀ * ‖(γ q s).1 - (q.1).1‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := hnorm_tend.const_mul C₀
    simpa using h
  have hlip_tend : Tendsto (fun s : ℝ => E s (γ q s).1 - E s (q.1).1)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hev := Metric.tendsto_nhds.mp hmul_tend ε hε
    filter_upwards [hev, hmem] with s hs hsmem
    have hsI : s ∈ Icc (0 : ℝ) T := ⟨hsmem.1.le, hsmem.2.le⟩
    have hbound : ‖E s (γ q s).1 - E s (q.1).1‖
        ≤ C₀ * ‖(γ q s).1 - (q.1).1‖ :=
      hdata.field_lip s hsI (γ q s).1 (q.1).1
    have hnn : 0 ≤ C₀ * ‖(γ q s).1 - (q.1).1‖ :=
      mul_nonneg hC₀nonneg (norm_nonneg _)
    have hs' : C₀ * ‖(γ q s).1 - (q.1).1‖ < ε := by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hs
    rw [dist_eq_norm, sub_zero]
    exact lt_of_le_of_lt hbound hs'
  have hsum := hlip_tend.add (hEx (q.1).1)
  have hfun : (fun s : ℝ => (E s (γ q s).1 - E s (q.1).1) + E s (q.1).1)
      = fun s : ℝ => E s (γ q s).1 := by
    funext s
    abel
  rw [hfun] at hsum
  simpa using hsum

/-- The exact `hcont_all` input of `M7/LowerClaim.lean`, reduced to a uniform density
bound for the reference spatial laws on every `IsData` instance. -/
theorem trkL_cont_all_of_uniform_density
    (hdens_all : ∀ (T C₀ m κ : ℝ), 0 < T → 3 < m → 0 < κ →
      ∀ (ν : ℝ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
        (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
        IsData T C₀ m κ ν fIn W E γ →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (0 : ℝ) T,
          trkL_densityBoundedBy M (trkL_refSpatialLaw fIn W γ s)) :
    ∀ (T C₀ m κ : ℝ), 0 < T → 3 < m → 0 < κ →
      ∀ (ν : ℝ) (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
        (E : ℝ → Pos → Pos) (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
        IsData T C₀ m κ ν fIn W E γ →
        ∀ᵐ q ∂(oneLaw fIn W),
          Tendsto (fun s : ℝ => E s (γ q s).1) (𝓝[>] (0 : ℝ)) (𝓝 (E 0 (q.1).1)) := by
  intro T C₀ m κ hT hm hκ ν fIn W E γ hdata
  obtain ⟨M, hM, hdens⟩ := hdens_all T C₀ m κ hT hm hκ ν fIn W E γ hdata
  exact trkL_field_tendsto_zero_along_path_of_density hT hdata M hM hdens

end VPFPChaos.Tracking
