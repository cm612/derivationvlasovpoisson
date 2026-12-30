module

public import RieszChaos.ProofsB.SoftReverse.Sdvd0Stmt

/-! # V3 `sdvd_tail`: the tail clause of `RvsSoftInput` from `sdsb_tail` (prefix `sdvd_`)

`log ρ_N(t, S t Z₀) = Λ_t(Z₀)` (flow identity and `Real.log_exp`), so the particle law of
`{(1/40) log N < log ρ_N(t,·)}` is the initial-law measure of `{(1/40) log N < Λ_t}`, which is
contained in the event `{∃ u ∈ [0,T], (1/80) log N < Λ_u}` of `sdsb_tail`. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos

/-- **V3 `sdvd_tail`.** `SdvTailStmt` from the named input `SdvsbTailStmt` (sdsb_tail). -/
theorem sdvd_tail (hT : SdvsbTailStmt) : SdvTailStmt := by
  intro σ T0 χ B hσ0 hσ hT0 hχ
  obtain ⟨T₁, hT₁, hN⟩ := hT σ T0 χ B hσ0 hσ hT0 hχ
  refine ⟨T₁, hT₁, ?_⟩
  intro T hTpos hTT₁ hTT0 f fd h S C Φ hF η hη
  have hT' := hN T hTpos hTT₁ hTT0 f fd h S hF.1 η hη
  filter_upwards [hT', eventually_ge_atTop 1] with N hNb hN1
  intro t ht
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hTpos.le⟩
  have hD : SdyData C (softCutoffScale σ N) T χ (fd N) (Φ N) := hF.2 N hN1
  have hmeas : Measurable (sdvaRho (S N) (fd N) t) :=
    (sdva_density hD (hF.1 N) ht).1
  have hP : IsProbabilityMeasure (oneParticleMeasure (f 0)) := by
    have := hD.prob 0 h0
    rw [← h.same_initial N]
    exact this
  haveI : IsFiniteMeasure (initialProductLaw (f 0) N) := by
    unfold initialProductLaw productMeasure
    infer_instance
  have hA : MeasurableSet {Z : Config N | (1 / 40) * Real.log (N : ℝ)
      < Real.log (sdvaRho (S N) (fd N) t Z)} :=
    measurableSet_lt measurable_const hmeas.log
  have hSt : Measurable (S N t) := (hF.1 N).measurable t
  have hmap : particleLaw (S N) (f 0) t {Z : Config N | (1 / 40) * Real.log (N : ℝ)
      < Real.log (sdvaRho (S N) (fd N) t Z)}
      = initialProductLaw (f 0) N ((S N t) ⁻¹' {Z : Config N | (1 / 40) * Real.log (N : ℝ)
        < Real.log (sdvaRho (S N) (fd N) t Z)}) := by
    unfold particleLaw pushforwardLaw
    exact Measure.map_apply hSt hA
  have hsub : (S N t) ⁻¹' {Z : Config N | (1 / 40) * Real.log (N : ℝ)
        < Real.log (sdvaRho (S N) (fd N) t Z)}
      ⊆ {Z₀ : Config N | ∃ t' ∈ softTimeInterval T,
          (1 / 80) * Real.log N < pathLogRatio (S N) (fd N) (f 0) t' Z₀} := by
    intro Z₀ hZ
    refine ⟨t, ht, ?_⟩
    have hinv : S N (-t) (S N t Z₀) = Z₀ := by
      have := (hF.1 N).flow_add (-t) t Z₀
      rw [neg_add_cancel, (hF.1 N).zero] at this
      exact this.symm
    have hlog : Real.log (sdvaRho (S N) (fd N) t (S N t Z₀))
        = pathLogRatio (S N) (fd N) (f 0) t Z₀ := by
      unfold sdvaRho
      rw [hinv, Real.log_exp, h.same_initial N]
    have hZ' : (1 / 40) * Real.log (N : ℝ) < Real.log (sdvaRho (S N) (fd N) t (S N t Z₀)) := hZ
    rw [hlog] at hZ'
    have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
    linarith
  rw [hmap]
  calc (initialProductLaw (f 0) N ((S N t) ⁻¹' {Z : Config N | (1 / 40) * Real.log (N : ℝ)
        < Real.log (sdvaRho (S N) (fd N) t Z)})).toReal
      ≤ (initialProductLaw (f 0) N {Z₀ : Config N | ∃ t' ∈ softTimeInterval T,
          (1 / 80) * Real.log N < pathLogRatio (S N) (fd N) (f 0) t' Z₀}).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ ≤ η := hNb

end RieszChaos.ProofsB
