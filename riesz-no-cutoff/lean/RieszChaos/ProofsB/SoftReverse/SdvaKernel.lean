module

public import RieszChaos.ProofsB.SoftReverse.SdyReverse

/-! # The time-reversal kernel identity (prefix `sdva_`, item (1))

With `θ z = sdyFlip (Φ t₀ 0 z)`, the map `θ` pushes the Vlasov measure `μ = vlasovMeasure g 0` to
`μ̃ = vlasovMeasure (sdyRevG t₀ g) 0`, and the reversed linearised kernel satisfies
`W̃ s (θ z) (θ w) = - W (t₀ - s) z w` for `s ∈ [0,t₀]`. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

/-- The characteristic of the reversed data, evaluated at `θ z`, is the reflected characteristic
at time `t₀ - s`. -/
lemma sdva_revFlow {C d T t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) (ht : t₀ ≤ T) {s : ℝ} (hs : s ∈ softTimeInterval t₀) (z : Phase) :
    sdyRevΦ t₀ Φ s 0 (sdyFlip (Φ t₀ 0 z)) = sdyFlip (Φ (t₀ - s) 0 z) := by
  have hs0 : 0 ≤ s := hs.1
  have hst : s ≤ t₀ := hs.2
  have hm1 : t₀ - s ∈ softTimeInterval T := ⟨by linarith, by linarith⟩
  have hm2 : t₀ ∈ softTimeInterval T := ⟨by linarith [hs.1, hs.2], ht⟩
  have hm3 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, by linarith [hs.1, hs.2]⟩
  unfold sdyRevΦ
  rw [sdy_flip_flip, sub_zero, hD.frame.composition (t₀ - s) hm1 t₀ hm2 0 hm3 z]

/-- The velocity score of the reversed profile at the reflected point. -/
lemma sdva_kernel_pointwise {C d T t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ) (ht : t₀ ≤ T) {s : ℝ}
    (hs : s ∈ softTimeInterval t₀) (z w : Phase) :
    sdyW χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ) s (sdyFlip (Φ t₀ 0 z)) (sdyFlip (Φ t₀ 0 w))
      = -sdyW χ d g Φ (t₀ - s) z w := by
  unfold sdyW regularisedPulledBackKernel regularisedLinearisedKernel regularisedForceKernel
  rw [sdva_revFlow hD ht hs z, sdva_revFlow hD ht hs w, sdy_velocityScore_rev,
    sdy_regRieszField_rev]
  simp only [sdyFlip_position, sdy_flip_flip]
  rw [inner_neg_left]

/-- **Item (1).**  The map `θ z = sdyFlip (Φ t₀ 0 z)` pushes `vlasovMeasure g 0` to
`vlasovMeasure (sdyRevG t₀ g) 0`, and `W̃ s (θ z) (θ w) = - W (t₀ - s) z w` on `[0,t₀]`. -/
theorem sdva_kernel {C d T t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) (h0 : 0 < t₀) (ht : t₀ ≤ T) :
    Measure.map (fun z => sdyFlip (Φ t₀ 0 z)) (vlasovMeasure g 0)
        = vlasovMeasure (sdyRevG t₀ g) 0 ∧
      ∀ s ∈ softTimeInterval t₀, ∀ z w : Phase,
        sdyW χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ) s (sdyFlip (Φ t₀ 0 z)) (sdyFlip (Φ t₀ 0 w))
          = -sdyW χ d g Φ (t₀ - s) z w := by
  refine ⟨?_, fun s hs z w => sdva_kernel_pointwise hD ht hs z w⟩
  have hmem : t₀ ∈ softTimeInterval T := ⟨h0.le, ht⟩
  have hP := hD.frame.pushes_measure t₀ hmem
  calc Measure.map (fun z => sdyFlip (Φ t₀ 0 z)) (vlasovMeasure g 0)
      = Measure.map sdyFlip (Measure.map (Φ t₀ 0) (vlasovMeasure g 0)) :=
        (Measure.map_map sdyFlip_measurable hP.measurable).symm
    _ = Measure.map sdyFlip (vlasovMeasure g t₀) := by rw [hP.map_eq]
    _ = vlasovMeasure (sdyRevG t₀ g) 0 := by rw [sdy_vlasovMeasure_rev, sub_zero]

end RieszChaos.ProofsB
