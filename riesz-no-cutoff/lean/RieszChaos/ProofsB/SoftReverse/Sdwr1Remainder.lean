module

public import RieszChaos.ProofsB.SoftReverse.SdwrStmt
public import RieszChaos.ProofsB.SoftReverse.Sdme8Fwd
public import RieszChaos.ProofsB.SoftReverse.Sdvd3Core
public import RieszChaos.ProofsB.SoftReverse.Sdsb3Family

/-! # R1 `sdwr_remainder`: the remainder of the likelihood tends to `0` in probability (prefix `sdwr_`)

On `{∀ t ∈ [0,T], Λ_t < γ log N}` the deviation bound `sdme_dev` (with `η = ε`) applies; the complement
`{∃ t, γ log N ≤ Λ_t}` has vanishing probability by `sdme_nostop`. The bound of `sdme_dev` tends to `0`
by `sdsb_family_tendsto`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

/-- **R1 `sdwr_remainder`.** Family form of the remainder of the likelihood (see `SdwrRemStmt`). -/
theorem sdwr_remainder (hSup : SdvSupStmt) : SdwrRemStmt := by
  intro σ hσ0 hσ χ C C₁ hC₁
  obtain ⟨T₁, hT₁, hNo⟩ := sdme_nostop σ hσ0 hσ χ C C₁ hC₁ hSup
  refine ⟨T₁, hT₁, fun T hT hTT₁ fd Φ S O hD hS hcont ε hε => ?_⟩
  obtain ⟨K, hK0, hK⟩ := sdme_dev C C₁ hC₁ hSup
  have hTail := hNo T hT hTT₁ fd Φ S O hD hS hcont
  have hfam := sdsb_family_tendsto σ hσ0 hσ T K ε hT.le hK0 hε
  have hsum := hTail.add (ENNReal.tendsto_ofReal hfam)
  rw [zero_add, ENNReal.ofReal_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hsub : {Z : Config N | ∃ t ∈ softTimeInterval T,
        ε < |pathLogRatio (S N) (fd N) (fd N 0) t Z
          - pairKernelAverage (fun z w => -(O N).P 0 t z w) Z
          - RieszChaos.m (A_t_R (O N).U t)|}
      ⊆ {Z : Config N | ∃ t ∈ softTimeInterval T,
          min ((1 - 3 * σ) / 4) (1 / 80) * Real.log N ≤ pathLogRatio (S N) (fd N) (fd N 0) t Z}
        ∪ {Z : Config N | ∃ t ∈ softTimeInterval T,
          (∀ u ∈ Icc 0 t, pathLogRatio (S N) (fd N) (fd N 0) u Z
              ≤ min ((1 - 3 * σ) / 4) (1 / 80) * Real.log N) ∧
          ε < |pathLogRatio (S N) (fd N) (fd N 0) t Z
            - pairKernelAverage (fun z w => -(O N).P 0 t z w) Z
            - RieszChaos.m (A_t_R (O N).U t)|} := by
    rintro Z ⟨t, ht, hεt⟩
    by_cases h : ∃ u ∈ softTimeInterval T,
        min ((1 - 3 * σ) / 4) (1 / 80) * Real.log N ≤ pathLogRatio (S N) (fd N) (fd N 0) u Z
    · exact Or.inl h
    · right
      push_neg at h
      exact ⟨t, ht, fun u hu => (h u ⟨hu.1, hu.2.trans ht.2⟩).le, hεt⟩
  have hdev := hK (softCutoffScale σ N) T χ (fd N) (Φ N) (hD N hN) (O N) N
    (S N) (min ((1 - 3 * σ) / 4) (1 / 80)) ε (hS N) hN hε
  calc initialProductLaw (fd N 0) N {Z : Config N | ∃ t ∈ softTimeInterval T,
          ε < |pathLogRatio (S N) (fd N) (fd N 0) t Z
            - pairKernelAverage (fun z w => -(O N).P 0 t z w) Z
            - RieszChaos.m (A_t_R (O N).U t)|}
      ≤ initialProductLaw (fd N 0) N
          ({Z : Config N | ∃ t ∈ softTimeInterval T,
            min ((1 - 3 * σ) / 4) (1 / 80) * Real.log N ≤ pathLogRatio (S N) (fd N) (fd N 0) t Z}
          ∪ {Z : Config N | ∃ t ∈ softTimeInterval T,
            (∀ u ∈ Icc 0 t, pathLogRatio (S N) (fd N) (fd N 0) u Z
                ≤ min ((1 - 3 * σ) / 4) (1 / 80) * Real.log N) ∧
            ε < |pathLogRatio (S N) (fd N) (fd N 0) t Z
              - pairKernelAverage (fun z w => -(O N).P 0 t z w) Z
              - RieszChaos.m (A_t_R (O N).U t)|}) := measure_mono hsub
    _ ≤ initialProductLaw (fd N 0) N {Z : Config N | ∃ t ∈ softTimeInterval T,
            min ((1 - 3 * σ) / 4) (1 / 80) * Real.log N ≤ pathLogRatio (S N) (fd N) (fd N 0) t Z}
        + initialProductLaw (fd N 0) N {Z : Config N | ∃ t ∈ softTimeInterval T,
            (∀ u ∈ Icc 0 t, pathLogRatio (S N) (fd N) (fd N 0) u Z
                ≤ min ((1 - 3 * σ) / 4) (1 / 80) * Real.log N) ∧
            ε < |pathLogRatio (S N) (fd N) (fd N 0) t Z
              - pairKernelAverage (fun z w => -(O N).P 0 t z w) Z
              - RieszChaos.m (A_t_R (O N).U t)|} := measure_union_le _ _
    _ ≤ _ := add_le_add le_rfl hdev

end RieszChaos.ProofsB
