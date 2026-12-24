module

public import VPFPChaos.Remark3.Defs
public import VPFPChaos.Forward.Part
public import VPFPChaos.Endgame.EntropyRange
public import VPFPChaos.Endgame.PathBound
public import VPFPChaos.Stops.Angular
public import VPFPChaos.Occupation.GeneratorBound

/-! # The forward equation in the range `k = o(N^{1/3})` (Remark 3, companion note L189-190)

`forward_range_part_of` is the proof of `forward_part_of` (`Forward/Part.lean`) with `EntropyRangePart` in place of
`EntropyCasePart`; `forward_range_part` removes the conditional hypothesis by the path bound, as in the proof of
`occupation_claim` (`Endgame/Final.lean`). -/

@[expose] public section

namespace VPFPChaos.Remark3

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open VPFPChaos VPFPChaos.Endgame
open scoped NNReal ENNReal

/-- The forward range statement from the range statement of the entropy case (conditional, as
`entropy_range_part_of`). -/
theorem forward_range_part_of (I : Interaction) (α Mα Λ : ℝ) (hα : 0 < α)
    (h : EntropyRangeStatement I α Mα Λ) : ForwardRangeStatement I α Mα Λ := by
  obtain ⟨T0, hT0, hEC⟩ := h
  obtain ⟨T1, Cρ, Cℓ, hT1, _, hsd⟩ := solution_data I α Mα Λ hα
  refine ⟨min T0 T1, lt_min hT0 hT1, ?_⟩
  intro T hT hTle fIn hfI
  have hT0le : T ≤ T0 := le_trans hTle (min_le_left _ _)
  have hT1le : T ≤ T1 := le_trans hTle (min_le_right _ _)
  have hEP : EntropyRangePart I T fIn := hEC T hT hT0le fIn hfI
  have : IsProbabilityMeasure (initialMeasure fIn) :=
    ⟨by
      unfold initialMeasure
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact hfI.2.2.2.2.1⟩
  intro f E hf μ hprob hsym hent ν hν k hk hko ε hε
  obtain ⟨W, hW⟩ := exists_isWienerMeasure
  have hTV := hEP f E hf W hW μ hprob hsym hent k hk hko
  filter_upwards [(tendsto_order.1 hTV).2 ε hε] with N hN t ht
  have := hprob N
  have hst : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal _ ht.1
  have hsT : t.toNNReal ≤ T := by
    rw [← NNReal.coe_le_coe, hst]
    exact ht.2
  have hmarg : ∀ u ∈ Icc (0 : ℝ) T, margAt I T fIn (canonicalField I f) W u = f u :=
    fun u hu => (hsd T hT hT1le fIn hfI f E hf).2.2.2.2 W hW u hu
  have key := forward_contraction I T (μ N) (ν N) (hν N) W hW fIn f hmarg (k N) (hk N)
    t.toNNReal hsT (forward_dominate I T (μ N) (ν N) (hν N) W hW t.toNNReal hsT)
  rw [hst] at key
  exact key.trans hN.le

/-- **The forward range part** (unconditional): the path bound `path_bound_part` gives the entropy range
statement, which gives `ForwardRangeStatement`. -/
theorem forward_range_part (I : Interaction) (α Mα Λ : ℝ) (hα : 0 < α) :
    ForwardRangeStatement I α Mα Λ :=
  forward_range_part_of I α Mα Λ hα
    (entropy_range_part_of I α Mα Λ (path_bound_part I angular_holds occStar_holds α Mα Λ hα))

end VPFPChaos.Remark3
