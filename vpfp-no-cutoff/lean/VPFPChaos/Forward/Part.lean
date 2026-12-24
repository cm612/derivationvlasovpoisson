module

public import VPFPChaos.Forward.Contraction
public import VPFPChaos.Forward.PartW1
public import VPFPChaos.Endgame.Assembly
public import VPFPChaos.Endgame.SolutionData
public import VPFPChaos.Setting.NoiseExists

/-! E7: the forward part `ForwardStatement`, from the entropy case statement, the dominance
`forward_dominate` and the contraction `forward_contraction`. -/

@[expose] public section

namespace VPFPChaos.Endgame

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open VPFPChaos
open scoped NNReal ENNReal

/-- **`forward_part_of`** (E7, item 3). The forward statement follows from the entropy case
statement. The extra hypothesis `hα : 0 < α` is needed by `solution_data` and is the same
hypothesis under which `main_statement_of` uses `ForwardStatement`; the conclusion is
`ForwardStatement` verbatim. -/
theorem forward_part_of (I : Interaction) (α Mα Λ : ℝ) (hα : 0 < α)
    (h : EntropyCaseStatement I α Mα Λ) : ForwardStatement I α Mα Λ := by
  obtain ⟨T0, hT0, hEC⟩ := h
  obtain ⟨T1, Cρ, Cℓ, hT1, _, hsd⟩ := solution_data I α Mα Λ hα
  refine ⟨min T0 T1, lt_min hT0 hT1, ?_⟩
  intro T hT hTle fIn hfI
  have hT0le : T ≤ T0 := le_trans hTle (min_le_left _ _)
  have hT1le : T ≤ T1 := le_trans hTle (min_le_right _ _)
  have hEP : EntropyCasePart I T fIn := hEC T hT hT0le fIn hfI
  haveI : IsProbabilityMeasure (initialMeasure fIn) :=
    ⟨by
      unfold initialMeasure
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact hfI.2.2.2.2.1⟩
  intro f E hf μ hprob hsym hent ν hν k hk hko ε hε
  obtain ⟨W, hW⟩ := exists_isWienerMeasure
  have hTV := (hEP f E hf W hW μ hprob hsym hent).2 k hk hko
  filter_upwards [(tendsto_order.1 hTV).2 ε hε] with N hN t ht
  haveI := hprob N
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

end VPFPChaos.Endgame
