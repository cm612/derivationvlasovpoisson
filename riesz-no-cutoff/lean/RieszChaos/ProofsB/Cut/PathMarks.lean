module

public import RieszChaos.ProofsB.Cut.PathEstimate
public import RieszChaos.ProofsB.Cut.PathTrial
public import RieszChaos.ProofsB.Cut.ForestMarked

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

def cut_path_envelope_at (D : CutTrial) : Prop :=
  ∃ (C : ℝ) (ν : Measure Pos), 0 ≤ C ∧ IsFiniteMeasure ν ∧
    ν ≤ ENNReal.ofReal C • (volume : Measure Pos) ∧
    ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Icc 0 D.T, vlasovMeasure (D.F N) s ≤ volume.prod ν

def cut_path_local_at (D : CutTrial) : Prop :=
  ∀ {η : ℝ}, 0 < η →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧ ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
    ∀ n : ℕ, 0 < n → ∀ (i j : Fin N) (Z : Config N), i ≠ j →
    Z ∈ cut_tri_good_marks D s N δ → ∀ u ∈ Icc 0 (signH D.row N),
    ENNReal.ofReal |cut_raw D n N s i j u Z| ≤ ENNReal.ofReal (C * (N : ℝ)^η) *
      cut_tree_radial (signRstar D.row N) D.row.d (cut_tree_position D n N s i j u Z)

theorem cut_path_marks_measurable (D : CutTrial) (hg : SgcPath D.α D.T D.g)
    (s : ℝ) (hs : s ∈ Icc 0 D.T) (N : ℕ) (δ : ℝ) :
    MeasurableSet (cut_tri_good_marks D s N δ) := by
  refine (cut_path_good_meas D.hα hg D.hχ D.hrow D.flow hs N).inter ?_
  have hcont : Continuous fun z : Phase => japaneseBracket z := by
    unfold japaneseBracket phaseNormSq
    fun_prop
  have hm (i : Fin N) : MeasurableSet {Z : Config N | japaneseBracket (Z i) < (N : ℝ)^δ} :=
    measurableSet_lt (hcont.measurable.comp (measurable_pi_apply i)) measurable_const
  rw [show {Z : Config N | ∀ i : Fin N, japaneseBracket (Z i) < (N : ℝ)^δ} =
    ⋂ i : Fin N, {Z : Config N | japaneseBracket (Z i) < (N : ℝ)^δ} by ext Z; simp]
  exact MeasurableSet.iInter hm

end RieszChaos.ProofsB
