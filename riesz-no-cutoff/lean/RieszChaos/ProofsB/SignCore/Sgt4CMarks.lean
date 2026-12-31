module

public import RieszChaos.ProofsB.Cut.PathGood
public import RieszChaos.ProofsB.Cut.TriMarked

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

/-- The marked good set is measurable for every path-trial. -/
theorem sgt4c_marks_measurable (D : CutTrial) (hg : SgcPath D.α D.T D.g)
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

/-- On the marked set, every velocity is bounded by the power `N^δ`. -/
theorem sgt4c_velocity_le (D : CutTrial) (s : ℝ) {N : ℕ} {δ : ℝ} {Z : Config N}
    (hZ : Z ∈ cut_tri_good_marks D s N δ) (i : Fin N) :
    ‖velocity (Z i)‖ ≤ (N : ℝ)^δ := by
  have h := hZ.2 i
  unfold japaneseBracket phaseNormSq at h
  have hv : ‖velocity (Z i)‖ ≤ Real.sqrt (1 + (‖position (Z i)‖ ^ 2 + ‖velocity (Z i)‖ ^ 2)) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg ‖position (Z i)‖, norm_nonneg (position (Z i))]
  exact hv.trans h.le

end RieszChaos.ProofsB
