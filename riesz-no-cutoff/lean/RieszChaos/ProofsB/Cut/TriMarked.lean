module

public import RieszChaos.ProofsB.Cut.ChartSpatial

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory

/-- Intersect the one-row good set with the mark truncation. -/
def cut_tri_good_marks (D : CutTrial) (s : ℝ) (N : ℕ) (δ : ℝ) : Set (Config N) :=
  cut_chart_good D s N ∩ {Z | ∀ i : Fin N, japaneseBracket (Z i) < (N : ℝ)^δ}

theorem cut_tri_good_marks_measurable (D : CutTrial) (hg : BaseProfile D.α D.T D.g)
    (s : ℝ) (hs : s ∈ Icc 0 D.T) (N : ℕ) (δ : ℝ) :
    MeasurableSet (cut_tri_good_marks D s N δ) := by
  refine (cut_repeat_good_meas D.hα hg.toC2 D.hχ D.hrow D.flow hs N).inter ?_
  have hcont : Continuous fun z : Phase => japaneseBracket z := by
    unfold japaneseBracket phaseNormSq
    fun_prop
  have hm (i : Fin N) : MeasurableSet {Z : Config N | japaneseBracket (Z i) < (N : ℝ)^δ} :=
    measurableSet_lt (hcont.measurable.comp (measurable_pi_apply i)) measurable_const
  rw [show {Z : Config N | ∀ i : Fin N, japaneseBracket (Z i) < (N : ℝ)^δ} =
    ⋂ i : Fin N, {Z : Config N | japaneseBracket (Z i) < (N : ℝ)^δ} by ext Z; simp]
  exact MeasurableSet.iInter hm

/-- On the truncated mark set both full phase norms and pair speed norms
are bounded by the declared initial cutoff. -/
theorem cut_tri_good_mark_bounds (D : CutTrial) (s : ℝ) (N : ℕ) (δ : ℝ)
    (Z : Config N) (hZ : Z ∈ cut_tri_good_marks D s N δ) :
    (∀ i, ‖Z i‖ ≤ (N : ℝ)^δ) ∧
      (∀ i j, ‖velocity (Z i) - velocity (Z j)‖ ≤ 2 * (N : ℝ)^δ) := by
  have hbr (z : Phase) : ‖z‖ ≤ japaneseBracket z := by
    rw [← sq_le_sq₀ (norm_nonneg _) (japaneseBracket_pos z).le, japaneseBracket_sq, Prod.norm_def]
    have hpos : ‖z.1‖ ^ 2 ≤ 1 + phaseNormSq z := by
      unfold phaseNormSq
      nlinarith [sq_nonneg ‖z.2‖]
    have hvel : ‖z.2‖ ^ 2 ≤ 1 + phaseNormSq z := by
      unfold phaseNormSq
      nlinarith [sq_nonneg ‖z.1‖]
    rcases max_choice ‖z.1‖ ‖z.2‖ with h | h <;> rw [h] <;> assumption
  have h₀ (i : Fin N) := (hbr (Z i)).trans ((hZ.2 i).le)
  refine ⟨h₀,fun i j => (norm_sub_le _ _).trans ?_⟩
  have hv (l : Fin N) : ‖velocity (Z l)‖ ≤ (N : ℝ)^δ := by
    refine le_trans ?_ (h₀ l)
    rw [Prod.norm_def]
    exact le_max_right _ _
  exact (add_le_add (hv i) (hv j)).trans_eq (by ring)

end RieszChaos.ProofsB
