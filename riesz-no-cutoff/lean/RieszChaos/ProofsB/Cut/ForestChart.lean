module

public import RieszChaos.ProofsB.Cut.ForestDepth
public import RieszChaos.ProofsB.Cut.ForestIncrement

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal NNReal

/-- A visit edge records its initial relative position. A prediction
edge records the relative position at the chosen offset. -/
noncomputable def cut_forest_edge (D : CutTrial) (n N : ℕ) (s : ℝ)
    (i j : Fin N) (u : Option ℝ) (Z : Config N) : Pos :=
  match u with
  | none => position (Z i) - position (Z j)
  | some t => cut_tree_position D n N s i j t Z

theorem cut_forest_edge_meas (D : CutTrial) (n N : ℕ) (s : ℝ)
    (i j : Fin N) (u : Option ℝ) : Measurable (cut_forest_edge D n N s i j u) := by
  cases u with
  | some t => exact cut_chart_Y_meas D n N s i j t
  | none =>
    have hπ (a : Fin N) : Measurable (fun Z : Config N => position (Z a)) :=
      measurable_fst.comp (measurable_pi_apply a)
    exact (hπ i).sub (hπ j)

theorem cut_forest_edge_increment (D : CutTrial) (hf : BaseProfile D.α D.T D.g)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ Z ∈ cut_chart_good D s N, ∀ W ∈ cut_chart_good D s N,
    (∀ k, velocity (Z k) = velocity (W k)) →
    ∀ δ : ℝ, 0 ≤ δ → (∀ k, ‖position (Z k) - position (W k)‖ ≤ δ) →
    ∀ i j : Fin N, i ≠ j → ∀ u : Option ℝ, (∀ t, u = some t → t ∈ Icc 0 (signH D.row N)) →
    let X := fun k => position (Z k) - position (W k)
    let Y := cut_forest_edge D n N s i j u
    ‖Y Z - Y W - (X i - X j)‖ ≤ 2 * η * δ := by
  filter_upwards [cut_forest_increment D hf hη] with N hN
  intro s hs n hn Z hz W hw hv δ hδ hx i j hij u hu X Y
  unfold Y
  cases u with
  | none =>
    simp only [cut_forest_edge,X]
    rw [show position (Z i) - position (Z j) - (position (W i) - position (W j)) =
      position (Z i) - position (W i) - (position (Z j) - position (W j)) by abel,
      sub_self,norm_zero]
    positivity
  | some u =>
    let P := fun k A => position (predictedPath D.α D.χ D.row D.flow.Φ n s N i j k u A)
    have H := hN s hs n hn Z hz W hw hv δ hδ hx i j hij
    have h1 := H i (Or.inl rfl) u (hu _ rfl)
    have h2 := H j (Or.inr rfl) u (hu _ rfl)
    change ‖P i Z - P j Z - (P i W - P j W) - (X i - X j)‖ ≤ _
    rw [show P i Z - P j Z - (P i W - P j W) - (X i - X j) =
        (P i Z - P i W - X i) - (P j Z - P j W - X j) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

end RieszChaos.ProofsB
