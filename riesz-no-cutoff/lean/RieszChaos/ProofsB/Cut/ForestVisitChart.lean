module

public import RieszChaos.ProofsB.Cut.ForestDensity
public import RieszChaos.ProofsB.Cut.ForestVisitLaw

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter
open scoped ENNReal

noncomputable def cut_forest_output (D : CutTrial) (n N : ℕ) (s : ℝ)
    {ι : Type} {m : ℕ} (T : CutForest (N := N) ι m) (U : ι → Option ℝ)
    (Z : Config N) (a : ι) : Pos :=
  cut_forest_edge D n N s (T.child a) (T.parent (T.child a)) (U a) Z

theorem cut_forest_output_meas (D : CutTrial) (n N : ℕ) (s : ℝ)
    {ι : Type} {m : ℕ} (T : CutForest (N := N) ι m) (U : ι → Option ℝ) :
    Measurable (cut_forest_output D n N s T U) :=
  Measurable.of_eval fun a => cut_forest_edge_meas D n N s _ _ (U a)

theorem cut_forest_restricted (D : CutTrial) (hf : BaseProfile D.α D.T D.g) (m : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ (ι : Type) [Fintype ι] (T : CutForest (N := N) ι m) (Z : Config N) (v : ι → Pos),
    ∀ U : ι → Option ℝ, (∀ a t, U a = some t → t ∈ Icc 0 (signH D.row N)) →
    ∀ G ⊆ cut_chart_good D s N,
    let A := cut_forest_section T Z v
    let F := cut_forest_output D n N s T U
    Measure.map (F ∘ A) (volume.restrict (A ⁻¹' G)) ≤
      ((2 * 4^m : ℝ≥0∞) ^ Module.finrank ℝ (ι → Pos)) • (volume : Measure (ι → Pos)) := by
  filter_upwards [cut_forest_density D hf m] with N H
  intro s hs n hn ι _ T Z v U hu G hg A F
  have h := H s hs n hn ι T Z v U hu volume 1 1 (fun _ _ => le_rfl)
  have hm : Measurable (F ∘ A) :=
    (cut_forest_output_meas D n N s T U).comp (cut_forest_section_meas T Z v)
  refine (Measure.map_mono (Measure.restrict_mono (Set.preimage_mono (f := A) hg)
    (le_refl volume)) hm).trans ?_
  rw [withDensity_one,one_mul] at h
  exact h

def cut_visit_times {κ : Type} (u : ℝ) : Option κ → Option ℝ
  | none => some u
  | some _ => none

theorem cut_visit_output_leaf (D : CutTrial) (n N : ℕ) (s u : ℝ)
    {κ : Type} {i j : Fin N} (V : CutVisitLabels κ i j) (Z : Config N) (a : κ) :
    cut_forest_output D n N s (cut_visit_forest V) (cut_visit_times u) Z (some a) =
      position (Z (V.leaf a)) - position (Z (cut_visit_anchor V a)) := by
  change position (Z (V.leaf a)) - position (Z (cut_visit_parent V (V.leaf a))) = _
  rw [cut_visit_leaf_parent]
  rfl

theorem cut_visit_output_seed (D : CutTrial) (n N : ℕ) (s u : ℝ)
    {κ : Type} {i j : Fin N} (V : CutVisitLabels κ i j) (Z : Config N) :
    cut_forest_output D n N s (cut_visit_forest V) (cut_visit_times u) Z none =
      cut_tree_position D n N s i j u Z := by
  change cut_tree_position D n N s i (cut_visit_parent V i) u Z = _
  rw [cut_visit_seed_parent]

end RieszChaos.ProofsB
