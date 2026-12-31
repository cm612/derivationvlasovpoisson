module
public import RieszChaos.ProofsB.Cut.PathDensity
public import RieszChaos.ProofsB.Cut.ForestVisitChart

public import RieszChaos.ProofsB.Cut.ForestDensity
public import RieszChaos.ProofsB.Cut.ForestVisitLaw

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Function
open scoped Topology ENNReal

theorem cut_path_forest_restricted (D : CutTrial) (hf : SgcPath D.α D.T D.g) (m : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ (ι : Type) [Fintype ι] (T : CutForest (N := N) ι m) (Z : Config N) (v : ι → Pos),
    ∀ U : ι → Option ℝ, (∀ a t, U a = some t → t ∈ Icc 0 (signH D.row N)) →
    ∀ G ⊆ cut_chart_good D s N,
    let A := cut_forest_section T Z v
    let F := cut_forest_output D n N s T U
    Measure.map (F ∘ A) (volume.restrict (A ⁻¹' G)) ≤
      ((2 * 4^m : ℝ≥0∞) ^ Module.finrank ℝ (ι → Pos)) • (volume : Measure (ι → Pos)) := by
  filter_upwards [cut_path_forest_density D hf m] with N H
  intro s hs n hn ι _ T Z v U hu G hg A F
  have h := H s hs n hn ι T Z v U hu volume 1 1 (fun _ _ => le_rfl)
  have hm : Measurable (F ∘ A) :=
    (cut_forest_output_meas D n N s T U).comp (cut_forest_section_meas T Z v)
  refine (Measure.map_mono (Measure.restrict_mono (Set.preimage_mono (f := A) hg)
    (le_refl volume)) hm).trans ?_
  rw [withDensity_one,one_mul] at h
  exact h

end RieszChaos.ProofsB
