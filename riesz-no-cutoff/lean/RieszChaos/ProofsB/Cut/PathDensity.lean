module
public import RieszChaos.ProofsB.Cut.PathForest
public import RieszChaos.ProofsB.Cut.PathGood

public import RieszChaos.ProofsB.Cut.ForestInverse
public import RieszChaos.ProofsB.Cut.ForestSection
public import RieszChaos.ProofsB.Cut.TreeMetricChart

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal NNReal

theorem cut_path_forest_density (D : CutTrial) (hf : SgcPath D.α D.T D.g) (m : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ (ι : Type) [Fintype ι] (T : CutForest (N := N) ι m) (Z : Config N) (v : ι → Pos),
    ∀ U : ι → Option ℝ, (∀ a t, U a = some t → t ∈ Icc 0 (signH D.row N)) →
    let A := cut_forest_section T Z v
    let F := cut_forest_map D n N s T U A
    let G := A ⁻¹' cut_chart_good D s N
    ∀ (vol : Measure (ι → Pos)) [vol.IsAddHaarMeasure] (g : (ι → Pos) → ℝ≥0∞)
      (M : ℝ≥0∞), (∀ x ∈ G, g x ≤ M) →
    Measure.map F ((vol.withDensity g).restrict G) ≤
      (M * (2 * 4^m : ℝ≥0∞) ^ Module.finrank ℝ (ι → Pos)) • vol := by
  filter_upwards [cut_path_forest_inverse D hf m] with N H
  intro s hs n hn ι _ T Z v U hu A F G vol _ g M hg
  have hA : Measurable A := cut_forest_section_meas T Z v
  have hF : Measurable F := Measurable.of_eval fun a =>
    (cut_forest_edge_meas D n N s _ _ (U a)).comp hA
  have hG : MeasurableSet G :=
    (cut_path_good_meas D.hα hf D.hχ D.hrow D.flow hs N).preimage hA
  have hX (x) (a) : position (A x (T.child a)) = x a := by
    simp [A,cut_forest_section,cut_forest_replace_child,position]
  have hR (x y k) (hk : T.depth k = 0) : A x k = A y k := by
    simp [A,cut_forest_section,cut_forest_replace_root T _ _ k hk]
  have hI := H s hs n hn ι T A hX (cut_forest_section_velocity T Z v) hR U hu
  have h := cut_chart_map_le_of_coercive vol hG hF (K := 2*4^m) (by
    intro x hx y hy
    simpa [F] using hI x hx y hy) hg
  simpa [ENNReal.rpow_natCast] using h

end RieszChaos.ProofsB
