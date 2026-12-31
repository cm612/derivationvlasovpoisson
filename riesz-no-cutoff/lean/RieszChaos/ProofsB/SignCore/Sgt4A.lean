module

public import RieszChaos.ProofsB.SignCore.Sgt4AInv
public import RieszChaos.ProofsB.SignCore.Sgt4ADens
public import RieszChaos.ProofsB.Cut.PathTrial

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

theorem sgt_chart (D : CutTrial) (m : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ (ι : Type) [Fintype ι] (T : CutForest (N := N) ι m) (Z : Config N) (v : ι → Pos),
    ∀ U : ι → SgtPlace, (∀ a, (U a).ok (signH D.row N)) →
    ∀ G ⊆ cut_chart_good D s N,
    let A := cut_forest_section T Z v
    let F := fun Z a => sgtEdge D n N s (T.child a) (T.parent (T.child a)) Z (U a)
    Measurable F ∧ Measure.map (F ∘ A) (volume.restrict (A ⁻¹' G)) ≤
      ((2 * 4^m : ℝ≥0∞) ^ Module.finrank ℝ (ι → Pos)) • (volume : Measure (ι → Pos)) := by
  filter_upwards [sgt4a_inverse D (cut_path_trial D) m] with N H
  intro s hs n hn ι _ T Z v U hU G hG
  have hA : Measurable (cut_forest_section T Z v) := cut_forest_section_meas T Z v
  have hπ (a : Fin N) : Measurable (fun Z : Config N => position (Z a)) :=
    measurable_fst.comp (measurable_pi_apply a)
  have hm (p : SgtPlace) (i j : Fin N) :
      Measurable (fun Z : Config N => sgtEdge D n N s i j Z p) := by
    cases p with
    | start => exact (hπ i).sub (hπ j)
    | pred t => exact cut_chart_Y_meas D n N s i j t
    | indep t =>
      have hΦ : Measurable (fun p : (ℝ × ℝ) × Phase => D.flow.Φ p.1.1 p.1.2 p.2) :=
        D.flow.measurable
      have hI (k : Fin N) : Measurable (fun Z : Config N =>
          position (independentPath D.flow.Φ s t (Z k))) :=
        measurable_fst.comp (hΦ.comp ((measurable_const.prodMk measurable_const).prodMk
          (measurable_pi_apply k)))
      exact (hI i).sub (hI j)
  have hF : Measurable (fun Z : Config N => fun a =>
      sgtEdge D n N s (T.child a) (T.parent (T.child a)) Z (U a)) :=
    measurable_pi_iff.mpr (fun a => hm (U a) (T.child a) (T.parent (T.child a)))
  refine ⟨hF, ?_⟩
  let K : NNReal := 2 * 4 ^ m
  have hKr : (K : ℝ) = 2 * 4 ^ m := by simp [K]
  have hK : (K : ℝ≥0∞) = 2 * 4 ^ m := by simp [K]
  have hmain := sgt4a_map_le (volume : Measure (ι → Pos)) (G := cut_forest_section T Z v ⁻¹' G)
    (hF.comp hA) (K := K) (fun x hx y hy => by
      rw [hKr]
      exact H s hs n hn ι T (cut_forest_section T Z v) (fun x a => by
          simp [cut_forest_section, cut_forest_replace_child, position])
        (cut_forest_section_velocity T Z v)
        (fun x y k hk => by simp [cut_forest_section, cut_forest_replace_root T _ _ k hk])
        U hU x (hG hx) y (hG hy))
  rw [hK, ENNReal.rpow_natCast] at hmain
  exact hmain

end RieszChaos.ProofsB
