module
public import RieszChaos.ProofsB.Cut.PathGeometry

public import RieszChaos.ProofsB.Cut.TubeActive
public import RieszChaos.ProofsB.Cut.ForestEstimate

@[expose] public section
namespace RieszChaos.ProofsB
open Filter Set MeasureTheory Function
open scoped ENNReal

theorem cut_path_tube_actual (D : CutTrial) (hg : SgcPath D.α D.T D.g)
    {n : ℕ} (hn : 0 < n) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ m : ℕ,
      ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (T : CutForest (N := N) ι m)
        (U : ι → Option ℝ) (e : κ × Bool ↪ ι) (i : κ → Fin N) (t : κ → ℝ),
      (∀ a b, T.parent (T.child (e (a,b))) = i a) →
      (∀ a, U (e (a,false)) = some (t a)) → (∀ a, U (e (a,true)) = none) →
      (∀ a, t a ∈ Icc (20 * signm D.row N) (signH D.row N)) →
      ∀ V ≥ 0, ∀ Z ∈ cut_chart_good D s N,
      (∀ k l, ‖velocity (Z k) - velocity (Z l)‖ ≤ V) →
      cut_tube_active D n s T U e Z ≤
        (∏ a, cut_tri_mixed_test D.row N (2 * (C * (1 + V)) + 1) 6 V
          (Z (i a),velocity (Z (T.child (e (a,false)))),velocity (Z (T.child (e (a,true)))))) *
        ∏ b, cut_forest_actual D n N s (T.child b) (T.parent (T.child b)) (U b) Z := by
  obtain ⟨C,hC,H⟩ := cut_path_tube_geometry D hg hn
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with N H
  intro s hs m ι κ _ _ T U e i t hp hj hk ht V hv Z hZ hvZ
  by_cases hz : cut_tube_active D n s T U e Z = 0
  · exact hz.le.trans bot_le
  refine mul_le_mul' (Finset.prod_le_prod fun a _ => ?_) le_rfl
  have hne (b) : T.child (e (a,b)) ≠ i a := by
    rw [← hp a b]
    exact fun h => (T.lower _ (T.active _)).ne (congrArg T.depth h.symm)
  have hkj : T.child (e (a,true)) ≠ T.child (e (a,false)) := by
    intro he
    have := e.injective (T.injective he)
    simp at this
  have hx := cut_tube_active_ne D n s T U e Z hz (e (a,false))
  have hy := cut_tube_active_ne D n s T U e Z hz (e (a,true))
  rw [hp,hj] at hx
  rw [hp,hk] at hy
  exact H s hs _ (ht a) _ _ _ Z (hne false).symm (mem_predictionIndexSet.mpr
    ⟨hne true,hkj⟩) hZ V hv hvZ hx hy

end RieszChaos.ProofsB
