module
public import RieszChaos.ProofsB.Cut.PathActual
public import RieszChaos.ProofsB.Cut.PathRestricted

public import RieszChaos.ProofsB.Cut.TubeActual
public import RieszChaos.ProofsB.Cut.TubeMixed

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Function
open scoped ENNReal

set_option maxHeartbeats 650000 in
theorem cut_path_tube_estimate (D : CutTrial) (hf : SgcPath D.α D.T D.g) (m : ℕ)
    {n : ℕ} (hn : 0 < n) :
    ∃ C ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
    ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (T : CutForest (N := N) ι m) (U : ι → Option ℝ),
    (∀ a t, U a = some t → t ∈ Icc 0 (signH D.row N)) →
    ∀ (e : κ × Bool ↪ ι) (i : κ → Fin N) (t : κ → ℝ),
    (∀ a, T.depth (i a) = 0) → (∀ a b, T.parent (T.child (e (a,b))) = i a) →
    (∀ a, U (e (a,false)) = some (t a)) → (∀ a, U (e (a,true)) = none) →
    (∀ a, t a ∈ Icc (20 * signm D.row N) (signH D.row N)) →
    ∀ V : ℝ, 0 ≤ V → ∀ (ν : Measure Pos) [IsFiniteMeasure ν] (c : ℝ≥0∞),
    vlasovMeasure (D.F N) s ≤ volume.prod ν → ν ≤ c • (volume : Measure Pos) →
    ∀ G ⊆ cut_chart_good D s N, MeasurableSet G →
    (∀ Z ∈ G, ∀ k l, ‖velocity (Z k) - velocity (Z l)‖ ≤ V) →
    ∀ S : Pos → ℝ≥0∞, Measurable S →
    (∀ Z ∈ G, ∀ i j : Fin N, i ≠ j → ∀ t ∈ Icc 0 (signH D.row N),
      ENNReal.ofReal |cut_raw D n N s i j t Z| ≤ S (cut_tree_position D n N s i j t Z)) →
    (∫⁻ Z in G, cut_tube_active D n s T U e Z
        ∂productLaw (D.F N) s N) ≤
      ((2 * 4^m : ℝ≥0∞) ^ Module.finrank ℝ (ι → Pos)) *
      ((∏ a ∈ cut_tube_leaves e, cut_forest_cost D.row N V c (ν univ) (∫⁻ y, S y) (U a)) *
        ∏ _a : κ, (∫⁻ y, S y) * cut_tube_cost D.row N (2 * (C * (1 + V)) + 1) 6 V c (ν univ)) := by
  obtain ⟨C,hC,HA⟩ := cut_path_tube_actual D hf hn
  refine ⟨C,hC,?_⟩
  filter_upwards [HA, cut_path_forest_restricted D hf m,eventually_ge_atTop (1:ℕ)] with N HA H hN
  intro s hs ι κ _ _ _ T U hu e i t hi hp hj hk ht V hv ν _ c hμ hν G hg hG hvel S hS hdom
  letI : IsProbabilityMeasure (vlasovMeasure (D.F N) s) :=
    D.prob N hN s ⟨hs.1,by linarith [hs.2]⟩
  have hm := cut_tube_active_meas D n s hN T U e
  refine cut_tube_mixed T U D.hrow hN hv (by positivity) (by norm_num) hμ hν hm hG
    (cut_forest_output_meas D n N s T U)
    (fun Z v => H s hs n hn ι T Z v U hu G hg) (fun _ => S) (fun _ => hS)
    (fun _ => ∫⁻ y, S y) (fun _ => le_rfl) e i hi (fun a => hp a true)
    (fun a => by rw [hj]; rfl) hk ?_
  intro Z hz
  refine (HA s hs m ι κ T U e i t hp hj hk ht V hv Z (hg hz) (hvel Z hz)).trans ?_
  refine mul_le_mul' le_rfl (Finset.prod_le_prod fun a _ => ?_)
  have hne : T.child a ≠ T.parent (T.child a) :=
    fun h => (T.lower _ (T.active a)).ne (congrArg T.depth h.symm)
  unfold cut_forest_output
  cases he : U a with
  | none =>
    simp only [cut_forest_actual,cut_forest_test,cut_forest_edge,
      cut_forest_switch_eq D.row N _ _ (hvel Z hz _ _)]
    exact le_of_eq (congrArg ENNReal.ofReal (cut_forest_switch_symm _ _ _ _))
  | some t => exact hdom Z hz _ _ hne t (hu a t he)

end RieszChaos.ProofsB
