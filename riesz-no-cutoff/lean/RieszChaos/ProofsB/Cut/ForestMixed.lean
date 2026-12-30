module

public import RieszChaos.ProofsB.Cut.ForestJoint
public import RieszChaos.ProofsB.Cut.ForestSwitch

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Function
open scoped ENNReal

noncomputable def cut_forest_test (r : ScalesRow) (N : ℕ) (V : ℝ)
    (S : Pos → ℝ≥0∞) (t : Option ℝ) (u v y : Pos) : ℝ≥0∞ :=
  match t with
  | none => cut_forest_switch r N V u v y
  | some _ => S y

noncomputable def cut_forest_cost (r : ScalesRow) (N : ℕ) (V : ℝ)
    (c L B : ℝ≥0∞) (t : Option ℝ) : ℝ≥0∞ :=
  match t with
  | none => ENNReal.ofReal (5400 * signM r N) * cut_forest_speed_cost r V c L
  | some _ => B * L

theorem cut_forest_mixed {N m : ℕ} {ι : Type} [Fintype ι] (T : CutForest (N := N) ι m)
    (U : ι → Option ℝ) {r : ScalesRow} (hr : IsSignScaleRow r)
    (hn : 1 ≤ N) {V : ℝ} (hv : 0 ≤ V)
    {μ : Measure Phase} [IsProbabilityMeasure μ] {ν : Measure Pos} [IsFiniteMeasure ν]
    (h : μ ≤ volume.prod ν) {c : ℝ≥0∞} (hν : ν ≤ c • (volume : Measure Pos))
    {L : Config N → ℝ≥0∞} (hL : Measurable L)
    {G : Set (Config N)} (hG : MeasurableSet G)
    {Y : Config N → (ι → Pos)} (hY : Measurable Y) {C : ℝ≥0∞}
    (hchart : ∀ Z v, let A := cut_forest_section T Z v
      Measure.map (Y ∘ A) (volume.restrict (A ⁻¹' G)) ≤ C • (volume : Measure (ι → Pos)))
    (S : Pos → ℝ≥0∞) (hs : Measurable S) {B : ℝ≥0∞} (hb : (∫⁻ y, S y) ≤ B)
    (hdom : ∀ z ∈ G, L z ≤ ∏ a, cut_forest_test r N V S (U a)
      (velocity (z (T.parent (T.child a)))) (velocity (z (T.child a))) (Y z a)) :
    (∫⁻ Z in G, L Z ∂productMeasure μ N) ≤
      C * ∏ a, cut_forest_cost r N V c (ν univ) B (U a) := by
  let q := ENNReal.ofReal (5400 * signM r N)
  let W := fun (a : ι) (u v : Pos) => match U a with
    | none => q * cut_forest_speed r N V (u-v)
    | some _ => B
  refine cut_forest_joint T h hL hG hY hchart (fun a => cut_forest_test r N V S (U a))
    ?_ hdom W ?_ ?_ (fun a => cut_forest_cost r N V c (ν univ) B (U a)) ?_
  · intro a u v
    cases U a
    · exact cut_forest_switch_meas r hn V u v
    · exact hs
  · intro a
    unfold W uncurry
    cases U a
    · exact measurable_const.mul ((cut_forest_speed_meas r N V).comp
        (measurable_fst.sub measurable_snd))
    · exact measurable_const
  · intro a u v
    unfold W
    cases U a
    · exact cut_forest_switch_integral hr hn V u v
    · exact hb
  · intro a u
    unfold W
    cases U a
    · have hm : Measurable (fun v => cut_forest_speed r N V (u-v)) :=
        (cut_forest_speed_meas r N V).comp (measurable_const.sub measurable_id)
      change (∫⁻ v, q * cut_forest_speed r N V (u-v) ∂ν) ≤ _
      rw [lintegral_const_mul _ hm]
      exact mul_le_mul' le_rfl (cut_forest_speed_integral hr hn ν hν hv u)
    · exact (lintegral_const B).le

end RieszChaos.ProofsB
