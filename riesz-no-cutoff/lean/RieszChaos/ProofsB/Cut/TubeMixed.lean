module

public import RieszChaos.ProofsB.Cut.TubeGroup
public import RieszChaos.ProofsB.Cut.TubeCost
public import RieszChaos.ProofsB.Cut.ForestMixed

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Function
open scoped ENNReal

theorem cut_tube_speed {r : ScalesRow} {N : ℕ} (hn : 1 ≤ N) (V : ℝ) (z : Phase) (v : Pos) :
    ENNReal.ofReal (5400 * signM r N) * cut_forest_speed r N V (velocity z - v) ≤
      cut_tube_visit r N z v := by
  unfold cut_forest_speed cut_tube_visit
  split
  · have hm : 0 ≤ 5400 * signM r N := by
      have := signm_pos r hn
      unfold signM
      positivity
    rw [← ENNReal.ofReal_mul hm, mul_comm (1 + ‖velocity z - v‖), ← mul_assoc]
  · simp

set_option maxHeartbeats 600000 in
theorem cut_tube_mixed {N m : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (T : CutForest (N := N) ι m) (U : ι → Option ℝ) {r : ScalesRow} (hr : IsSignScaleRow r)
    (hn : 1 ≤ N) {V A D : ℝ} (hv : 0 ≤ V) (ha : 0 < A) (hd : 0 ≤ D)
    {μ : Measure Phase} [IsProbabilityMeasure μ] {ν : Measure Pos} [IsFiniteMeasure ν]
    (h : μ ≤ volume.prod ν) {c : ℝ≥0∞} (hν : ν ≤ c • (volume : Measure Pos))
    {L : Config N → ℝ≥0∞} (hL : Measurable L)
    {G : Set (Config N)} (hG : MeasurableSet G)
    {Y : Config N → (ι → Pos)} (hY : Measurable Y) {C : ℝ≥0∞}
    (hchart : ∀ Z v, let R := cut_forest_section T Z v
      Measure.map (Y ∘ R) (volume.restrict (R ⁻¹' G)) ≤ C • (volume : Measure (ι → Pos)))
    (S : ι → Pos → ℝ≥0∞) (hs : ∀ b, Measurable (S b))
    (B : ι → ℝ≥0∞) (hb : ∀ b, (∫⁻ y, S b y) ≤ B b)
    (e : κ × Bool ↪ ι) (i : κ → Fin N) (hi : ∀ a, T.depth (i a) = 0)
    (hk : ∀ a, T.parent (T.child (e (a,true))) = i a)
    (hj : ∀ a, (U (e (a,false))).isSome) (hw : ∀ a, U (e (a,true)) = none)
    (hdom : ∀ z ∈ G, L z ≤
      (∏ a, cut_tri_mixed_test r N A D V (z (i a),velocity (z (T.child (e (a,false)))),
        velocity (z (T.child (e (a,true)))))) *
      ∏ b, cut_forest_test r N V (S b) (U b)
        (velocity (z (T.parent (T.child b)))) (velocity (z (T.child b))) (Y z b)) :
    (∫⁻ Z in G, L Z ∂productMeasure μ N) ≤ C *
      ((∏ b ∈ cut_tube_leaves e, cut_forest_cost r N V c (ν univ) (B b) (U b)) *
        ∏ a, B (e (a,false)) * cut_tube_cost r N A D V c (ν univ)) := by
  let q := ENNReal.ofReal (5400 * signM r N)
  let W := fun (a : ι) (u v : Pos) => match U a with
    | none => q * cut_forest_speed r N V (u-v)
    | some _ => B a
  let P := fun Z v a => cut_forest_v T Z v (T.parent (T.child a))
  let J := fun (Z : Config N) (v : ι → Pos) a =>
    cut_tri_mixed_test r N A D V (Z (i a),v (e (a,false)),v (e (a,true)))
  let w := fun Z v a => cut_forest_test r N V (S a) (U a) (P Z v a) (v a)
  have hm (Z : Config N) (a : κ) : Measurable (cut_tube_test r N A D V (Z (i a))) := by
    have hpair : Measurable (fun p : Pos × Pos => (Z (i a),p)) :=
      measurable_const.prodMk measurable_id
    have hh := (cut_tube_meas r hn A D V).comp hpair
    exact hh
  refine cut_tube_joint T h hL hG hY hchart e (fun Z v => ∏ a, J Z v a) w ?_ ?_
    (fun Z a p => B (e (a,false)) * cut_tube_test r N A D V (Z (i a)) p)
    (fun Z a => measurable_const.mul (hm Z a))
    (fun a => B (e (a,false)) * cut_tube_cost r N A D V c (ν univ)) ?_ W ?_
    (fun b => cut_forest_cost r N V c (ν univ) (B b) (U b)) ?_ ?_
  · intro Z v a
    unfold w
    cases U a
    · exact cut_forest_switch_meas r hn V _ _
    · exact hs a
  · intro Z v x z hz
    have hvel (k) : velocity (z k) = cut_forest_v T Z v k :=
      cut_forest_section_velocity T Z v x 0 k
    have hroot (a) : z (i a) = Z (i a) := by
      simp only [z,cut_forest_section,cut_forest_replace_root T _ _ _ (hi a)]
    simpa only [hvel,cut_forest_v_child,hroot] using hdom z hz
  · intro Z a
    rw [lintegral_const_mul _ (hm Z a)]
    exact mul_le_mul' le_rfl (cut_tube_test_bound hr hn ν hν ha hd hv _)
  · intro a
    unfold W uncurry
    cases U a
    · exact measurable_const.mul ((cut_forest_speed_meas r N V).comp
        (measurable_fst.sub measurable_snd))
    · exact measurable_const
  · intro a _ u
    unfold W
    cases U a
    · have hm' : Measurable (fun v => cut_forest_speed r N V (u-v)) :=
        (cut_forest_speed_meas r N V).comp (measurable_const.sub measurable_id)
      change (∫⁻ v, q * cut_forest_speed r N V (u-v) ∂ν) ≤ _
      rw [lintegral_const_mul _ hm']
      exact mul_le_mul' le_rfl (cut_forest_speed_integral hr hn ν hν hv u)
    · exact (lintegral_const (B a)).le
  · intro Z v
    have hmass (a) : (∫⁻ y, w Z v a y) ≤ W a (P Z v a) (v a) := by
      unfold W w
      cases U a
      · exact cut_forest_switch_integral hr hn V _ _
      · exact hb a
    rw [cut_tube_group e (J Z v)]
    refine mul_le_mul' (Finset.prod_le_prod fun a _ => ?_)
      (Finset.prod_le_prod fun b _ => hmass b)
    have h1 : W (e (a,false)) (P Z v (e (a,false))) (v (e (a,false))) = B (e (a,false)) := by
      have := hj a
      unfold W
      cases he : U (e (a,false)) with
      | none => simp [he] at this
      | some _ => rfl
    have h2 : W (e (a,true)) (P Z v (e (a,true))) (v (e (a,true))) ≤
        cut_tube_visit r N (Z (i a)) (v (e (a,true))) := by
      unfold W P
      rw [hw,hk]
      have hr' : cut_forest_v T Z v (i a) = velocity (Z (i a)) :=
        by simp only [cut_forest_v,cut_forest_section,cut_forest_replace_root T _ _ _ (hi a)]
      rw [hr']
      exact cut_tube_speed hn V _ _
    refine (mul_le_mul' (mul_le_mul' le_rfl ((hmass _).trans_eq h1))
      ((hmass _).trans h2)).trans_eq ?_
    rw [mul_comm (J Z v a),mul_assoc]
    rfl

end RieszChaos.ProofsB
