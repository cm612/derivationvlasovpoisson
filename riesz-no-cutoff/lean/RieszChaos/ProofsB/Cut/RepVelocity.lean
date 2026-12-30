module

public import RieszChaos.ProofsB.Cut.RepRowApply

@[expose] public section

namespace RieszChaos.ProofsB

open Set Filter

/-- Relative velocity grows by at most the bounded-field drift and the
one-row prediction error. This is uniform over the initial configuration. -/
theorem cut_repeat_velocity_bound {α T : ℝ} {f : ℝ → Phase → ℝ}
    {χ : ℝ → ℝ} {row : ScalesRow} {flow : IndependentVlasovFlow α T f}
    (hα : IsRieszExponent α) (hf : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f flow.Φ) (hχ : SmoothCutoff χ)
    (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) ≤ 2 - α) :
    ∃ B ≥ 0, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 T, ∀ n : ℕ, 0 < n →
      ∀ (i j : Fin N) (Z : Config N), i ≠ j → PredictionGoodRow 1 α T f χ row flow s N Z →
      ∀ u ∈ Icc 0 (signH row N),
        ‖velocity (predictedPath α χ row flow.Φ n s N i j i u Z) -
          velocity (predictedPath α χ row flow.Φ n s N i j j u Z)‖ ≤
          ‖velocity (Z i)‖ + ‖velocity (Z j)‖ + B := by
  obtain ⟨K, hK, hfield⟩ := hf.field_boundedLipschitz.bounded
  refine ⟨2 * K + 1, by positivity, ?_⟩
  filter_upwards [cut_repeat_predicted_closeness_row flow hα hf hχ hrow hd,
    cut_repeat_row_scales row hrow 0, eventually_ge_atTop (1 : ℕ)] with N hclose hsc hN
  intro s hs n hn i j Z hij hg u hu
  let h := signH row N
  let X := s2RelPos flow.Φ s (Z i) (Z j)
  let V := s2RelVel flow.Φ s (Z i) (Z j)
  have hh := signH_pos row hN
  have hh1 := signH_le_one hrow hN
  have htime (t : ℝ) (ht : t ∈ Icc 0 h) : s + t ∈ profileTimeInterval T :=
    ⟨add_nonneg hs.1 ht.1, by linarith [hs.2, ht.2]⟩
  have hder := (s2_rel_hasDerivWithin hframe hh.le (profileTimeInterval_subset hs)
    (htime h ⟨hh.le, le_rfl⟩) (Z i) (Z j)).2
  have hA (t : ℝ) (ht : t ∈ Icc 0 h) :
      ‖rieszField α f (s + t) (position (flow.Φ (s + t) s (Z i))) -
        rieszField α f (s + t) (position (flow.Φ (s + t) s (Z j)))‖ ≤ 2 * K := by
    refine (norm_sub_le _ _).trans ?_
    have ha := hfield (s + t) (htime t ht)
      ((position (flow.Φ (s + t) s (Z i))), (0 : Pos))
    have hb := hfield (s + t) (htime t ht)
      ((position (flow.Φ (s + t) s (Z j))), (0 : Pos))
    change ‖rieszField α f (s + t) (position (flow.Φ (s + t) s (Z i)))‖ ≤ K at ha
    change ‖rieszField α f (s + t) (position (flow.Φ (s + t) s (Z j)))‖ ≤ K at hb
    linarith
  have hdiff := (convex_Icc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le
    hder hA (left_mem_Icc.2 hh.le) hu
  have hdiff' : ‖V u - V 0‖ ≤ 2 * K := by
    apply hdiff.trans
    rw [sub_zero, Real.norm_of_nonneg hu.1]
    exact mul_le_of_le_one_right (by positivity) (hu.2.trans hh1)
  have hV0 : V 0 = velocity (Z i) - velocity (Z j) := by
    simpa [V, s2RelVel] using congrArg₂ (fun x y : Phase => velocity x - velocity y)
      (flow.characteristic.identity s (profileTimeInterval_subset hs) (Z i))
      (flow.characteristic.identity s (profileTimeInterval_subset hs) (Z j))
  have hW1 : signW row N ≤ 1 := by
    have hw : 0 ≤ (row.w : ℝ) := by
      rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (neg_nonpos.mpr hw)
  let W := velocity (predictedPath α χ row flow.Φ n s N i j i u Z) -
    velocity (predictedPath α χ row flow.Φ n s N i j j u Z)
  have hWV : ‖W - V u‖ ≤ 1 := (hclose s hs n hn i j Z hij hg u hu).2.trans
    (hsc.2.2.1.trans (by linarith))
  have hv := norm_sub_norm_le (V u) (V 0)
  have hw := norm_sub_norm_le W (V u)
  have hb : ‖V 0‖ ≤ ‖velocity (Z i)‖ + ‖velocity (Z j)‖ := by
    rw [hV0]
    exact norm_sub_le _ _
  change ‖W‖ ≤ _
  linarith

end RieszChaos.ProofsB
