module

public import RieszChaos.ProofsB.Cut.TriTubeEstimate

@[expose] public section

namespace RieszChaos.ProofsB

/-- With two predictions, freeze the other velocities and vary the
satellite of the prediction at the larger offset. -/
theorem cut_tri_two_predictions_tube {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N)
    (zi zj zk : Phase) {u v R H C : ℝ} (hR : 0 ≤ R) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hv : 20 * signm row N ≤ v) (hu : v ≤ u)
    (hij : ‖position zi - position zj + u • (velocity zi - velocity zj)‖ ≤ C * (R + u * H))
    (hik : ‖position zi - position zk + v • (velocity zi - velocity zk)‖ ≤ C * (R + v * H))
    (hs : switchS row N zj zk = 1) :
    ∃ t : ℝ, ‖velocity zj - velocity zk + t • (velocity zk - velocity zi)‖ ≤
      4 * C * (R / signm row N + H) + (6 / signm row N) *
        predictionRadius row N (signB row N) (velocity zj - velocity zk) := by
  let m := signm row N
  have hm : 0 < m := signm_pos row hN
  have hut : 20 * m ≤ u := hv.trans hu
  have hm_u : m ≤ u := by linarith
  have hu0 : 0 < u := hm.trans_le hm_u
  let B := predictionRadius row N (signB row N) (velocity zj - velocity zk)
  have hB : 0 ≤ B := (predictionRadius_pos row hN (signB_pos row hN) _).le
  obtain ⟨τ, hτ, hvisit⟩ := cut_tri_switch_relation hN zj zk hs
  obtain ⟨c, _, hb⟩ := cut_tri_velocity_tube hm hut hu (by linarith : -(3 * m) ≤ v)
    hτ hij hik hvisit
  refine ⟨1 - c, ?_⟩
  have he : velocity zj - velocity zk + (1 - c) • (velocity zk - velocity zi) =
      velocity zj - (velocity zi + c • (velocity zk - velocity zi)) := by
    rw [sub_smul, one_smul]
    abel
  rw [he]
  refine hb.trans ?_
  have hCv : C * (R + v * H) ≤ C * (R + u * H) :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hu hH)) hC
  calc
    _ ≤ 2 * (C * (R + u * H) + C * (R + u * H) + 3 * B) / u := by
      exact div_le_div_of_nonneg_right (by linarith only [hCv]) hu0.le
    _ = 4 * C * (R / u + H) + (6 / u) * B := by dsimp [B]; field_simp [hu0.ne']; ring
    _ ≤ _ :=
      add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add (div_le_div_of_nonneg_left hR hm hm_u) le_rfl) (by positivity))
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hm hm_u) hB)

/-- With two visits, retain the visit on the other edge from the root.
Its switch radius contributes a second term to the velocity tube. -/
theorem cut_tri_two_visits_tube {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N)
    (zi zj zk : Phase) {u R H C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hu : 20 * signm row N ≤ u)
    (hij : ‖position zi - position zj + u • (velocity zi - velocity zj)‖ ≤ C * (R + u * H))
    (hik : switchS row N zi zk = 1) (hjk : switchS row N zj zk = 1) :
    ∃ t : ℝ, ‖velocity zj - velocity zk + t • (velocity zk - velocity zi)‖ ≤
      2 * C * (R / signm row N + H) + (6 / signm row N) *
        (predictionRadius row N (signB row N) (velocity zi - velocity zk) +
          predictionRadius row N (signB row N) (velocity zj - velocity zk)) := by
  let m := signm row N
  have hm : 0 < m := signm_pos row hN
  have hm_u : m ≤ u := by linarith
  have hu0 : 0 < u := hm.trans_le hm_u
  let B₁ := predictionRadius row N (signB row N) (velocity zi - velocity zk)
  let B₂ := predictionRadius row N (signB row N) (velocity zj - velocity zk)
  have hB₁ : 0 ≤ B₁ := (predictionRadius_pos row hN (signB_pos row hN) _).le
  have hB₂ : 0 ≤ B₂ := (predictionRadius_pos row hN (signB_pos row hN) _).le
  obtain ⟨σ, hσ, hikrel⟩ := cut_tri_switch_relation hN zi zk hik
  obtain ⟨τ, hτ, hjkrel⟩ := cut_tri_switch_relation hN zj zk hjk
  have hσu : σ ≤ u := by linarith [(abs_le.mp hσ).2]
  obtain ⟨c, _, hb⟩ := cut_tri_velocity_tube hm hu hσu (abs_le.mp hσ).1 hτ hij hikrel hjkrel
  refine ⟨1 - c, ?_⟩
  have he : velocity zj - velocity zk + (1 - c) • (velocity zk - velocity zi) =
      velocity zj - (velocity zi + c • (velocity zk - velocity zi)) := by
    rw [sub_smul, one_smul]
    abel
  rw [he]
  refine hb.trans ?_
  calc
    _ = 2 * C * (R / u + H) + (6 / u) * (B₁ + B₂) := by dsimp [B₁, B₂]; field_simp [hu0.ne']; ring
    _ ≤ _ :=
      add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add (div_le_div_of_nonneg_left hR hm hm_u) le_rfl) (by positivity))
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hm hm_u)
          (add_nonneg hB₁ hB₂))

end RieszChaos.ProofsB
