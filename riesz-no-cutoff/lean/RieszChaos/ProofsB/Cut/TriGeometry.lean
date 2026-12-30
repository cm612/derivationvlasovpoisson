module

public import RieszChaos.ProofsB.Sign.SignSwitchGeom

@[expose] public section

namespace RieszChaos.ProofsB

/-- An active switch supplies a ballistic relation with offset at most three
switch time scales. -/
theorem cut_tri_switch_relation {row : ScalesRow} {N : ℕ} (hN : 1 ≤ N)
    (z z' : Phase) (hs : switchS row N z z' = 1) :
    ∃ τ : ℝ, |τ| ≤ 3 * signm row N ∧
      ‖position z - position z' + τ • (velocity z - velocity z')‖ ≤
        3 * predictionRadius row N (signB row N) (velocity z - velocity z') := by
  unfold switchS at hs
  split at hs
  next h =>
    exact ⟨_, switchMinimum_le_eight_geometry hN h⟩
  next _ => norm_num at hs

/-- Subtract the encounter and visit relations for the same edge. -/
theorem cut_tri_same_edge {Y W : Pos} {m u τ A B : ℝ} (hm : 0 < m)
    (hu : 20 * m ≤ u) (hτ : |τ| ≤ 3 * m)
    (hp : ‖Y + u • W‖ ≤ A) (hs : ‖Y + τ • W‖ ≤ B) :
    ‖W‖ ≤ 2 * (A + B) / u := by
  have hu0 : 0 < u := by linarith
  have hgap : u / 2 ≤ u - τ := by linarith [(abs_le.mp hτ).2]
  have he : (u - τ) • W = (Y + u • W) - (Y + τ • W) := by
    rw [sub_smul]
    abel
  have hb : (u - τ) * ‖W‖ ≤ A + B := by
    calc
      _ = ‖(u - τ) • W‖ := by rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      _ ≤ A + B := by rw [he]; exact (norm_sub_le _ _).trans (add_le_add hp hs)
  apply (le_div_iff₀ hu0).2
  linarith [mul_le_mul_of_nonneg_right hgap (norm_nonneg W)]

/-- A reciprocal power in a speed bound can be replaced by a fixed speed
threshold. -/
theorem cut_tri_reciprocal_speed {U A B p : ℝ} (hU : 0 ≤ U) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hp : 0 ≤ p) (h : 0 < U → U ≤ A + B * U ^ (-p)) :
    U ≤ 2 * A + (2 * B) ^ (1 / (1 + p)) := by
  by_cases hsmall : U ≤ 2 * A
  · exact hsmall.trans (le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _))
  have hU0 : 0 < U := by linarith
  have hp1 : 0 < 1 + p := by linarith
  have hpow : 0 < U ^ p := Real.rpow_pos_of_pos hU0 _
  have hprod : U * U ^ p ≤ 2 * B := by
    have hhalf : U / 2 ≤ B * U ^ (-p) := by linarith [h hU0]
    rw [Real.rpow_neg hU, ← div_eq_mul_inv, le_div_iff₀ hpow] at hhalf
    linarith
  have htotal : U ^ (1 + p) ≤ 2 * B := by
    simpa only [Real.rpow_add hU0, Real.rpow_one] using hprod
  have hinv : 0 ≤ 1 / (1 + p) := by positivity
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hU _) htotal hinv
  rw [← Real.rpow_mul hU, mul_one_div_cancel hp1.ne', Real.rpow_one] at hroot
  linarith

/-- The repeated edge restricts relative speed to a ball. The two inputs
are the ballistic prediction bound and the inverse-power form of the
visit radius. -/
theorem cut_tri_repeated_speed {Y W : Pos} {m u τ R H C b p : ℝ}
    (hm : 0 < m) (hu : 20 * m ≤ u) (hτ : |τ| ≤ 3 * m)
    (hR : 0 ≤ R) (hH : 0 ≤ H) (hC : 0 ≤ C) (hb : 0 ≤ b) (hp : 0 ≤ p)
    (hpred : ‖Y + u • W‖ ≤ C * (R + u * H))
    (hvisit : 0 < ‖W‖ → ‖Y + τ • W‖ ≤ b * ‖W‖ ^ (-p)) :
    ‖W‖ ≤ 4 * C * (R / m + H) + (4 * b / m) ^ (1 / (1 + p)) := by
  have hu0 : 0 < u := by linarith
  have hmu : m ≤ u := by linarith
  have hA : 0 ≤ 2 * C * (R / m + H) := by positivity
  have hB : 0 ≤ 2 * b / m := by positivity
  convert cut_tri_reciprocal_speed (norm_nonneg W) hA hB hp ?_ using 1
  · ring_nf
  intro hW
  calc
    ‖W‖ ≤ 2 * (C * (R + u * H) + b * ‖W‖ ^ (-p)) / u :=
      cut_tri_same_edge hm hu hτ hpred (hvisit hW)
    _ = 2 * C * (R / u + H) + (2 * b / u) * ‖W‖ ^ (-p) := by
      field_simp [hu0.ne']
    _ ≤ 2 * C * (R / m + H) + (2 * b / m) * ‖W‖ ^ (-p) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add (div_le_div_of_nonneg_left hR hm hmu) (le_refl H)) (by positivity))
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by positivity) hm hmu) (by positivity))

/-- Eliminate the three relative positions. The velocity at the endpoint
of the latest edge lies within a tube about the line of the other two
velocities. The second relation can be either a prediction or a visit. -/
theorem cut_tri_velocity_tube {xi xj xk vi vj vk : Pos} {m u v τ A B C : ℝ}
    (hm : 0 < m) (hu : 20 * m ≤ u) (hv : v ≤ u) (hvlo : -(3 * m) ≤ v)
    (hτ : |τ| ≤ 3 * m)
    (hij : ‖xi - xj + u • (vi - vj)‖ ≤ A)
    (hik : ‖xi - xk + v • (vi - vk)‖ ≤ B)
    (hjk : ‖xj - xk + τ • (vj - vk)‖ ≤ C) :
    ∃ c ∈ Set.Icc (-1 : ℝ) 1,
      ‖vj - (vi + c • (vk - vi))‖ ≤ 2 * (A + B + C) / u := by
  have hu0 : 0 < u := by linarith
  have hgap : u / 2 ≤ u - τ := by linarith [(abs_le.mp hτ).2]
  have hd : 0 < u - τ := by linarith
  let c := (v - τ) / (u - τ)
  have hc : c * (u - τ) = v - τ := div_mul_cancel₀ _ hd.ne'
  have hcmem : c ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · exact (le_div_iff₀ hd).2 (by linarith [(abs_le.mp hτ).2])
    · exact (div_le_iff₀ hd).2 (by linarith)
  have he :
      (u - τ) • (vj - (vi + c • (vk - vi))) =
        (xi - xk + v • (vi - vk)) -
          ((xi - xj + u • (vi - vj)) + (xj - xk + τ • (vj - vk))) := by
    simp only [smul_sub, smul_add, smul_smul, sub_smul, mul_comm (u - τ) c, hc]
    abel
  have hb : (u - τ) * ‖vj - (vi + c • (vk - vi))‖ ≤ A + B + C := by
    calc
      _ = ‖(u - τ) • (vj - (vi + c • (vk - vi)))‖ := by
        rw [norm_smul, Real.norm_of_nonneg hd.le]
      _ ≤ _ := by
        rw [he]
        exact (norm_sub_le _ _).trans
          ((add_le_add hik ((norm_add_le _ _).trans (add_le_add hij hjk))).trans
            (by linarith))
  refine ⟨c, hcmem, (le_div_iff₀ hu0).2 ?_⟩
  linarith [mul_le_mul_of_nonneg_right hgap (norm_nonneg (vj - (vi + c • (vk - vi))))]

end RieszChaos.ProofsB
