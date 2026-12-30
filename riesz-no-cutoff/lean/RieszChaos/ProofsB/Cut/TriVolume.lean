module

public import RieszChaos.ProofsB.Cut.TriRadius

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory

/-- A speed threshold that is a sum of three errors gives a volume bounded
by the sum of their cubes. -/
theorem cut_tri_speed_ball_volume (v : Pos) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    volume.real (Metric.closedBall v (a + b + c)) ≤
      270 * (a ^ 3 + b ^ 3 + c ^ 3) := by
  let M := max a (max b c)
  have haM : a ≤ M := le_max_left _ _
  have hbM : b ≤ M := (le_max_left b c).trans (le_max_right _ _)
  have hcM : c ≤ M := (le_max_right b c).trans (le_max_right _ _)
  have hM : M = a ∨ M = b ∨ M = c := by
    dsimp [M]
    rcases max_choice a (max b c) with h | h
    · exact Or.inl h
    rcases max_choice b c with h' | h'
    · exact Or.inr (Or.inl (h.trans h'))
    · exact Or.inr (Or.inr (h.trans h'))
  have hsum : a + b + c ≤ 3 * M := by linarith
  have hM3 : M ^ 3 ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
    rcases hM with h | h | h <;> rw [h] <;>
      linarith [pow_nonneg ha 3, pow_nonneg hb 3, pow_nonneg hc 3]
  calc
    _ ≤ 10 * (a + b + c) ^ 3 := closedBall_volume_real_le v (by positivity)
    _ ≤ 10 * (3 * M) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum 3) (by norm_num)
    _ ≤ _ := by nlinarith only [hM3]

/-- The repeated-edge ball estimate in the spatial and temporal scales of
the triangle bound. The speed threshold retains its exact inverse-power
contribution. -/
theorem cut_tri_repeated_ball_volume (v : Pos) {h R m C B p : ℝ}
    (hh : h ∈ Icc (0 : ℝ) 1) (hR : 0 ≤ R) (hm : 0 < m) (hRm : R ≤ m)
    (hC : 0 ≤ C) (hB : 0 ≤ B) :
    volume.real (Metric.closedBall v (4 * C * (R / m + h ^ 2) + B ^ (1 / (1 + p)))) ≤
      270 * ((4 * C) ^ 3 * ((R / m) ^ 2 + h ^ 4) + B ^ (3 / (1 + p))) := by
  have hsplit : 4 * C * (R / m + h ^ 2) = 4 * C * (R / m) + 4 * C * h ^ 2 := by ring
  rw [hsplit]
  refine (cut_tri_speed_ball_volume v (by positivity) (by positivity)
    (Real.rpow_nonneg hB _)).trans ?_
  have hs : (R / m) ^ 3 ≤ (R / m) ^ 2 := by
    simpa [pow_succ] using
      mul_le_mul_of_nonneg_left ((div_le_one hm).2 hRm) (sq_nonneg (R / m))
  have ht : (h ^ 2) ^ 3 ≤ h ^ 4 := by
    have hx : h ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hh.1 hh.2 2
    calc
      (h ^ 2) ^ 3 = h ^ 4 * h ^ 2 := by ring
      _ ≤ h ^ 4 * 1 := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = h ^ 4 := mul_one _
  have hroot : (B ^ (1 / (1 + p))) ^ 3 = B ^ (3 / (1 + p)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB]
    congr 1
    ring
  rw [mul_pow, mul_pow, hroot]
  have hsc := mul_le_mul_of_nonneg_left (add_le_add hs ht) (show 0 ≤ (4 * C)^3 by positivity)
  nlinarith only [hsc]

/-- Inside a dyadic velocity ball, the tube about a line through the
centre has volume of order radius squared times the ball radius. -/
theorem cut_tri_clipped_tube_volume (D : Pos) {r U : ℝ} (hr : 0 < r) (hU : 0 ≤ U) :
    volume.real {W : Pos | ‖W‖ ≤ U ∧ ∃ t : ℝ, ‖W + t • D‖ ≤ r} ≤
      400 * r ^ 2 * (r + U) := by
  by_cases hD : D = 0
  · have hsub : {W : Pos | ‖W‖ ≤ U ∧ ∃ t : ℝ, ‖W + t • D‖ ≤ r} ⊆
        Metric.closedBall (0 : Pos) r := by
      rintro W ⟨_, t, ht⟩
      simpa [Metric.mem_closedBall, hD] using ht
    have hm := measureReal_mono (μ := (volume : Measure Pos)) hsub measure_closedBall_lt_top.ne
    exact hm.trans ((closedBall_volume_real_le 0 hr.le).trans (by
      have hUR := mul_nonneg (sq_nonneg r) hU
      have hrr := mul_nonneg (sq_nonneg r) hr.le
      nlinarith only [hUR, hrr]))
  have hDn : 0 < ‖D‖ := norm_pos_iff.mpr hD
  let T := (r + U) / ‖D‖
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hTD : T * ‖D‖ = r + U := div_mul_cancel₀ _ hDn.ne'
  let S := {W : Pos | ∃ t ∈ Icc (-T) T, ‖W + t • D‖ ≤ r}
  have hsub : {W : Pos | ‖W‖ ≤ U ∧ ∃ t : ℝ, ‖W + t • D‖ ≤ r} ⊆ S := by
    rintro W ⟨hW, t, ht⟩
    refine ⟨t, abs_le.mp ?_, ht⟩
    apply (le_div_iff₀ hDn).2
    calc
      |t| * ‖D‖ = ‖(W + t • D) - W‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      _ ≤ r + U := (norm_sub_le _ _).trans (add_le_add ht hW)
  have hfinite : volume S ≠ ⊤ := by
    have hball : S ⊆ Metric.closedBall (0 : Pos) (r + T * ‖D‖) := by
      rintro W ⟨t, hτ, ht⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      calc
        ‖W‖ = ‖(W + t • D) - t • D‖ := by rw [add_sub_cancel_right]
        _ ≤ r + T * ‖D‖ := by
          refine (norm_sub_le _ _).trans (add_le_add ht ?_)
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (abs_le.mpr hτ) hDn.le
    exact ((measure_mono hball).trans_lt measure_closedBall_lt_top).ne
  calc
    _ ≤ volume.real S := measureReal_mono hsub hfinite
    _ ≤ 200 * r ^ 2 * (r + T * ‖D‖) := tube_volume_real_le D hr hT
    _ ≤ _ := by
      rw [hTD]
      nlinarith only [mul_nonneg (sq_nonneg r) hU]

end RieszChaos.ProofsB
