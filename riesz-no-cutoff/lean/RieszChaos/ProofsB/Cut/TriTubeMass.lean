module

public import RieszChaos.ProofsB.Cut.TriVelocityHigh
public import RieszChaos.ProofsB.Cut.TriVelocityTest

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal

/-- Mass of the measurable tube test at fixed root and other satellite
velocities, including the tail up to the explicit velocity truncation. -/
theorem cut_tri_velocity_test_mass {row : ScalesRow} (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (D : Pos) {A L V : ℝ} (hA : 0 < A) (hL : 0 ≤ L) (hV : 0 ≤ V) :
    let p := predictionP row
    let b := signB row N
    let θ := predictionTheta row N b
    let R := fun W => A + L * predictionRadius row N b W
    (∫⁻ W : Pos in Metric.closedBall (0 : Pos) V,
      cut_tri_velocity_test id (fun _ => D) R W ∂volume) ≤
      ENNReal.ofReal ((Nat.log 2 N + 3 : ℕ) *
        (1600 * (A ^ 2 + (L * (b * (4 : ℝ) ^ p)) ^ 2 * θ ^ (3 - 4 * p))) +
        800 * (A + L * (b * (2 : ℝ) ^ p)) ^ 2 * V) := by
  classical
  intro p b θ R
  let S := Metric.closedBall (0 : Pos) V
  let J := cut_tri_velocity_test id (fun _ => D) R
  let T := {W : Pos | J W = 1}
  have hRc : Continuous R :=
    continuous_const.add (continuous_const.mul
      (contDiff_predictionRadius row N b (predictionTheta_pos row hN (signB_pos row hN))).continuous)
  have hJ : Measurable J := cut_tri_velocity_test_measurable measurable_id measurable_const hRc.measurable
  have hT : MeasurableSet T := hJ (measurableSet_singleton (1 : ℝ≥0∞))
  have hW (W : Pos) (h : W ∈ T) : ∃ t : ℝ, ‖W + t • D‖ ≤ R W := by
    have he : J W = 1 := h
    change (if ∃ t : ℚ, ‖W + (t : ℝ) • D‖ < R W then (1 : ℝ≥0∞) else 0) = 1 at he
    split at he
    · next H => obtain ⟨t, ht⟩ := H; exact ⟨t, ht.le⟩
    · norm_num at he
  have hE : J = T.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext W
    by_cases h : W ∈ T
    · rw [indicator_of_mem h]
      exact h
    · rw [indicator_of_notMem h]
      change (if ∃ t : ℚ, ‖W + (t : ℝ) • D‖ < R W then (1 : ℝ≥0∞) else 0) = 0
      split
      · next H => exact (h (cut_tri_velocity_test_one id (fun _ => D) R W
          (by obtain ⟨t, ht⟩ := H; exact ⟨t, ht⟩))).elim
      · rfl
  let F₀ := {W : Pos | ‖W‖ ≤ 1 ∧ ∃ t : ℝ, ‖W + t • D‖ ≤ R W}
  let F₁ := {W : Pos | 1 ≤ ‖W‖ ∧ ‖W‖ ≤ V ∧ ∃ t : ℝ, ‖W + t • D‖ ≤ R W}
  have hsub : T ∩ S ⊆ F₀ ∪ F₁ := by
    rintro W ⟨hT,hS⟩
    by_cases h : ‖W‖ ≤ 1
    · exact Or.inl ⟨h,hW W hT⟩
    · exact Or.inr ⟨le_of_lt (lt_of_not_ge h), (by simpa [S, Metric.mem_closedBall] using hS), hW W hT⟩
  have hfin : volume (F₀ ∪ F₁) ≠ ⊤ := by
    have hball : F₀ ∪ F₁ ⊆ Metric.closedBall (0 : Pos) (max 1 V) := by
      intro W h
      have he : ‖W‖ ≤ max 1 V := h.elim
        (fun h₀ => h₀.1.trans (le_max_left _ _)) (fun h₁ => h₁.2.1.trans (le_max_right _ _))
      simpa [Metric.mem_closedBall] using he
    exact ((measure_mono hball).trans_lt measure_closedBall_lt_top).ne
  have hb := cut_tri_theta_scale hrow hN
  have hu := cut_tri_dynamic_tube_unit hrow hN D hA hL ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans hb)
  have hh := cut_tri_dynamic_tube_high hrow hN D hA hL hV
  change (∫⁻ W in S, J W ∂volume) ≤ _
  rw [hE, lintegral_indicator hT, lintegral_const, one_mul, Measure.restrict_apply_univ,
    Measure.restrict_apply hT, ← ENNReal.ofReal_toReal ((measure_mono hsub).trans_lt hfin.lt_top).ne]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ volume.real (F₀ ∪ F₁) := measureReal_mono hsub hfin
    _ ≤ volume.real F₀ + volume.real F₁ := measureReal_union_le _ _
    _ ≤ _ := add_le_add hu hh

end RieszChaos.ProofsB
