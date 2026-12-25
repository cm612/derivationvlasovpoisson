module

public import ChaosF.Section3.SamplingDefs

/-! Pass from a contact in a transported box to the enlarged straight-line test. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (VisitTest ref)

lemma lngC_box_hit {a B U K x₀ : ℝ} (_ha : 0 ≤ a) (hB : 0 ≤ B) (hU : 0 < U)
    (hK : 8 ≤ K) {u : ℝ} (_hu : u ∈ Set.Icc x₀ (x₀ + a)) (c z w v : Phase)
    (hpos : ‖z.1 - (c.1 + u • c.2)‖ ≤ B) (hvel : ‖z.2 - c.2‖ ≤ U)
    (hr : ‖z.1 - w.1‖ ≤ B) (hrel : ‖z.2 - v.2‖ ≤ 2 * U)
    (htrack : ‖w.2 - v.2‖ ≤ U) :
    ‖(c.1 + u • c.2) - w.1‖ ≤ K * B ∧ ‖c.2 - w.2‖ ≤ K * U := by
  constructor
  · have hp := norm_sub_le_norm_sub_add_norm_sub (c.1 + u • c.2) z.1 w.1
    rw [norm_sub_rev (c.1 + u • c.2) z.1] at hp
    exact hp.trans ((add_le_add hpos hr).trans (by
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) hB))
  · have hv := norm_sub_le_norm_sub_add_norm_sub c.2 z.2 w.2
    have hd := norm_sub_le_norm_sub_add_norm_sub z.2 v.2 w.2
    rw [norm_sub_rev c.2 z.2] at hv
    rw [norm_sub_rev v.2 w.2] at hd
    have h4 : ‖c.2 - w.2‖ ≤ 4 * U := by linarith
    exact h4.trans (mul_le_mul_of_nonneg_right (by linarith) hU.le)

lemma lngC_box_test {a B U K x₀ : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (hU : 0 < U)
    (hK : 8 ≤ K) {u : ℝ} (hu : u ∈ Set.Icc x₀ (x₀ + a))
    (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (c z y v : Phase)
    (hpos : ‖z.1 - (c.1 + u • c.2)‖ ≤ B) (hvel : ‖z.2 - c.2‖ ≤ U)
    (hr : ‖z.1 - (ref φ t₀ u y).1‖ ≤ B) (hrel : ‖z.2 - v.2‖ ≤ 2 * U)
    (htrack : ‖(ref φ t₀ u y).2 - v.2‖ ≤ U) :
    (⟨(fun t => (c.1 + t • c.2, c.2)), x₀, a, K * B, U⟩ : VisitTest).Hit φ t₀ K u y := by
  exact ⟨hu, lngC_box_hit ha hB hU hK hu c z (ref φ t₀ u y) v hpos hvel hr hrel htrack⟩

/-- Transport a box centre from its slab start back to time zero. -/
lemma lngC_box_launch_norm {N : ℕ} (hN : 2 ≤ N) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (hx₁ : x₀ ≤ 1)
    (x v : Pos) (hx : ‖x‖ ≤ (N : ℝ) ^ 6) (hv : ‖v‖ ≤ (N : ℝ) ^ 6) :
    ‖((x - x₀ • v, v) : Phase)‖ ≤ (N : ℝ) ^ 7 := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpow : 2 * (N : ℝ) ^ 6 ≤ (N : ℝ) ^ 7 := by
    rw [pow_succ' (N : ℝ) 6]
    exact mul_le_mul_of_nonneg_right hN' (by positivity)
  have hshift : ‖x₀ • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg hx₀]
    exact mul_le_of_le_one_left (norm_nonneg _) hx₁
  rw [Prod.norm_mk]
  apply max_le
  · exact (norm_sub_le _ _).trans ((add_le_add hx (hshift.trans hv)).trans (by
      rwa [← two_mul]))
  · exact hv.trans ((le_mul_of_one_le_left (by positivity) (by norm_num)).trans hpow)

end ChaosF.Proofs
