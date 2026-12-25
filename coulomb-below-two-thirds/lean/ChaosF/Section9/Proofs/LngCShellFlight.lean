module

public import ChaosF.Section9.Proofs.LngCShellFloor
public import ChaosF.Section3.Proofs.CpCapA

/-! Geometry of the straight paths through floor box centres. -/

@[expose] public section

namespace ChaosF.Proofs

private lemma lngC_shell_norm3 (p : Pos) {r : ℝ} (hr : 0 ≤ r) (h : ∀ c : Fin 3, |p c| ≤ r) : ‖p‖ ≤ 2 * r := by
  have h2 : ‖p‖ ^ 2 ≤ (2 * r) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have k : ∀ c : Fin 3, ‖p c‖ ^ 2 ≤ r ^ 2 := fun c => by
      rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h c) 2
    nlinarith [k 0, k 1, k 2]
  exact (abs_le_of_sq_le_sq' h2 (by linarith)).2

/-- The centre of a box is close to its points. -/
lemma lngC_shell_centre {a w s : ℝ} (ha : 0 < a) (hw : 0 < w) {e : cp_Lat} {x v : Pos} (h : lngC_floor a w s e x v) :
    ‖(a * w) • (mx_pt e).1 - (x - s • v)‖ ≤ a * w ∧ ‖w • (mx_pt e).2 - v‖ ≤ w := by
  have haw : 0 < a * w := mul_pos ha hw
  have hm1 : ∀ c : Fin 3, (mx_pt e).1 c = (e.1 c : ℝ) + 1 / 2 := fun c => by simp [mx_pt, mx_lat]
  have hm2 : ∀ c : Fin 3, (mx_pt e).2 c = (e.2 c : ℝ) + 1 / 2 := fun c => by simp [mx_pt, mx_lat]
  have key : ∀ (b y : ℝ) (n : ℤ), 0 < b → ⌊y / b⌋ = n → |b * ((n : ℝ) + 1 / 2) - y| ≤ b / 2 := by
    intro b y n hb hn
    have h1 := cp_cap_floor_bound _ _ hn
    have e : b * ((n : ℝ) + 1 / 2) - y = -(b * (y / b - ((n : ℝ) + 1 / 2))) := by field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos hb]
    nlinarith [mul_le_mul_of_nonneg_left h1 hb.le]
  constructor
  · have := lngC_shell_norm3 ((a * w) • (mx_pt e).1 - (x - s • v)) (r := a * w / 2) (by positivity) (fun c => by
      have e1 : ((a * w) • (mx_pt e).1 - (x - s • v)) c = a * w * ((e.1 c : ℝ) + 1 / 2) - (x c - s * v c) := by
        simp [hm1]
      rw [e1]
      exact key _ _ _ haw (h c).1)
    linarith
  · have := lngC_shell_norm3 (w • (mx_pt e).2 - v) (r := w / 2) (by positivity) (fun c => by
      have e1 : (w • (mx_pt e).2 - v) c = w * ((e.2 c : ℝ) + 1 / 2) - v c := by simp [hm2]
      rw [e1]
      exact key _ _ _ hw (h c).2)
    linarith

/-- A particle in a floor box stays within the positional and velocity bounds of its straight path. -/
theorem lngC_shell_flight {a w s : ℝ} (ha : 0 < a) (hw : 0 < w) {e : cp_Lat} {x v : Pos}
    (h : lngC_floor a w s e x v) (hs : |s| ≤ a) :
    ‖x - ((a*w) • (mx_pt e).1 + s • (w • (mx_pt e).2))‖ ≤ 2*a*w ∧
      ‖v - w • (mx_pt e).2‖ ≤ w := by
  obtain ⟨hp, hv⟩ := lngC_shell_centre ha hw h
  rw [norm_sub_rev] at hp hv
  refine ⟨?_, hv⟩
  have hsplit :
      x - ((a*w) • (mx_pt e).1 + s • (w • (mx_pt e).2)) =
        (x - s • v - (a*w) • (mx_pt e).1) + s • (v - w • (mx_pt e).2) := by
    rw [smul_sub]
    abel
  rw [hsplit]
  calc
    _ ≤ ‖x - s • v - (a*w) • (mx_pt e).1‖ + ‖s • (v - w • (mx_pt e).2)‖ :=
      norm_add_le _ _
    _ ≤ a*w + a*w := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add hp (mul_le_mul hs hv (norm_nonneg _) ha.le)
    _ = 2*a*w := by ring

theorem lngC_shell_floor_bounds {N : ℕ} (hN : 2 ≤ N) {a w s : ℝ}
    (ha : 0 < a) (hw : 0 < w) (ha₁ : a ≤ 1) (hw₁ : w ≤ 1) (hs : |s| ≤ 1)
    {e : cp_Lat} {x v : Pos} (h : lngC_floor a w s e x v)
    (hx : ‖x‖ ≤ (N : ℝ) ^ (3 : ℝ)) (hv : ‖v‖ ≤ (N : ℝ) ^ (3 : ℝ)) :
    ‖(a*w) • (mx_pt e).1‖ ≤ (N : ℝ) ^ (6 : ℝ) ∧
      ‖w • (mx_pt e).2‖ ≤ (N : ℝ) ^ (6 : ℝ) := by
  obtain ⟨hp, hvel⟩ := lngC_shell_centre ha hw h
  rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast] at hx hv
  rw [show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast]
  have haw : a*w ≤ 1 := by simpa using mul_le_mul ha₁ hw₁ hw.le zero_le_one
  have hsv : ‖s • v‖ ≤ (N : ℝ) ^ 3 := by
    rw [norm_smul, Real.norm_eq_abs]
    simpa using mul_le_mul hs hv (norm_nonneg v) zero_le_one
  have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hcube : (8 : ℝ) ≤ (N : ℝ) ^ 3 := by
    calc
      (8 : ℝ) = (2 : ℝ)^3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hN' 3
  have hgrowth : 1 + 2 * (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 6 := by
    rw [show (N : ℝ) ^ 6 = ((N : ℝ) ^ 3)^2 by ring]
    nlinarith [mul_nonneg (show 0 ≤ (N : ℝ)^3 - 8 by linarith)
      (show 0 ≤ (N : ℝ)^3 by positivity)]
  constructor
  · calc
      _ ≤ ‖(a*w) • (mx_pt e).1 - (x - s • v)‖ + ‖x - s • v‖ := norm_le_norm_sub_add _ _
      _ ≤ a*w + (‖x‖ + ‖s • v‖) := add_le_add hp (norm_sub_le _ _)
      _ ≤ 1 + 2 * (N : ℝ) ^ 3 := by linarith
      _ ≤ _ := hgrowth
  · calc
      _ ≤ ‖w • (mx_pt e).2 - v‖ + ‖v‖ := norm_le_norm_sub_add _ _
      _ ≤ w + (N : ℝ) ^ 3 := add_le_add hvel hv
      _ ≤ 1 + 2 * (N : ℝ) ^ 3 := by linarith
      _ ≤ _ := hgrowth

end ChaosF.Proofs
