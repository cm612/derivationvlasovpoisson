module

public import ChaosF.Section9.Proofs.LngCSlowDiff
public import ChaosF.Section9.Proofs.LngCSlowTest

/-! Force terms and their first differences for a single box. -/

@[expose] public section

namespace ChaosF.Proofs

open Set

noncomputable def lngC_slow_A (C D : ℝ) := 4000000 * (D + 2*C + C^2) + 8000*C + 1

lemma lngC_slow_Q_nonneg {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) (w : ℝ)
    (c z : Phase) (x : ℝ) : 0 ≤ lngC_slow_Q L ε w c z x :=
  div_nonneg (lngC_slow_bump_range hL _).1 (by positivity)

lemma lngC_slow_force_bound {L ε C D a U s x : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h : ∀ x, ‖fderiv ℝ ec_theta x‖ ≤ C)
    (ha : 0 < a) (hU : 0 < U) (hs : s ∈ Icc 0 a) (c z : Phase)
    (hx : |lngC_slow_log ε x| ≤ L) (v : Pos) :
    |lngC_slow_force L ε a (U/1000) c z s x v| ≤
      lngC_slow_A C D * L^3 * (‖v‖ / U) := by
  have h0 := zero_le_one.trans hL
  have hb := lngC_slow_G_bound h0 hC h ha (show 0 < U/1000 by positivity) hs c z v
  have hi : lngC_slow_B L (U/1000) c z + Real.exp (-L) ≤ 1 :=
    (lngC_slow_bump_range h0 _).2
  have hx' : |lngC_slow_log ε x - L| ≤ 2*L := by
    linarith [abs_sub (lngC_slow_log ε x) L, abs_of_nonneg h0]
  rw [lngC_slow_force, abs_mul]
  calc
    _ ≤ (1 * L * (2*C/(U/1000) * ‖v‖)) * (2*L) := by
      apply mul_le_mul _ hx' (abs_nonneg _) (by positivity)
      exact hb.trans (by gcongr)
    _ = 4000*C * L^2 * (‖v‖ / U) := by ring
    _ ≤ _ := by
      have hA : 4000*C ≤ lngC_slow_A C D := by
        unfold lngC_slow_A
        nlinarith
      have hA0 : 0 ≤ lngC_slow_A C D := by linarith
      gcongr <;> norm_num

lemma lngC_slow_force_space {L ε C D a U s x y : ℝ} (hL : 1 ≤ L)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (h : ∀ x, ‖fderiv ℝ ec_theta x‖ ≤ C)
    (ha : 0 < a) (hU : 0 < U) (hε : 0 < ε) (hs : s ∈ Icc 0 a) (c z : Phase)
    (hx : |lngC_slow_log ε x| ≤ L) (hy : |lngC_slow_log ε y| ≤ L) (v : Pos) :
    |lngC_slow_force L ε a (U/1000) c z s x v - lngC_slow_force L ε a (U/1000) c z s y v| ≤
      lngC_slow_A C D * L^3 * (‖v‖ * |x-y| / U *
        (lngC_slow_Q L ε (U/1000) c z x + Real.exp (-L) / ε)) := by
  have h0 := zero_le_one.trans hL
  have hb := lngC_slow_G_bound h0 hC h ha (show 0 < U/1000 by positivity) hs c z v
  have hp : 0 ≤ lngC_slow_B L (U/1000) c z := (lngC_slow_bump_range h0 _).1
  have hA : 8000*C ≤ lngC_slow_A C D := by unfold lngC_slow_A; nlinarith
  have hA0 : 0 ≤ lngC_slow_A C D := by linarith
  rw [lngC_slow_force, lngC_slow_force, ← mul_sub, sub_sub_sub_cancel_right, abs_mul]
  refine (mul_le_mul hb (lngC_slow_log_diff hε hL hx hy) (abs_nonneg _) (by positivity)).trans ?_
  unfold lngC_slow_Q
  calc
    _ = 8000*C * L^2 * (‖v‖ * |x-y| / U *
        (lngC_slow_B L (U/1000) c z / (ε+|x|) + Real.exp (-L) / (ε+|x|))) := by ring
    _ ≤ _ := by gcongr <;> norm_num

lemma lngC_slow_force_mark {L ε C D a U s x : ℝ} (hL : 1 ≤ L)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (h : ∀ x, ‖fderiv ℝ ec_theta x‖ ≤ C)
    (h' : ∀ x y, ‖fderiv ℝ ec_theta x - fderiv ℝ ec_theta y‖ ≤ D * ‖x - y‖)
    (ha : 0 < a) (hU : 0 < U) (hs : s ∈ Icc 0 a) (c z z' : Phase)
    (hx : |lngC_slow_log ε x| ≤ L) (v : Pos) :
    |lngC_slow_force L ε a (U/1000) c z s x v - lngC_slow_force L ε a (U/1000) c z' s x v| ≤
      lngC_slow_A C D * L^3 * (‖v‖ * ‖z-z'‖ / U^2) := by
  have h0 := zero_le_one.trans hL
  have hb := lngC_slow_G_diff hL hC hD h h' ha (show 0 < U/1000 by positivity) hs c z z' v
  have hx' : |lngC_slow_log ε x - L| ≤ 2*L := by
    linarith [abs_sub (lngC_slow_log ε x) L, abs_of_nonneg h0]
  rw [lngC_slow_force,lngC_slow_force, ← sub_mul, abs_mul]
  refine (mul_le_mul hb hx' (abs_nonneg _) (by positivity)).trans ?_
  calc
    _ = 4000000*(D+2*C+C^2) * L^3 * (‖v‖ * ‖z-z'‖ / U^2) := by ring
    _ ≤ _ := by gcongr; unfold lngC_slow_A; linarith

end ChaosF.Proofs
