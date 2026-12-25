module

public import ChaosF.Section7.Proofs.ArrTubeRequest

/-! # Transfer between bounded-speed reference windows with the same codes -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7

private lemma arr_tube_clamp_time {a b a' b' t ε : ℝ}
    (h : t ∈ Icc a b) (hab : a' ≤ b') (ha : |a - a'| ≤ ε) (hb : |b - b'| ≤ ε) :
    ∃ v ∈ Icc a' b', |t - v| ≤ ε := by
  refine ⟨max a' (min b' t), ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, ?_⟩
  have ha' := (abs_le.mp ha).1
  have hb' := (abs_le.mp hb).2
  apply abs_le.mpr
  constructor
  · have h₁ : a' ≤ t + ε := by linarith [h.1]
    have h₂ : min b' t ≤ t + ε :=
      (min_le_right _ _).trans (le_add_of_nonneg_right ((abs_nonneg _).trans ha))
    linarith [max_le h₁ h₂]
  · have h₁ : t - ε ≤ b' := by linarith [h.2]
    have h₂ : t - ε ≤ t := by linarith [(abs_nonneg _).trans ha]
    linarith [(le_min h₁ h₂).trans (le_max_right a' (min b' t))]

theorem arr_tube_moderate_transfer {F : Pred} {s : ℝ} {N : ℕ} {pad Cf cf : ℝ}
    (h : arr_WindowSetup F s N pad Cf cf) {W W' : arr_Window}
    (hv : W.Valid F N) (hv' : W'.Valid F N) {y u : ℝ} (hy : scRf N ≤ y)
    (_hf : ‖W.w.2‖ ≤ (N : ℝ)^2) (hf' : ‖W'.w.2‖ ≤ (N : ℝ)^2)
    {g g' : TubeIndex} (hg : arr_TubeClose (N:=N) W.w.1 W.w.2 W.l g)
    (hg' : arr_TubeClose (N:=N) W'.w.1 W'.w.2 W'.l g)
    (hr : arr_TubeClose (N:=N) W.w.1 W.w.2 W.r g')
    (hr' : arr_TubeClose (N:=N) W'.w.1 W'.w.2 W'.r g')
    {z : Phase} (hz : arr_Window.Bounded N z) (hit : W.Hit F.E s y u z) :
    ∃ t ∈ Icc W'.l W'.r, ‖(F.E.φ t s W'.w).1 - (F.E.φ t s z).1‖ ≤ 4*y := by
  obtain ⟨t, ht, hpos, _⟩ := hit
  obtain ⟨hx, hw, hl⟩ := arr_tube_close hg hg'
  have hR := (arr_tube_close hr hr').2.2
  obtain ⟨v, hv₀, htv⟩ := arr_tube_clamp_time ht (hv'.2.1) hl hR
  have ht₀ : t ∈ Icc F.α F.θ := ⟨hv.1.trans ht.1, ht.2.trans hv.2.2.1⟩
  have hv₁ : v ∈ Icc F.α F.θ := ⟨hv'.1.trans hv₀.1, hv₀.2.trans hv'.2.2.1⟩
  have hs := h.in_time h.time
  have htE := h.in_time ht₀
  have hvE := h.in_time hv₁
  have hinit : ‖W.w - W'.w‖ ≤ 2 * tubeMesh N := by
    rw [Prod.norm_def]; exact max_le hx hw
  have hflow : ‖(F.E.φ t s W.w).1 - (F.E.φ t s W'.w).1‖ ≤ 4 * tubeMesh N :=
    (norm_fst_le (F.E.φ t s W.w - F.E.φ t s W'.w)).trans
      ((arr_tube_flow h.env hs htE h.small (h.gap ht₀ h.time) _ _).trans
        (by linarith only [hinit]))
  have hmw := out_ref_position_modulus h.env hs W'.w htE hvE
  have hmz := out_ref_position_modulus h.env hs z htE hvE
  have hN : 2 ≤ N := by have := h.pop; omega
  have hn : (16 : ℝ) ≤ N := by exact_mod_cast h.pop
  have hn₀ : (0 : ℝ) < N := by linarith
  have hF : 0 ≤ Cf * F.E.T := mul_nonneg h.env.data.C_pos.le (hs.1.trans hs.2)
  have hmesh₀ := tube_mesh_pos N hN
  have hspeed : (‖W'.w.2‖ + Cf * F.E.T) + (‖z.2‖ + Cf * F.E.T) ≤
      (N : ℝ)^2 + 3 * N := by linarith only [hf', hz.2.trans h.speed, h.force]
  have hmove : ‖(F.E.φ t s W'.w).1 - (F.E.φ v s W'.w).1‖ +
      ‖(F.E.φ t s z).1 - (F.E.φ v s z).1‖ ≤ ((N : ℝ)^2 + 3 * N) * (2 * tubeMesh N) := by
    exact ((add_le_add hmw hmz).trans_eq (add_mul _ _ _).symm).trans (mul_le_mul hspeed htv (abs_nonneg _) (by positivity))
  have hsum : 4 * tubeMesh N + ((N : ℝ)^2 + 3 * N) * (2 * tubeMesh N) ≤ y := by
    have hp : (N : ℝ)^2 ≤ (N : ℝ)^5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hrough : 4 + ((N : ℝ)^2 + 3 * N) * 2 ≤ 32 * (N : ℝ)^5 := by
      nlinarith only [hp, mul_nonneg (show 0 ≤ (N : ℝ) - 1 by linarith) hn₀.le, hn]
    refine le_trans ?_ (h.mesh.trans hy)
    unfold tubeMesh
    calc
      _ = (4 + ((N : ℝ)^2 + 3 * N) * 2) * (1 / (N : ℝ)^6) := by ring
      _ ≤ 32 * (N : ℝ)^5 * (1 / (N : ℝ)^6) := mul_le_mul_of_nonneg_right hrough (by positivity)
      _ = _ := by field_simp
  have hy₀ : 0 ≤ y := (div_nonneg (by norm_num : (0:ℝ) ≤ 32) hn₀.le).trans (h.mesh.trans hy)
  refine ⟨v, hv₀, ?_⟩
  calc
    _ ≤ ‖(F.E.φ v s W'.w).1 - (F.E.φ t s W'.w).1‖ + ‖(F.E.φ t s W'.w).1 - (F.E.φ v s z).1‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖(F.E.φ t s W'.w).1 - (F.E.φ v s W'.w).1‖ +
        (‖(F.E.φ t s W.w).1 - (F.E.φ t s W'.w).1‖ +
          (‖(F.E.φ t s z).1 - (F.E.φ t s W.w).1‖ + ‖(F.E.φ t s z).1 - (F.E.φ v s z).1‖)) := by
      rw [norm_sub_rev (F.E.φ v s W'.w).1 (F.E.φ t s W'.w).1]
      gcongr
      have h₁ := norm_sub_le_norm_sub_add_norm_sub (F.E.φ t s W'.w).1 (F.E.φ t s W.w).1 (F.E.φ v s z).1
      have h₂ := norm_sub_le_norm_sub_add_norm_sub (F.E.φ t s W.w).1 (F.E.φ t s z).1 (F.E.φ v s z).1
      rw [norm_sub_rev (F.E.φ t s W'.w).1 (F.E.φ t s W.w).1] at h₁
      rw [norm_sub_rev (F.E.φ t s W.w).1 (F.E.φ t s z).1] at h₂
      linarith
    _ ≤ _ := by linarith only [hflow, hpos, hmove, hsum, hy₀]

end ChaosF.Proofs
