module

public import ChaosF.Section3.Proofs.GtMassCover

/-! # Part F, Section 3: the one-mark mass of the general test (`gg_mass`, File 2)

`gg_mass`: the one-mark measure of the hit set `gS` of a general test is `≤ C (lU/B + 1) B³ min(1,U)³`,
and that of the velocity-ball set `gV` is `≤ C (lU/B + 1) B³ min(1,U,R)³` when `B ≤ R`.
The proof covers the slab by a mesh of step `δ ≍ min(B/U, 1)`, bounds each mesh box by
`gm_box_min` (for `gS`) or `gm_ball_box` (for `gV`), and counts the mesh points. -/

@[expose] public section

open MeasureTheory Set Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3

/-- The scale `N^{eH}` is at most any positive `ε` for large `N`. -/
lemma gm_small_H (ε : ℝ) (hε : 0 < ε) : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 1 ≤ N → sc eH N ≤ ε := by
  have hneg : 0 < -eH := by norm_num [eH, eta]
  obtain ⟨N₁, hN₁⟩ := sp_absorb (1 / ε) (-eH) hneg
  refine ⟨N₁, fun N hN hN1 => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le one_pos hN1)
  have hx : 0 < (N : ℝ) ^ eH := Real.rpow_pos_of_pos hN0 _
  have h := hN₁ N hN
  rw [Real.rpow_neg hN0.le] at h
  unfold sc
  have h2 : (N : ℝ) ^ eH * (1 / ε) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h hx.le
    rwa [mul_inv_cancel₀ hx.ne'] at this
  rw [mul_one_div, div_le_one hε] at h2
  exact h2

lemma gm_Cb_nonneg (Cf cf : ℝ) (hCf : 0 ≤ Cf) : 0 ≤ gm_Cb Cf cf := by
  unfold gm_Cb
  have h1 := sp_C0_nonneg
  have h2 : 0 ≤ (gm_J cf).toReal := ENNReal.toReal_nonneg
  exact add_nonneg (mul_nonneg (mul_nonneg hCf h1) h1) (mul_nonneg (mul_nonneg hCf h1) h2)

/-- The number of mesh points: `⌈l/δ⌉ + 1 ≤ C_n (lU/B + 1)` for the mesh step `δ`. -/
lemma gm_count (l B U Kp V Cf pad δ : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hB : 0 < B) (hBU : B ≤ U)
    (hKp : 2 ≤ Kp) (hCf : 0 ≤ Cf) (hpad : 0 < pad) (hV : V = Kp * U / 20)
    (hδ : δ = min (min ((B / 10) / (21 * V)) (1 / (21 * max 1 Cf))) (pad / 8)) :
    0 < δ ∧ ((⌈l / δ⌉₊ : ℝ) + 1 ≤
      (21 / 2 * Kp + 21 * max 1 Cf + 8 / pad + 2) * (l * U / B + 1)) := by
  have hU : 0 < U := lt_of_lt_of_le hB hBU
  have hKpos : 0 < Kp := by linarith
  have hK1 : 0 < max 1 Cf := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hVpos : 0 < V := by rw [hV]; exact div_pos (mul_pos hKpos hU) (by norm_num)
  have ha : 0 < (B / 10) / (21 * V) := div_pos (by linarith) (mul_pos (by norm_num) hVpos)
  have hb : 0 < 1 / (21 * max 1 Cf) := div_pos one_pos (mul_pos (by norm_num) hK1)
  have hc : 0 < pad / 8 := div_pos hpad (by norm_num)
  have hδpos : 0 < δ := by rw [hδ]; exact lt_min (lt_min ha hb) hc
  have hinv : 1 / δ ≤ 1 / ((B / 10) / (21 * V)) + 1 / (1 / (21 * max 1 Cf)) + 1 / (pad / 8) := by
    rw [hδ]
    exact le_trans (gm_inv_min _ _ (lt_min ha hb) hc)
      (add_le_add (gm_inv_min _ _ ha hb) le_rfl)
  have h1a : 1 / ((B / 10) / (21 * V)) = 21 / 2 * Kp * U / B := by
    rw [one_div_div, hV]; field_simp; ring
  have h1b : 1 / (1 / (21 * max 1 Cf)) = 21 * max 1 Cf := by rw [one_div_one_div]
  have h1c : 1 / (pad / 8) = 8 / pad := one_div_div _ _
  have hX : 0 ≤ 21 * max 1 Cf + 8 / pad :=
    add_nonneg (mul_nonneg (by norm_num) hK1.le) (div_nonneg (by norm_num) hpad.le)
  have hq : 0 ≤ l * U / B := div_nonneg (mul_nonneg hl0 hU.le) hB.le
  have hl' : l * (21 * max 1 Cf + 8 / pad) ≤ 21 * max 1 Cf + 8 / pad :=
    mul_le_of_le_one_left hX hl1
  have hx : l / δ ≤ 21 / 2 * Kp * (l * U / B) + (21 * max 1 Cf + 8 / pad) := by
    calc l / δ = l * (1 / δ) := by ring
      _ ≤ l * (1 / ((B / 10) / (21 * V)) + 1 / (1 / (21 * max 1 Cf)) + 1 / (pad / 8)) :=
          mul_le_mul_of_nonneg_left hinv hl0
      _ = 21 / 2 * Kp * (l * U / B) + l * (21 * max 1 Cf + 8 / pad) := by
          rw [h1a, h1b, h1c]; ring
      _ ≤ 21 / 2 * Kp * (l * U / B) + (21 * max 1 Cf + 8 / pad) := by linarith
  have hc1 : (⌈l / δ⌉₊ : ℝ) < l / δ + 1 := Nat.ceil_lt_add_one (div_nonneg hl0 hδpos.le)
  refine ⟨hδpos, ?_⟩
  have hcn : 0 ≤ 21 * max 1 Cf + 8 / pad + 2 := by linarith
  nlinarith [mul_nonneg hcn hq]

/-- The bound of a sum of `m` equal mesh terms. -/
lemma gm_mesh_sum_le (m : ℕ) (Cn Q Y X : ℝ) (hm : (m : ℝ) ≤ Cn * Q) (hY0 : 0 ≤ Y)
    (hCn : 0 ≤ Cn) (hQ : 0 ≤ Q) (hY : Y ≤ X) :
    (m : ℝ) * Y ≤ Cn * X * Q :=
  calc (m : ℝ) * Y ≤ (Cn * Q) * X := mul_le_mul hm hY hY0 (mul_nonneg hCn hQ)
    _ = Cn * X * Q := by ring

theorem gg_mass (T pad Cf cf K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ t₀ ∈ Icc 0 T, ∀ g : GTest, 0 ≤ g.s → 0 ≤ g.l → g.s + g.l ≤ 3 * sc eH N → 0 < g.B →
        g.B ≤ g.U →
        markLaw f t₀ (gS φ t₀ g K) ≤
            ENNReal.ofReal (C * (g.l * g.U / g.B + 1) * g.B ^ 3 * (min 1 g.U) ^ 3) ∧
        ∀ R : ℝ, 0 < R → g.B ≤ R → ∀ v : Pos,
          markLaw f t₀ (gV φ t₀ g K v R) ≤
            ENNReal.ofReal (C * (g.l * g.U / g.B + 1) * g.B ^ 3 * (min (min 1 g.U) R) ^ 3) := by
  rcases le_or_gt pad 0 with hp | hp
  · exact ⟨1, one_pos, 0, fun f hf => absurd hf.pad_pos (not_lt.2 hp)⟩
  obtain ⟨Kp, hKp⟩ : ∃ x : ℝ, x = max K 2 := ⟨_, rfl⟩
  have hKp2 : 2 ≤ Kp := by rw [hKp]; exact le_max_right _ _
  have hKpK : K ≤ Kp := by rw [hKp]; exact le_max_left _ _
  obtain ⟨ε, hε⟩ : ∃ x : ℝ, x = min (pad / 8) (1 / (10 * (1 + |Cf|))) := ⟨_, rfl⟩
  have hεpos : 0 < ε := by
    rw [hε]; exact lt_min (div_pos hp (by norm_num)) (div_pos one_pos (by positivity))
  obtain ⟨N₁, hN₁⟩ := gm_small_H ε hεpos
  obtain ⟨Cn, hCn⟩ : ∃ x : ℝ, x = 21 / 2 * Kp + 21 * max 1 Cf + 8 / pad + 2 := ⟨_, rfl⟩
  obtain ⟨Xs, hXs⟩ : ∃ x : ℝ, x = 2 * gm_Cb Cf cf * (max 1 (21 * Kp / 20)) ^ 3 := ⟨_, rfl⟩
  obtain ⟨Xv, hXv⟩ : ∃ x : ℝ, x = 11 * gm_Cb Cf cf * (max 1 (4 + 5 * Cf)) ^ 3 := ⟨_, rfl⟩
  refine ⟨|Cn * Xs| + |Cn * Xv| + 1, by positivity, N₁, fun f hf φ hφ N hN hN2 t₀ ht₀ g hs hl hsl hB hBU => ?_⟩
  have hCSle : Cn * Xs ≤ |Cn * Xs| + |Cn * Xv| + 1 := by
    linarith [le_abs_self (Cn * Xs), abs_nonneg (Cn * Xv)]
  have hCVle : Cn * Xv ≤ |Cn * Xs| + |Cn * Xv| + 1 := by
    linarith [le_abs_self (Cn * Xv), abs_nonneg (Cn * Xs)]
  obtain ⟨z0, s, l, B, U⟩ := g
  dsimp only at hs hl hsl hB hBU ⊢
  have hCf : 0 < Cf := hf.C_pos
  have hCfa : |Cf| = Cf := abs_of_pos hCf
  have hN1 : 1 ≤ N := by omega
  obtain ⟨H, hHdef⟩ : ∃ x : ℝ, x = sc eH N := ⟨_, rfl⟩
  rw [← hHdef] at hsl
  have hHpos : 0 ≤ H := by rw [hHdef]; unfold sc; positivity
  have hH : H ≤ ε := by rw [hHdef]; exact hN₁ N hN hN1
  rw [hε, hCfa] at hH
  have hHp : H ≤ pad / 8 := le_trans hH (min_le_left _ _)
  have hH' : H ≤ 1 / (10 * (1 + Cf)) := le_trans hH (min_le_right _ _)
  have hH2 : H * (10 * (1 + Cf)) ≤ 1 := (le_div_iff₀ (by positivity)).1 hH'
  have hH10 : H ≤ 1 / 10 := by
    have : H * 10 ≤ H * (10 * (1 + Cf)) := mul_le_mul_of_nonneg_left (by linarith) hHpos
    linarith
  have hCfH : Cf * H ≤ 1 / 10 := by
    have e : H * (10 * (1 + Cf)) = 10 * H + 10 * (Cf * H) := by ring
    linarith
  have hU : 0 < U := lt_of_lt_of_le hB hBU
  obtain ⟨V, hV⟩ : ∃ x : ℝ, x = Kp * U / 20 := ⟨_, rfl⟩
  have hKpos : 0 < Kp := by linarith
  have hVpos : 0 < V := by rw [hV]; exact div_pos (mul_pos hKpos hU) (by norm_num)
  have hKU : 2 * U ≤ Kp * U := mul_le_mul_of_nonneg_right hKp2 hU.le
  have hrV : B / 10 ≤ V := by rw [hV]; linarith
  have hKV : K * U ≤ 20 * V := by
    have e : 20 * V = Kp * U := by rw [hV]; ring
    rw [e]; exact mul_le_mul_of_nonneg_right hKpK hU.le
  obtain ⟨δ, hδ⟩ : ∃ x : ℝ, x = min (min ((B / 10) / (21 * V)) (1 / (21 * max 1 Cf))) (pad / 8) :=
    ⟨_, rfl⟩
  have hK1 : 1 ≤ max 1 Cf := le_max_left _ _
  have hK1pos : 0 < max 1 Cf := lt_of_lt_of_le one_pos hK1
  have hl1 : l ≤ 1 := by linarith
  obtain ⟨hδpos, hcount⟩ := gm_count l B U Kp V Cf pad δ hl hl1 hB hBU hKp2 hCf.le hp hV hδ
  have hδp : δ ≤ pad / 8 := by rw [hδ]; exact min_le_right _ _
  have hδa : δ ≤ (B / 10) / (21 * V) := by rw [hδ]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hδb : δ ≤ 1 / (21 * max 1 Cf) := by
    rw [hδ]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ1 : δ * (21 * V) ≤ B / 10 := (le_div_iff₀ (mul_pos (by norm_num) hVpos)).1 hδa
  have hδ2 : δ * (21 * max 1 Cf) ≤ 1 := (le_div_iff₀ (mul_pos (by norm_num) hK1pos)).1 hδb
  have hδ3 : δ ≤ 1 / 21 := by
    have := mul_le_mul_of_nonneg_left (show (21 : ℝ) ≤ 21 * max 1 Cf by linarith) hδpos.le
    linarith
  have h3H1 : 3 * H + δ ≤ 1 := by linarith
  have hsmall : Cf * (3 * H + δ) ^ 2 ≤ 1 / 4 := by
    have hδC : Cf * δ ≤ 1 / 21 := by
      have := mul_le_mul_of_nonneg_right (le_max_right 1 Cf) hδpos.le
      linarith
    have h1 : (3 * H + δ) ^ 2 ≤ 2 * (9 * H ^ 2 + δ ^ 2) := by
      have e : 2 * (9 * H ^ 2 + δ ^ 2) - (3 * H + δ) ^ 2 = (3 * H - δ) ^ 2 := by ring
      linarith [sq_nonneg (3 * H - δ)]
    have h2 : Cf * H ^ 2 ≤ 1 / 100 := by
      have e : Cf * H ^ 2 = (Cf * H) * H := by ring
      have := mul_le_mul hCfH hH10 hHpos (by norm_num)
      linarith
    have h3 : Cf * δ ^ 2 ≤ 1 / 441 := by
      have e : Cf * δ ^ 2 = (Cf * δ) * δ := by ring
      have := mul_le_mul hδC hδ3 hδpos.le (by norm_num)
      linarith
    have h4 : Cf * (3 * H + δ) ^ 2 ≤ Cf * (2 * (9 * H ^ 2 + δ ^ 2)) :=
      mul_le_mul_of_nonneg_left h1 hCf.le
    have e4 : Cf * (2 * (9 * H ^ 2 + δ ^ 2)) = 18 * (Cf * H ^ 2) + 2 * (Cf * δ ^ 2) := by ring
    linarith
  have hCb0 : 0 ≤ gm_Cb Cf cf := gm_Cb_nonneg Cf cf hCf.le
  -- the `gS` bound
  have hmainS : CoulombCutoff.initialMeasure (f t₀) (gS φ t₀ ⟨z0, s, l, B, U⟩ K) ≤
      ENNReal.ofReal (Cn * Xs * ((l * U / B + 1) * B ^ 3 * (min 1 U) ^ 3)) := by
    have hS := gm_gS_sum T pad Cf cf f hf φ hφ H hHp t₀ ht₀ z0 s l B U V K δ hs hl hsl hB hBU
      hVpos hrV hKV hδpos hδp hδ1 hδ2
    refine hS.trans (le_of_eq_of_le (gm_sum_const _ _ ?_) ?_)
    · exact mul_nonneg hCb0 (mul_nonneg (pow_nonneg (by linarith) 3)
        (pow_nonneg (le_min zero_le_one (by linarith)) 3))
    apply ENNReal.ofReal_le_ofReal
    have hm : ((⌈l / δ⌉₊ + 1 : ℕ) : ℝ) ≤ Cn * (l * U / B + 1) := by
      push_cast; rw [hCn]; exact hcount
    have hmin21 : min 1 (21 * V) ≤ max 1 (21 * Kp / 20) * min 1 U := by
      have e : 21 * V = (21 * Kp / 20) * U := by rw [hV]; ring
      rw [e]; exact gm_min_mul _ _ (by linarith) hU.le
    have h3 : (min 1 (21 * V)) ^ 3 ≤ (max 1 (21 * Kp / 20)) ^ 3 * (min 1 U) ^ 3 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (le_min zero_le_one (by linarith)) hmin21 3
    have h1 : (11 * (B / 10)) ^ 3 ≤ 2 * B ^ 3 := by
      have e : (11 * (B / 10)) ^ 3 = (1331 / 1000) * B ^ 3 := by ring
      rw [e]; nlinarith [pow_nonneg hB.le 3]
    have hD0 : 0 ≤ (min 1 (21 * V)) ^ 3 := pow_nonneg (le_min zero_le_one (by linarith)) 3
    have hY : gm_Cb Cf cf * ((11 * (B / 10)) ^ 3 * (min 1 (21 * V)) ^ 3) ≤
        Xs * (B ^ 3 * (min 1 U) ^ 3) := by
      calc gm_Cb Cf cf * ((11 * (B / 10)) ^ 3 * (min 1 (21 * V)) ^ 3)
          ≤ gm_Cb Cf cf * ((2 * B ^ 3) * ((max 1 (21 * Kp / 20)) ^ 3 * (min 1 U) ^ 3)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 h3 hD0 (by positivity)) hCb0
        _ = Xs * (B ^ 3 * (min 1 U) ^ 3) := by rw [hXs]; ring
    have hY0 : 0 ≤ gm_Cb Cf cf * ((11 * (B / 10)) ^ 3 * (min 1 (21 * V)) ^ 3) :=
      mul_nonneg hCb0 (mul_nonneg (pow_nonneg (by linarith) 3) hD0)
    have hQ : 0 ≤ l * U / B + 1 := by have := div_nonneg (mul_nonneg hl hU.le) hB.le; linarith
    have hCn0 : 0 ≤ Cn := by rw [hCn]; positivity
    calc ((⌈l / δ⌉₊ + 1 : ℕ) : ℝ) * (gm_Cb Cf cf * ((11 * (B / 10)) ^ 3 * (min 1 (21 * V)) ^ 3))
        ≤ Cn * (Xs * (B ^ 3 * (min 1 U) ^ 3)) * (l * U / B + 1) :=
          gm_mesh_sum_le _ Cn _ _ _ hm hY0 hCn0 hQ hY
      _ = Cn * Xs * ((l * U / B + 1) * B ^ 3 * (min 1 U) ^ 3) := by ring
  refine ⟨?_, ?_⟩
  · unfold markLaw
    refine hmainS.trans (ENNReal.ofReal_le_ofReal ?_)
    have hQ : 0 ≤ l * U / B + 1 := by have := div_nonneg (mul_nonneg hl hU.le) hB.le; linarith
    have hmin : 0 ≤ (min 1 U) ^ 3 := pow_nonneg (le_min zero_le_one hU.le) 3
    calc Cn * Xs * ((l * U / B + 1) * B ^ 3 * (min 1 U) ^ 3)
        = (Cn * Xs) * ((l * U / B + 1) * B ^ 3 * (min 1 U) ^ 3) := by ring
      _ ≤ (|Cn * Xs| + |Cn * Xv| + 1) * ((l * U / B + 1) * B ^ 3 * (min 1 U) ^ 3) :=
          mul_le_mul_of_nonneg_right hCSle (mul_nonneg (mul_nonneg hQ (pow_nonneg hB.le 3)) hmin)
      _ = (|Cn * Xs| + |Cn * Xv| + 1) * (l * U / B + 1) * B ^ 3 * (min 1 U) ^ 3 := by ring
  · intro R hR hBR v
    have hgV := gm_gV_sum T pad Cf cf f hf φ hφ H hHp t₀ ht₀ z0 v R s l B U V K δ hs hl hsl hB hBU
      hBR hR.le hVpos hrV hKV hδpos hδp hδ1 hδ2 h3H1 hsmall
    have hVbd : CoulombCutoff.initialMeasure (f t₀) (gV φ t₀ ⟨z0, s, l, B, U⟩ K v R) ≤
        ENNReal.ofReal (Cn * Xv * ((l * U / B + 1) * B ^ 3 * (min 1 R) ^ 3)) := by
      refine hgV.trans (le_of_eq_of_le (gm_sum_const _ _ ?_) ?_)
      · exact mul_nonneg hCb0 (mul_nonneg (pow_nonneg (by linarith) 3)
          (pow_nonneg (le_min zero_le_one (mul_nonneg (by linarith : (0 : ℝ) ≤ 4 + 5 * Cf) hR.le)) 3))
      apply ENNReal.ofReal_le_ofReal
      have hm : ((⌈l / δ⌉₊ + 1 : ℕ) : ℝ) ≤ Cn * (l * U / B + 1) := by
        push_cast; rw [hCn]; exact hcount
      have hc2 : 0 ≤ 4 + 5 * Cf := by linarith
      have hmin2 : min 1 ((4 + 5 * Cf) * R) ≤ max 1 (4 + 5 * Cf) * min 1 R :=
        gm_min_mul _ _ hc2 hR.le
      have h3 : (min 1 ((4 + 5 * Cf) * R)) ^ 3 ≤ (max 1 (4 + 5 * Cf)) ^ 3 * (min 1 R) ^ 3 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (le_min zero_le_one (mul_nonneg hc2 hR.le)) hmin2 3
      have h1 : (22 * (B / 10)) ^ 3 ≤ 11 * B ^ 3 := by
        have e : (22 * (B / 10)) ^ 3 = (10648 / 1000) * B ^ 3 := by ring
        rw [e]; nlinarith [pow_nonneg hB.le 3]
      have hD0 : 0 ≤ (min 1 ((4 + 5 * Cf) * R)) ^ 3 :=
        pow_nonneg (le_min zero_le_one (mul_nonneg hc2 hR.le)) 3
      have hY : gm_Cb Cf cf * ((22 * (B / 10)) ^ 3 * (min 1 ((4 + 5 * Cf) * R)) ^ 3) ≤
          Xv * (B ^ 3 * (min 1 R) ^ 3) := by
        calc gm_Cb Cf cf * ((22 * (B / 10)) ^ 3 * (min 1 ((4 + 5 * Cf) * R)) ^ 3)
            ≤ gm_Cb Cf cf * ((11 * B ^ 3) * ((max 1 (4 + 5 * Cf)) ^ 3 * (min 1 R) ^ 3)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul h1 h3 hD0 (by positivity)) hCb0
          _ = Xv * (B ^ 3 * (min 1 R) ^ 3) := by rw [hXv]; ring
      have hY0 : 0 ≤ gm_Cb Cf cf * ((22 * (B / 10)) ^ 3 * (min 1 ((4 + 5 * Cf) * R)) ^ 3) :=
        mul_nonneg hCb0 (mul_nonneg (pow_nonneg (by linarith) 3) hD0)
      have hQ : 0 ≤ l * U / B + 1 := by have := div_nonneg (mul_nonneg hl hU.le) hB.le; linarith
      have hCn0 : 0 ≤ Cn := by rw [hCn]; positivity
      calc ((⌈l / δ⌉₊ + 1 : ℕ) : ℝ) * (gm_Cb Cf cf * ((22 * (B / 10)) ^ 3 * (min 1 ((4 + 5 * Cf) * R)) ^ 3))
          ≤ Cn * (Xv * (B ^ 3 * (min 1 R) ^ 3)) * (l * U / B + 1) :=
            gm_mesh_sum_le _ Cn _ _ _ hm hY0 hCn0 hQ hY
        _ = Cn * Xv * ((l * U / B + 1) * B ^ 3 * (min 1 R) ^ 3) := by ring
    have hgVS : CoulombCutoff.initialMeasure (f t₀) (gV φ t₀ ⟨z0, s, l, B, U⟩ K v R) ≤
        CoulombCutoff.initialMeasure (f t₀) (gS φ t₀ ⟨z0, s, l, B, U⟩ K) :=
      measure_mono (gV_subset φ t₀ ⟨z0, s, l, B, U⟩ K v R)
    unfold markLaw
    have hQ : 0 ≤ l * U / B + 1 := by have := div_nonneg (mul_nonneg hl hU.le) hB.le; linarith
    have hB3 : 0 ≤ B ^ 3 := pow_nonneg hB.le 3
    rcases le_total (min 1 U) (min 1 R) with hcase | hcase
    · have hmm : min (min 1 U) R = min 1 U :=
        min_eq_left (le_trans hcase (min_le_right _ _))
      rw [hmm]
      refine hgVS.trans (hmainS.trans (ENNReal.ofReal_le_ofReal ?_))
      have hmin : 0 ≤ (min 1 U) ^ 3 := pow_nonneg (le_min zero_le_one hU.le) 3
      calc Cn * Xs * ((l * U / B + 1) * B ^ 3 * (min 1 U) ^ 3)
          = (Cn * Xs) * ((l * U / B + 1) * B ^ 3 * (min 1 U) ^ 3) := by ring
        _ ≤ (|Cn * Xs| + |Cn * Xv| + 1) * ((l * U / B + 1) * B ^ 3 * (min 1 U) ^ 3) :=
            mul_le_mul_of_nonneg_right hCSle (mul_nonneg (mul_nonneg hQ hB3) hmin)
        _ = (|Cn * Xs| + |Cn * Xv| + 1) * (l * U / B + 1) * B ^ 3 * (min 1 U) ^ 3 := by ring
    · have hmm : min (min 1 U) R = min 1 R := le_antisymm
        (le_min ((min_le_left _ _).trans (min_le_left _ _)) (min_le_right _ _))
        (le_min hcase (min_le_right _ _))
      rw [hmm]
      refine hVbd.trans (ENNReal.ofReal_le_ofReal ?_)
      have hmin : 0 ≤ (min 1 R) ^ 3 := pow_nonneg (le_min zero_le_one hR.le) 3
      calc Cn * Xv * ((l * U / B + 1) * B ^ 3 * (min 1 R) ^ 3)
          = (Cn * Xv) * ((l * U / B + 1) * B ^ 3 * (min 1 R) ^ 3) := by ring
        _ ≤ (|Cn * Xs| + |Cn * Xv| + 1) * ((l * U / B + 1) * B ^ 3 * (min 1 R) ^ 3) :=
            mul_le_mul_of_nonneg_right hCVle (mul_nonneg (mul_nonneg hQ hB3) hmin)
        _ = (|Cn * Xs| + |Cn * Xv| + 1) * (l * U / B + 1) * B ^ 3 * (min 1 R) ^ 3 := by ring

end ChaosF.Proofs

end
