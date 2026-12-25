module

public import ChaosF.Section3.Proofs.DpHelp

/-! # Part F, Section 3: the cell-count arithmetic for `dp_short` (prefix `dps_`)

`dps_alg_abs` (W4): with `ℓ = min(D₂, H_s min(1, q/p))`, `B = 8 q s_b`, `U_t = 2U`, `D₂ q² U³ = H_s p`, the count factor
`min(4D₂/ℓ, 2H_s/ℓ) + 2` times `C L⁴ (1 + N ℓ B² U_t min(1,U_t³))` is at most `M/100`, `M = c₂ p s_d U/(L² s_β)`,
under the two power facts `hA`, `hBB` (which are the exponent facts of `dpo_log_pow`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- W4: the arithmetic of the window bound of `dp_short`, in real variables. -/
theorem dps_alg_abs (C c₂ L p q Hs D2 ℓ B Ut U sb sd0 sβ N : ℝ) (hC : 0 ≤ C) (hc₂ : 0 < c₂) (hL : 0 < L)
    (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hHs : 0 < Hs) (hD2 : 0 < D2) (hU : 0 < U) (hsb : 0 < sb) (hsd : 0 < sd0)
    (hsβ : 0 < sβ) (hN : 0 ≤ N)
    (hDe : D2 = Hs * p / (q ^ 2 * U ^ 3)) (hℓ : ℓ = min D2 (Hs * min 1 (q / p)))
    (hB : B = 8 * q * sb) (hUt : Ut = 2 * U)
    (hA : 1600 * C * L ^ 6 * sβ ≤ c₂ * sd0 * U)
    (hBB : 1228800 * C * L ^ 6 * (N * Hs * sb ^ 2 * sβ) ≤ c₂ * sd0) :
    (min (4 * D2 / ℓ) (2 * Hs / ℓ) + 2) * (C * L ^ 4 * (1 + N * (ℓ * B ^ 2 * Ut * min 1 (Ut ^ 3))))
      ≤ c₂ * p * sd0 * U / (L ^ 2 * sβ) / 100 := by
  subst hB hUt
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hm : 0 < min 1 (q / p) := lt_min one_pos (div_pos hq0 hp0)
  have hℓ2 : 0 < Hs * min 1 (q / p) := mul_pos hHs hm
  have hℓpos : 0 < ℓ := by rw [hℓ]; exact lt_min hD2 hℓ2
  have hℓD : ℓ ≤ D2 := by rw [hℓ]; exact min_le_left _ _
  have hD2e : D2 * q ^ 2 * U ^ 3 = Hs * p := by
    rw [hDe]; field_simp
  -- the count factor `X`
  have hXℓ : (min (4 * D2 / ℓ) (2 * Hs / ℓ) + 2) * ℓ ≤ 6 * D2 := by
    have h1 : min (4 * D2 / ℓ) (2 * Hs / ℓ) * ℓ ≤ 4 * D2 := by
      calc min (4 * D2 / ℓ) (2 * Hs / ℓ) * ℓ ≤ (4 * D2 / ℓ) * ℓ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hℓpos.le
        _ = 4 * D2 := div_mul_cancel₀ _ hℓpos.ne'
    rw [add_mul]; linarith
  have hX0 : 0 ≤ min (4 * D2 / ℓ) (2 * Hs / ℓ) :=
    le_min (div_nonneg (by linarith) hℓpos.le) (div_nonneg (by linarith) hℓpos.le)
  have hX8 : min (4 * D2 / ℓ) (2 * Hs / ℓ) + 2 ≤ 8 * p := by
    rcases le_total D2 (Hs * min 1 (q / p)) with h | h
    · have hℓe : ℓ = D2 := by rw [hℓ]; exact min_eq_left h
      have h4 : 4 * D2 / ℓ = 4 := by rw [hℓe]; field_simp
      have hmin : min (4 * D2 / ℓ) (2 * Hs / ℓ) ≤ 4 := by rw [h4]; exact min_le_of_left_le le_rfl
      linarith
    · have hℓe : ℓ = Hs * min 1 (q / p) := by rw [hℓ]; exact min_eq_right h
      have hm1 : 1 / p ≤ min 1 (q / p) := by
        apply le_min
        · rw [div_le_one hp0]; exact hp1
        · gcongr
      have hpm : 1 ≤ p * min 1 (q / p) := by
        have := mul_le_mul_of_nonneg_left hm1 hp0.le
        rwa [mul_one_div_cancel hp0.ne'] at this
      have h2 : 2 * Hs / ℓ ≤ 2 * p := by
        rw [hℓe, div_le_iff₀ hℓ2]
        nlinarith [mul_le_mul_of_nonneg_left hpm hHs.le]
      have hmin : min (4 * D2 / ℓ) (2 * Hs / ℓ) ≤ 2 * p := (min_le_right _ _).trans h2
      linarith
  -- the two parts of the bound
  have hsplit : (min (4 * D2 / ℓ) (2 * Hs / ℓ) + 2) * (C * L ^ 4 * (1 + N * (ℓ * (8 * q * sb) ^ 2 * (2 * U) *
      min 1 ((2 * U) ^ 3)))) = (min (4 * D2 / ℓ) (2 * Hs / ℓ) + 2) * C * L ^ 4 +
      C * L ^ 4 * N * ((min (4 * D2 / ℓ) (2 * Hs / ℓ) + 2) * ℓ * ((8 * q * sb) ^ 2 * (2 * U) *
      min 1 ((2 * U) ^ 3))) := by ring
  set X := min (4 * D2 / ℓ) (2 * Hs / ℓ) + 2 with hX
  have hW0 : 0 ≤ (8 * q * sb) ^ 2 * (2 * U) := mul_nonneg (sq_nonneg _) (by linarith)
  have hWm0 : 0 ≤ (8 * q * sb) ^ 2 * (2 * U) * min 1 ((2 * U) ^ 3) :=
    mul_nonneg hW0 (le_min zero_le_one (pow_nonneg (by linarith) 3))
  have hK : X * ℓ * ((8 * q * sb) ^ 2 * (2 * U) * min 1 ((2 * U) ^ 3)) ≤ 6144 * Hs * p * sb ^ 2 * U := by
    have hm' : min 1 ((2 * U) ^ 3) ≤ (2 * U) ^ 3 := min_le_right _ _
    have hXℓ0 : 0 ≤ X * ℓ := mul_nonneg (by linarith) hℓpos.le
    calc X * ℓ * ((8 * q * sb) ^ 2 * (2 * U) * min 1 ((2 * U) ^ 3))
        ≤ 6 * D2 * ((8 * q * sb) ^ 2 * (2 * U) * (2 * U) ^ 3) :=
          mul_le_mul hXℓ (mul_le_mul_of_nonneg_left hm' hW0) hWm0 (by linarith)
      _ = 6144 * sb ^ 2 * U * (D2 * q ^ 2 * U ^ 3) := by ring
      _ = 6144 * Hs * p * sb ^ 2 * U := by rw [hD2e]; ring
  have hCL : 0 ≤ C * L ^ 4 := mul_nonneg hC (by positivity)
  have hCLN : 0 ≤ C * L ^ 4 * N := mul_nonneg hCL hN
  have hM0 : 0 < L ^ 2 * sβ := mul_pos (pow_pos hL 2) hsβ
  have hPA : (min (4 * D2 / ℓ) (2 * Hs / ℓ) + 2) * C * L ^ 4 ≤ c₂ * p * sd0 * U / (L ^ 2 * sβ) / 200 := by
    rw [div_div, le_div_iff₀ (mul_pos hM0 (by norm_num))]
    have h8 : X * C * L ^ 4 ≤ 8 * p * C * L ^ 4 := by
      have := mul_le_mul_of_nonneg_right hX8 hCL
      linarith [show X * C * L ^ 4 = (X) * (C * L ^ 4) by ring,
        show 8 * p * C * L ^ 4 = (8 * p) * (C * L ^ 4) by ring]
    have hkey := mul_le_mul_of_nonneg_left hA hp0.le
    nlinarith [hkey, h8, mul_le_mul_of_nonneg_right h8 (by positivity : (0:ℝ) ≤ L ^ 2 * sβ * 200)]
  have hPB : C * L ^ 4 * N * (6144 * Hs * p * sb ^ 2 * U) ≤ c₂ * p * sd0 * U / (L ^ 2 * sβ) / 200 := by
    rw [div_div, le_div_iff₀ (mul_pos hM0 (by norm_num))]
    have hkey := mul_le_mul_of_nonneg_left hBB (mul_nonneg hp0.le hU.le)
    nlinarith [hkey]
  rw [hsplit]
  have hB' := mul_le_mul_of_nonneg_left hK hCLN
  linarith [hPA, hPB, hB']

lemma dps_sc_sq' {n : ℕ} (hn : 2 ≤ n) (a : ℝ) : sc a n ^ 2 = sc (2 * a) n := by
  have e : 2 * a = a + a := by ring
  rw [e, dps_sc_add (by omega), sq]

/-- W4 in the set-up of `dp_short`: the window count of the cells, with the cell length, width and speed
given by their definitions, and the constant `M` of `dp_short`. -/
theorem dps_w4 (C c₂ : ℝ) (hC : 0 ≤ C) (hc₂ : 0 < c₂) (N : ℕ) (hN : 2 ≤ N) (β : ℝ) (hβ : β ≤ 739 / 1000)
    (lf lg lU : ℕ) (hL : 0 < logScale N)
    (h5 : 1228800 * C / c₂ * logScale N ^ 6 * sc (739 / 1000 + 2 * eb + eH - ed0) N ≤ 1)
    (h6 : 1600 * C / c₂ * logScale N ^ 6 * sc (739 / 1000 - 1 - ed0 - eU) N ≤ 1)
    (ℓ D2 B Ut M : ℝ) (hD2 : D2 = sc eH N * 2 ^ lg / ((2 ^ lf) ^ 2 * (2 ^ lU * sc eU N) ^ 3))
    (hℓ : ℓ = min D2 (sc eH N * min 1 ((2 : ℝ) ^ lf / (2 : ℝ) ^ lg)))
    (hB : B = 8 * 2 ^ lf * sc eb N) (hUt : Ut = 2 * (2 ^ lU * sc eU N))
    (hM : M = c₂ * (2 ^ lg * sc ed0 N) * (2 ^ lU * sc eU N) / (logScale N ^ 2 * sc (β - 1) N)) :
    (min (4 * D2 / ℓ) (2 * sc eH N / ℓ) + 2) *
      (C * logScale N ^ 4 * (1 + (N : ℝ) * (ℓ * B ^ 2 * Ut * min 1 (Ut ^ 3)))) ≤ M / 100 := by
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  have hHs : 0 < sc eH N := dps_sc_pos hN _
  have hsb : 0 < sc eb N := dps_sc_pos hN _
  have hsd : 0 < sc ed0 N := dps_sc_pos hN _
  have hsβ : 0 < sc (β - 1) N := dps_sc_pos hN _
  have hU0 : 0 < sc eU N := dps_sc_pos hN _
  have hp0 : (0 : ℝ) < 2 ^ lg := by positivity
  have hq0 : (0 : ℝ) < 2 ^ lf := by positivity
  have hp1 : (1 : ℝ) ≤ 2 ^ lg := one_le_pow₀ (by norm_num)
  have hq1 : (1 : ℝ) ≤ 2 ^ lf := one_le_pow₀ (by norm_num)
  have hw1 : (1 : ℝ) ≤ 2 ^ lU := one_le_pow₀ (by norm_num)
  have hUpos : 0 < 2 ^ lU * sc eU N := mul_pos (by positivity) hU0
  have hD2pos : 0 < D2 := by
    rw [hD2]
    exact div_pos (mul_pos hHs hp0) (mul_pos (pow_pos hq0 _) (pow_pos hUpos _))
  have hsdU : sc ed0 N * sc eU N ≤ sc ed0 N * (2 ^ lU * sc eU N) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hU0.le hw1) hsd.le
  -- the power facts
  have hA : 1600 * C * logScale N ^ 6 * sc (β - 1) N ≤ c₂ * sc ed0 N * (2 ^ lU * sc eU N) := by
    have hx : 1600 * C * logScale N ^ 6 * sc (739 / 1000 - 1 - ed0 - eU) N ≤ c₂ := by
      have e : 1600 * C / c₂ * logScale N ^ 6 * sc (739 / 1000 - 1 - ed0 - eU) N
          = (1600 * C * logScale N ^ 6 * sc (739 / 1000 - 1 - ed0 - eU) N) / c₂ := by ring
      rw [e, div_le_one hc₂] at h6
      exact h6
    have hy : 0 ≤ sc (ed0 + eU) N := (dps_sc_pos hN _).le
    have hsplit_e : sc (739 / 1000 - 1) N = sc (739 / 1000 - 1 - ed0 - eU) N * sc (ed0 + eU) N := by
      unfold sc
      rw [← Real.rpow_add (by linarith)]
      congr 1; ring
    have hsβ_le : sc (β - 1) N ≤ sc (739 / 1000 - 1) N := dps_sc_mono hN1 (by linarith)
    have hC6 : 0 ≤ 1600 * C * logScale N ^ 6 := mul_nonneg (mul_nonneg (by norm_num) hC) (by positivity)
    calc 1600 * C * logScale N ^ 6 * sc (β - 1) N
        ≤ 1600 * C * logScale N ^ 6 * sc (739 / 1000 - 1) N := mul_le_mul_of_nonneg_left hsβ_le hC6
      _ = (1600 * C * logScale N ^ 6 * sc (739 / 1000 - 1 - ed0 - eU) N) * sc (ed0 + eU) N := by
          rw [hsplit_e]; ring
      _ ≤ c₂ * sc (ed0 + eU) N := mul_le_mul_of_nonneg_right hx hy
      _ = c₂ * (sc ed0 N * sc eU N) := by rw [dps_sc_add hN1]
      _ ≤ c₂ * (sc ed0 N * (2 ^ lU * sc eU N)) := mul_le_mul_of_nonneg_left hsdU hc₂.le
      _ = c₂ * sc ed0 N * (2 ^ lU * sc eU N) := by ring
  have hBB : 1228800 * C * logScale N ^ 6 * ((N : ℝ) * sc eH N * sc eb N ^ 2 * sc (β - 1) N)
      ≤ c₂ * sc ed0 N := by
    have e1 : (N : ℝ) = sc 1 N := by unfold sc; rw [Real.rpow_one]
    have hid : (N : ℝ) * sc eH N * sc eb N ^ 2 * sc (β - 1) N = sc (1 + eH + 2 * eb + (β - 1)) N := by
      rw [e1, dps_sc_sq' hN]
      rw [← dps_sc_add hN1, ← dps_sc_add hN1, ← dps_sc_add hN1]
    have hle : sc (1 + eH + 2 * eb + (β - 1)) N ≤ sc (739 / 1000 + 2 * eb + eH) N :=
      dps_sc_mono hN1 (by linarith)
    have hsplit_e : sc (739 / 1000 + 2 * eb + eH) N
        = sc (739 / 1000 + 2 * eb + eH - ed0) N * sc ed0 N := by
      rw [← dps_sc_add hN1]; congr 1; ring
    have hy : 0 ≤ sc (1 + eH + 2 * eb + (β - 1)) N := (dps_sc_pos hN _).le
    have hC6 : 0 ≤ 1228800 * C * logScale N ^ 6 := mul_nonneg (mul_nonneg (by norm_num) hC) (by positivity)
    rw [hid]
    calc 1228800 * C * logScale N ^ 6 * sc (1 + eH + 2 * eb + (β - 1)) N
        ≤ 1228800 * C * logScale N ^ 6 * sc (739 / 1000 + 2 * eb + eH) N := mul_le_mul_of_nonneg_left hle hC6
      _ = (1228800 * C / c₂ * logScale N ^ 6 * sc (739 / 1000 + 2 * eb + eH - ed0) N) * (c₂ * sc ed0 N) := by
          rw [hsplit_e]; field_simp
      _ ≤ 1 * (c₂ * sc ed0 N) := by
          apply mul_le_mul_of_nonneg_right h5 (mul_nonneg hc₂.le hsd.le)
      _ = c₂ * sc ed0 N := one_mul _
  have := dps_alg_abs C c₂ (logScale N) (2 ^ lg) (2 ^ lf) (sc eH N) D2 ℓ B Ut (2 ^ lU * sc eU N)
    (sc eb N) (sc ed0 N) (sc (β - 1) N) (N : ℝ) hC hc₂ hL hp1 hq1 hHs hD2pos hUpos hsb hsd hsβ
    (by exact_mod_cast Nat.zero_le N)
    (by rw [hD2]) hℓ (by rw [hB]) (by rw [hUt]) hA hBB
  rw [hM]
  convert this using 2
  ring

/-- W3: the mesh condition `B/U_t ≤ ℓ` of the cells, in real variables. -/
theorem dps_mesh_abs (p q U Hs sb L D2 ℓ B Ut sU S : ℝ) (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hqS : q ≤ S) (hpS : p ≤ S)
    (hHs : 0 < Hs) (hU : 0 < U) (hsb : 0 < sb) (hsU : sU ≤ U)
    (hD2 : D2 = Hs * p / (q ^ 2 * U ^ 3)) (hℓ : ℓ = min D2 (Hs * min 1 (q / p)))
    (hB : B = 8 * q * sb) (hUt : Ut = 2 * U)
    (hA2 : 4 * S * sb ≤ Hs * sU) (hA3 : 16 * L ^ 4 * S ^ 3 * sb ≤ Hs) (hUL : U ≤ 2 * L ^ 2) :
    B / Ut ≤ ℓ := by
  subst hB hUt
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hS0 : 0 ≤ S := by linarith
  have h4 : 4 * q * sb ≤ Hs * U := by
    have h1 : 4 * q * sb ≤ 4 * S * sb := by nlinarith
    have h2 : Hs * sU ≤ Hs * U := mul_le_mul_of_nonneg_left hsU hHs.le
    linarith
  have h4p : 4 * p * sb ≤ Hs * U := by
    have h1 : 4 * p * sb ≤ 4 * S * sb := by nlinarith
    have h2 : Hs * sU ≤ Hs * U := mul_le_mul_of_nonneg_left hsU hHs.le
    linarith
  have hU2pos : 0 < 2 * U := by linarith
  rw [hℓ]
  apply le_min
  · rw [hD2, div_le_div_iff₀ hU2pos (mul_pos (pow_pos hq0 2) (pow_pos hU 3))]
    have hU2 : U ^ 2 ≤ 4 * L ^ 4 := by
      have := pow_le_pow_left₀ hU.le hUL 2
      nlinarith [this]
    have hq3 : q ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ hq0.le hqS 3
    have key : 4 * q ^ 3 * sb * U ^ 2 ≤ Hs * p := by
      have e1 : 4 * q ^ 3 * sb * U ^ 2 ≤ 4 * q ^ 3 * sb * (4 * L ^ 4) :=
        mul_le_mul_of_nonneg_left hU2 (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hq0.le 3)) hsb.le)
      have e2 : 16 * L ^ 4 * q ^ 3 * sb ≤ 16 * L ^ 4 * S ^ 3 * sb := by
        have := mul_le_mul_of_nonneg_right hq3 (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 16)
          (pow_nonneg (sq_nonneg L) 2)) hsb.le)
        nlinarith [this]
      have e3 : Hs ≤ Hs * p := le_mul_of_one_le_right hHs.le hp1
      nlinarith [e1, e2, hA3, e3]
    nlinarith [mul_le_mul_of_nonneg_left key hU2pos.le]
  · have hm : 8 * q * sb / (2 * U) / Hs ≤ min 1 (q / p) := by
      apply le_min
      · rw [div_le_one hHs]
        rw [div_le_iff₀ hU2pos]
        nlinarith [h4]
      · rw [div_div, div_le_div_iff₀ (mul_pos hU2pos hHs) hp0]
        nlinarith [mul_le_mul_of_nonneg_left h4p hq0.le]
    have hm' := (div_le_iff₀ hHs).1 hm
    rw [mul_comm Hs]
    exact hm'

/-- The count of the cells, deterministic: `W1` (window count in cells, `dps_window`). -/
theorem dps_window (φ : ℝ → ℝ → Phase → Phase) (t₀ K C : ℝ) (Z : Config N) (O : Finset (Fin N)) (m : ℕ)
    (hV : VisitOK φ t₀ Z O m K C) (S : Finset (Fin N)) (τ : Fin N → ℝ) (tests : ℕ → VisitTest)
    (ℓ B U s W c : ℝ) (hℓ : 0 < ℓ) (hW : 0 ≤ W) (hc : 0 ≤ c) (hC : 0 ≤ C) (hU0 : 0 ≤ U)
    (hlen : ∀ k, (tests k).len = ℓ) (hB : ∀ k, (tests k).B = B) (hU : ∀ k, (tests k).U = U)
    (hS : ∀ i ∈ S, i ∉ O ∧ τ i ∈ Icc s (s + W) ∧ τ i ∈ Icc 0 c)
    (hT : ∀ i ∈ S, ∀ k : ℕ, (k : ℝ) * ℓ ≤ τ i → τ i ≤ (k : ℝ) * ℓ + ℓ →
      (tests k).Ok φ t₀ N m ∧ ∃ u, (tests k).Hit φ t₀ K u (Z i)) :
    (S.card : ℝ) ≤ (min (W / ℓ) (c / ℓ) + 2) *
      (C * logScale N ^ 4 * (1 + N * (ℓ * B ^ 2 * U * min 1 (U ^ 3)))) := by
  set T := (Finset.Icc ⌊max (s / ℓ) 0⌋₊ ⌊max ((s + W) / ℓ) 0⌋₊ ∩
    Finset.Icc ⌊max (0 / ℓ) 0⌋₊ ⌊max (c / ℓ) 0⌋₊) with hTdef
  set T' : Finset ℕ := S.image fun i => ⌊τ i / ℓ⌋₊ with hT'def
  have hcard := dpl_cells_both s W c ℓ hℓ hW hc
  have hsub : T' ⊆ T := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
    obtain ⟨_, hτs, hτc⟩ := hS i hi
    have hτ0 : 0 ≤ τ i := hτc.1
    rw [hTdef, Finset.mem_inter, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨Nat.floor_le_floor (max_le (div_le_div_of_nonneg_right hτs.1 hℓ.le) (div_nonneg hτ0 hℓ.le)),
      Nat.floor_le_floor (le_max_of_le_left (div_le_div_of_nonneg_right hτs.2 hℓ.le))⟩,
      ⟨by simp, Nat.floor_le_floor (le_max_of_le_left (div_le_div_of_nonneg_right hτc.2 hℓ.le))⟩⟩
  have hTT : (T'.card : ℝ) ≤ T.card := by exact_mod_cast Finset.card_le_card hsub
  have hF0 : 0 ≤ C * logScale N ^ 4 * (1 + N * (ℓ * B ^ 2 * U * min 1 (U ^ 3))) :=
    mul_nonneg (mul_nonneg hC (by positivity))
      (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg N)
        (mul_nonneg (mul_nonneg (mul_nonneg hℓ.le (sq_nonneg B)) hU0) (le_min zero_le_one (pow_nonneg hU0 3)))))
  have hfl : ∀ i ∈ S, ((⌊τ i / ℓ⌋₊ : ℝ) * ℓ ≤ τ i ∧ τ i ≤ (⌊τ i / ℓ⌋₊ : ℝ) * ℓ + ℓ) := by
    intro i hi
    obtain ⟨h1, h2⟩ := dps_floor_cell (τ i) ℓ hℓ (hS i hi).2.2.1
    exact ⟨h1, by linarith [h2]⟩
  have hT_ok : ∀ k ∈ T', (tests k).Ok φ t₀ N m := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
    exact (hT i hi _ (hfl i hi).1 (hfl i hi).2).1
  have hcell : ∀ i ∈ S, ∃ k ∈ T', ∃ u, (tests k).Hit φ t₀ K u (Z i) := by
    intro i hi
    exact ⟨⌊τ i / ℓ⌋₊, Finset.mem_image_of_mem _ hi, (hT i hi _ (hfl i hi).1 (hfl i hi).2).2⟩
  have hcount := dpl_short_count φ t₀ Z O m K C hV S T' tests ℓ B U hT_ok hlen hB hU
    (fun i hi => (hS i hi).1) hcell
  calc (S.card : ℝ) ≤ (T'.card : ℝ) * (C * logScale N ^ 4 * (1 + N * (ℓ * B ^ 2 * U * min 1 (U ^ 3)))) := hcount
    _ ≤ (T.card : ℝ) * (C * logScale N ^ 4 * (1 + N * (ℓ * B ^ 2 * U * min 1 (U ^ 3)))) :=
        mul_le_mul_of_nonneg_right hTT hF0
    _ ≤ (min (W / ℓ) (c / ℓ) + 2) * (C * logScale N ^ 4 * (1 + N * (ℓ * B ^ 2 * U * min 1 (U ^ 3)))) :=
        mul_le_mul_of_nonneg_right hcard hF0

/-- W2: one partner `i` of the recipient `j` is hit by the restarted cell test of `j`, at a time `u` of the cell
`[st, st + ℓ]` with `u ≤ uj`. The restart of `j` (`rr_restart`) is the hypothesis `hz`; the numerical budgets
`hBn` (position) and `hKn` (velocity) are proved in the set-up of `dp_short`. -/
theorem dps_hit_one {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hCh : ChaosData T pad Cf cf f) (D : Block N)
    (hD : D.Physical T pad f) (hpad : D.tf < pad) (hN : 2 ≤ N) (H : Entries N) (hH : H.IsHistory D)
    (uj : ℝ) (hyp : rb_Hyp D H uj) (huj : uj ∈ Icc 0 D.tf) (j : Fin N) (hjk : D.kind j ≠ Cls.secondary)
    (hje : uj ≤ H.entry D j) (z : Phase) (st ℓ B Ut K u : ℝ) (i : Fin N)
    (hst0 : 0 ≤ st) (hu : u ∈ Icc st (st + ℓ)) (huj' : u ≤ uj)
    (hdisp : H.Displaced D u i) (hclose : D.r u i j ≤ sc eb N)
    (hz : ∀ v ∈ Icc st uj, ‖(D.γ v j).2 - (ref D.φ D.t₀ v z).2‖ ≤ 3 * H.eHat D uj j ∧
      ‖(D.γ v j).1 - (ref D.φ D.t₀ v z).1‖ ≤ 3 * H.eHat D uj j * (v - st))
    (heH : 0 ≤ H.eHat D uj j)
    (hBn : 3 * H.eHat D uj j * ℓ + sc eb N + 6 * sc eH N * (D.δ₀ i + H.Amax D u i) ≤ B)
    (hKn : 3 * H.eHat D uj j + (‖(D.γ 0 i).2 - (D.γ 0 j).2‖ + 2 * (Cf * u) + 3 * (D.δ₀ i + H.Amax D u i)
      + 3 * (D.δ₀ j + H.Amax D u j)) + 3 * (D.δ₀ i + H.Amax D u i) ≤ K * Ut) :
    (dphTest D.φ D.t₀ z st ℓ B Ut).Hit D.φ D.t₀ K u (D.γ 0 i) := by
  have hu0 : 0 ≤ u := by linarith [hu.1]
  have huD : u ∈ Icc 0 D.tf := ⟨hu0, huj'.trans huj.2⟩
  have hu_uj : u ∈ Icc 0 uj := ⟨hu0, huj'⟩
  have hie : u ≤ H.entry D i := dps_le_entry D H u huD.2 i hdisp.2.1
  have hik : D.kind i ≠ Cls.secondary := hdisp.1
  have hpos_i := rh_shift D hD hpad hN H hH hyp huj.2 hu_uj hie hik
  have hvi := hyp u hu_uj i hie hik
  have hvj := hyp u hu_uj j (le_trans huj' hje) hjk
  have hrv := rs_relvel_close D hD hpad hCh huD i j
  have hzu := hz u ⟨hu.1, huj'⟩
  have hv : ‖(D.γ u i).2 - (D.γ u j).2‖ ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ + 2 * (Cf * u) + 3 * (D.δ₀ i + H.Amax D u i)
      + 3 * (D.δ₀ j + H.Amax D u j) := by
    have := dps_vel_chain (D.γ u i).2 (D.γ u j).2 (D.bar u i).2 (D.bar u j).2 (D.γ 0 i).2 (D.γ 0 j).2
    linarith [hrv, hvi, hvj]
  have hℓu : 3 * H.eHat D uj j * (u - st) ≤ 3 * H.eHat D uj j * ℓ :=
    mul_le_mul_of_nonneg_left (by linarith [hu.2]) (by linarith)
  exact dph_hit D.φ D.t₀ K z (D.γ 0 i) (D.γ u j) (D.γ u i) u st ℓ B Ut (3 * H.eHat D uj j * ℓ)
    (3 * H.eHat D uj j) (6 * sc eH N * (D.δ₀ i + H.Amax D u i)) (3 * (D.δ₀ i + H.Amax D u i))
    (sc eb N) (‖(D.γ 0 i).2 - (D.γ 0 j).2‖ + 2 * (Cf * u) + 3 * (D.δ₀ i + H.Amax D u i)
      + 3 * (D.δ₀ j + H.Amax D u j)) hu
    (le_trans hzu.2 hℓu)
    hzu.1 hpos_i (hyp u hu_uj i hie hik) hclose hv hBn hKn

/-- The numerical budgets of a partner's cell test (`dps_hit_one`), in real variables. -/
theorem dps_budget (p q sE d0 Hs sb sU Urel Cf u ℓ K Ut δi Ai δj Aj Am eh vn : ℝ)
    (hq1 : 1 ≤ q) (hp1 : 1 ≤ p) (hqE : q ≤ sE) (hpE : p ≤ sE) (hd0 : 0 ≤ d0) (hHs : 0 ≤ Hs) (hsb : 0 ≤ sb)
    (hsU : 0 ≤ sU) (hℓ0 : 0 ≤ ℓ) (hpl : p * ℓ ≤ Hs * q) (hd0E : d0 * sE ≤ Hs) (hH1 : 60 * Hs * d0 ≤ 7 * sb)
    (hCf : (|Cf| + 100) * Hs ≤ sU) (hUsU : sU ≤ Urel) (hUt : Ut = 2 * Urel) (hu0 : 0 ≤ u) (hu2 : u ≤ 2 * Hs)
    (hδi : 0 ≤ δi) (hAi : δi ≤ Ai) (hAi2 : Ai ≤ 2 * q * d0) (hδj : 0 ≤ δj) (hAj : 0 ≤ Aj)
    (hjsum : δj + Aj ≤ 4 * p * d0) (hAm : Am ≤ Aj) (hAm0 : 0 ≤ Am) (heh : eh = 3 * (δj + Aj))
    (hvn : vn ≤ Ut) (hK : 3 ≤ K) :
    3 * eh * ℓ + sb + 6 * Hs * (δi + Ai) ≤ 8 * q * sb ∧
      3 * eh + (vn + 2 * (Cf * u) + 3 * (δi + Ai) + 3 * (δj + Am)) + 3 * (δi + Ai) ≤ K * Ut := by
  have hqd : q * d0 ≤ Hs := by
    have := mul_le_mul_of_nonneg_right hqE hd0; nlinarith
  have hpd : p * d0 ≤ Hs := by
    have := mul_le_mul_of_nonneg_right hpE hd0; nlinarith
  have hsum4 : δi + Ai ≤ 4 * q * d0 := by nlinarith
  have hehle : eh ≤ 12 * p * d0 := by rw [heh]; nlinarith
  have hA1 : 3 * eh * ℓ ≤ 36 * d0 * (Hs * q) := by
    have h1 := mul_le_mul_of_nonneg_right hehle hℓ0
    have h2 := mul_le_mul_of_nonneg_left hpl hd0
    nlinarith
  have hA2 : 6 * Hs * (δi + Ai) ≤ 24 * (Hs * q * d0) := by
    have := mul_le_mul_of_nonneg_left hsum4 (by linarith : (0:ℝ) ≤ 6 * Hs)
    nlinarith
  have hsbq : sb ≤ q * sb := by nlinarith
  have hH2 : 60 * (q * Hs * d0) ≤ 7 * (q * sb) := by
    have := mul_le_mul_of_nonneg_left hH1 (by linarith : (0:ℝ) ≤ q)
    nlinarith
  constructor
  · nlinarith
  · have hehE : 3 * eh ≤ 36 * Hs := by nlinarith
    have hdiE : 3 * (δi + Ai) ≤ 12 * Hs := by nlinarith
    have hdjE : 3 * (δj + Am) ≤ 12 * Hs := by nlinarith
    have hcf : 2 * (Cf * u) ≤ 4 * (|Cf|) * Hs := by
      have h1 : Cf * u ≤ |Cf| * u := mul_le_mul_of_nonneg_right (le_abs_self Cf) hu0
      have h2 : |Cf| * u ≤ |Cf| * (2 * Hs) := mul_le_mul_of_nonneg_left hu2 (abs_nonneg Cf)
      nlinarith
    have hE : (72 + 4 * |Cf|) * Hs ≤ 4 * sU := by nlinarith [abs_nonneg Cf]
    have hK' : 3 * Ut ≤ K * Ut := mul_le_mul_of_nonneg_right hK (by rw [hUt]; linarith)
    nlinarith

end ChaosF.Proofs

end
