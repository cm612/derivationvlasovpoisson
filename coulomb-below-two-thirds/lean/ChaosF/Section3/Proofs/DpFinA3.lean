module

public import ChaosF.Section3.Proofs.DpFinA2
public import ChaosF.Section3.Proofs.DpCountA

/-! # Part F, Section 3: helpers for the numerics of `DpFinA` (prefix `dpfa3_`)

Powers, inverses, absorption and the algebra of the mean and size bounds. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset

lemma dpfa3_pow (N : ℕ) (hN : 2 ≤ N) (a : ℝ) (k : ℕ) : sc a N ^ k = sc ((k : ℝ) * a) N := by
  have hp := dpfa2_pos N hN
  unfold sc
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
  congr 1
  ring

lemma dpfa3_sq (N : ℕ) (hN : 2 ≤ N) (a : ℝ) : sc a N ^ 2 = sc (2 * a) N := by
  rw [dpfa3_pow N hN a 2]; norm_num

lemma dpfa3_cube (N : ℕ) (hN : 2 ≤ N) (a : ℝ) : sc a N ^ 3 = sc (3 * a) N := by
  rw [dpfa3_pow N hN a 3]; norm_num

lemma dpfa3_inv (N : ℕ) (hN : 2 ≤ N) (a : ℝ) : (sc a N)⁻¹ = sc (-a) N := by
  unfold sc
  rw [Real.rpow_neg (dpfa2_pos N hN).le]

lemma dpfa3_one (N : ℕ) (hN : 2 ≤ N) : (N : ℝ) = sc 1 N := by
  unfold sc; simp

lemma dpfa3_two_le (N : ℕ) (hN : 2 ^ 1000 ≤ N) : (2 : ℝ) ≤ sc (1 / 1000) N := by
  have hN' : ((2 : ℝ) ^ (1000 : ℕ)) ≤ (N : ℝ) := by exact_mod_cast hN
  have key : ((2 : ℝ) ^ (1000 : ℕ)) ^ ((1 : ℝ) / 1000) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  unfold sc
  calc (2 : ℝ) = ((2 : ℝ) ^ (1000 : ℕ)) ^ ((1 : ℝ) / 1000) := key.symm
    _ ≤ (N : ℝ) ^ ((1 : ℝ) / 1000) := Real.rpow_le_rpow (by positivity) hN' (by norm_num)

lemma dpfa3_big (c e : ℝ) (he : 0 < e) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → c ≤ sc e N := by
  obtain ⟨N₀, h⟩ := dpfa2_absorb c 0 (-e) (by linarith)
  refine ⟨max 2 N₀, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have h1 : c * sc (-e) N ≤ 1 := by
    have := h N (le_trans (le_max_right _ _) hN)
    simpa [pow_zero, mul_one] using this
  have hpos : 0 < sc e N := dpfa2_sc_pos N hN2 e
  have hh : sc (-e) N * sc e N = 1 := by
    rw [dpfa2_mul N hN2, neg_add_cancel, dpfa2_zero]
  calc c = c * (sc (-e) N * sc e N) := by rw [hh, mul_one]
    _ = (c * sc (-e) N) * sc e N := by ring
    _ ≤ 1 * sc e N := mul_le_mul_of_nonneg_right h1 hpos.le
    _ = sc e N := one_mul _

/-- Absorption: `C L^q sc T ≤ sc S` for large `N` when `T < S`. -/
lemma dpfa3_abs (C : ℝ) (q : ℕ) (T S : ℝ) (h : T < S) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → C * logScale N ^ q * sc T N ≤ sc S N := by
  obtain ⟨N₀, hN₀⟩ := dpfa2_absorb C q (T - S) (by linarith)
  refine ⟨N₀, fun N hN hN2 => ?_⟩
  have h1 := hN₀ N hN
  have hsp : sc T N = sc (T - S) N * sc S N := by
    rw [dpfa2_mul N hN2]; congr 1; ring
  rw [hsp]
  have hS0 : 0 ≤ sc S N := (dpfa2_sc_pos N hN2 S).le
  calc C * logScale N ^ q * (sc (T - S) N * sc S N)
      = (C * logScale N ^ q * sc (T - S) N) * sc S N := by ring
    _ ≤ 1 * sc S N := mul_le_mul_of_nonneg_right h1 hS0
    _ = sc S N := one_mul _

lemma dpfa3_q3 (N : ℕ) (hN : 2 ≤ N) (a b c d : ℝ) :
    sc a N * sc b N * sc c N / sc d N = sc (a + b + c - d) N := by
  have hp := dpfa2_pos N hN
  unfold sc
  simp only [Real.rpow_add hp, Real.rpow_sub hp] <;> ring

lemma dpfa3_minmax (x : ℝ) (hx : 0 < x) : min 1 x * max 1 x = x := by
  rcases le_total x 1 with h | h
  · rw [min_eq_right h, max_eq_left h, mul_one]
  · rw [min_eq_left h, max_eq_right h, one_mul]

lemma dpfa3_Yid (c₂ L k s A D P S2 : ℝ) (hc : c₂ ≠ 0) (hL : L ≠ 0) (hA : A ≠ 0) (hD : D ≠ 0)
    (hP : 0 < P) (hS : S2 ≠ 0) :
    k * (A * D * min 1 P / S2) * max 1 P * s * (4 / (c₂ * (A * D) * P / (L ^ 2 * S2))) * L
      = 4 / c₂ * L ^ 3 * k * s * (min 1 P * max 1 P / P) := by
  have hP' : P ≠ 0 := hP.ne'
  field_simp

lemma dpfa3_Xn (N : ℕ) (hN : 2 ≤ N) (c₂ : ℝ) (hc : 0 < c₂) (lg lU : ℕ) (k X M S2 : ℝ)
    (hS2 : 0 < S2)
    (hM : M = c₂ * (2 ^ lg * sc ed0 N) * (2 ^ lU * sc eU N) / (logScale N ^ 2 * S2))
    (hX : X = k * (2 ^ lg * sc ed0 N * min 1 (2 ^ lU * sc eU N) / S2) * max 1 (2 ^ lU * sc eU N) *
      sc (-(1 / 2000) * eP) N) :
    X * (4 / M) * Real.log (2 * N) = 4 / c₂ * logScale N ^ 3 * k * sc (-(1 / 2000) * eP) N := by
  have hP : 0 < (2 : ℝ) ^ lU * sc eU N := mul_pos (by positivity) (dpfa2_sc_pos N hN _)
  have hD := dpfa2_sc_pos N hN ed0
  have hL : 0 < logScale N := by have := dpc_logScale_ge hN; linarith
  have hLog : Real.log (2 * (N : ℝ)) = logScale N := rfl
  rw [hX, hM, hLog]
  have key := dpfa3_Yid c₂ (logScale N) k (sc (-(1 / 2000) * eP) N) (2 ^ lg) (sc ed0 N)
    (2 ^ lU * sc eU N) S2 hc.ne' hL.ne' (by positivity) hD.ne' hP hS2.ne'
  rw [key, dpfa3_minmax _ hP, div_self hP.ne', mul_one]

lemma dpfa3_mrB_exp (f g u β : ℝ) (hb1 : 7 / 10 ≤ β) (hb2 : β ≤ 739 / 1000) (hf : 0 ≤ f)
    (hg : 0 ≤ g) (hB : f + g + min 0 u ≤ xiStar * eP) (hD : g ≤ 2 * f + 3 * u + 1 / 1000) :
    19 / 10 * eP ≤ g + ed0 + min 0 u - (β - 1) ∧ g + ed0 + min 0 u - (β - 1) ≤ 6 * eP := by
  unfold eP ed0 xiStar eta at *
  rcases le_total u 0 with hu | hu
  · rw [min_eq_right hu] at hB ⊢
    constructor <;> linarith
  · rw [min_eq_left hu] at hB ⊢
    constructor <;> linarith

lemma dpfa3_P8 (P L : ℝ) (hP : 0 < P) (hPL : P ≤ 4 * L ^ 2) (hL : 1 ≤ L) :
    P ^ 8 * (max 1 P⁻¹) ^ 4 ≤ 65536 * L ^ 16 := by
  have hP' : P ≠ 0 := hP.ne'
  have hL16 : 1 ≤ L ^ 16 := one_le_pow₀ hL
  rcases le_total P 1 with h | h
  · have h1 : (1 : ℝ) ≤ P⁻¹ := by rw [inv_eq_one_div]; exact one_le_one_div hP h
    rw [max_eq_right h1]
    have e : P ^ 8 * (P⁻¹) ^ 4 = P ^ 4 := by field_simp
    rw [e]
    have : P ^ 4 ≤ 1 := pow_le_one₀ hP.le h
    linarith
  · have h1 : P⁻¹ ≤ 1 := by rw [inv_eq_one_div, div_le_one hP]; exact h
    rw [max_eq_left h1, one_pow, mul_one]
    calc P ^ 8 ≤ (4 * L ^ 2) ^ 8 := pow_le_pow_left₀ hP.le hPL 8
      _ = 65536 * L ^ 16 := by ring

lemma dpfa3_P6 (P L : ℝ) (hP : 0 < P) (hPL : P ≤ 4 * L ^ 2) (hL : 1 ≤ L) :
    P ^ 6 * (max 1 P⁻¹) ^ 4 ≤ 4096 * L ^ 12 := by
  have hP' : P ≠ 0 := hP.ne'
  have hL12 : 1 ≤ L ^ 12 := one_le_pow₀ hL
  rcases le_total P 1 with h | h
  · have h1 : (1 : ℝ) ≤ P⁻¹ := by rw [inv_eq_one_div]; exact one_le_one_div hP h
    rw [max_eq_right h1]
    have e : P ^ 6 * (P⁻¹) ^ 4 = P ^ 2 := by field_simp
    rw [e]
    have : P ^ 2 ≤ 1 := pow_le_one₀ hP.le h
    linarith
  · have h1 : P⁻¹ ≤ 1 := by rw [inv_eq_one_div, div_le_one hP]; exact h
    rw [max_eq_left h1, one_pow, mul_one]
    calc P ^ 6 ≤ (4 * L ^ 2) ^ 6 := pow_le_pow_left₀ hP.le hPL 6
      _ = 4096 * L ^ 12 := by ring

lemma dpfa3_Ybound (N : ℕ) (hN : 2 ≤ N) (c₂ CR k : ℝ) (hc₂ : 0 < c₂) (hk0 : 0 ≤ k)
    (hk2 : k ≤ CR * sc ep N) (hCR : 0 ≤ CR) :
    4 / c₂ * logScale N ^ 3 * k * sc (-(1 / 2000) * eP) N
      ≤ 4 * CR / c₂ * logScale N ^ 3 * sc (ep + -(1 / 2000) * eP) N := by
  have hs0 : 0 ≤ sc (-(1 / 2000) * eP) N := (dpfa2_sc_pos N hN _).le
  have hL3 : 0 ≤ logScale N ^ 3 := pow_nonneg (by have := dpc_logScale_ge hN; linarith) 3
  have h4 : 0 ≤ 4 / c₂ * logScale N ^ 3 := mul_nonneg (div_nonneg (by norm_num) hc₂.le) hL3
  have hsp : sc ep N * sc (-(1 / 2000) * eP) N = sc (ep + -(1 / 2000) * eP) N :=
    dpfa2_mul N hN _ _
  calc 4 / c₂ * logScale N ^ 3 * k * sc (-(1 / 2000) * eP) N
      = 4 / c₂ * logScale N ^ 3 * (k * sc (-(1 / 2000) * eP) N) := by ring
    _ ≤ 4 / c₂ * logScale N ^ 3 * (CR * sc ep N * sc (-(1 / 2000) * eP) N) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk2 hs0) h4
    _ = 4 * CR / c₂ * logScale N ^ 3 * (sc ep N * sc (-(1 / 2000) * eP) N) := by ring
    _ = 4 * CR / c₂ * logScale N ^ 3 * sc (ep + -(1 / 2000) * eP) N := by rw [hsp]

lemma dpfa3_alg (N n A F P G R1 R2 Mx y D2 : ℝ) (hA : A ≠ 0) (hF : F ≠ 0) (hP : P ≠ 0)
    (hG : G ≠ 0) (hy : y = 40 * A * Mx * R1 * R2) (hD : D2 = G * A / (F ^ 2 * P ^ 3)) :
    N * n ^ 2 * (4 * P) ^ 2 * y ^ 4 * (3 * G) * 4 / D2 ^ 2
      = 16 * 12 * 40 ^ 4 / G * N * n ^ 2 * A ^ 2 * F ^ 4 * (P ^ 8 * Mx ^ 4) * (R1 * R2) ^ 4 := by
  subst hy hD
  field_simp
  ring

lemma dpfa3_chainB (c G N n A F P Mx Rr K L W1 E : ℝ) (hc : 0 ≤ c) (hG : 0 < G) (hN : 0 ≤ N)
    (hn0 : 0 ≤ n) (hnb : n ≤ (K * L ^ 3 + 2) * W1) (hK : 0 ≤ K) (hL : 1 ≤ L) (hW1 : 1 ≤ W1)
    (hA0 : 0 ≤ A) (hAE : A ≤ E) (hF0 : 0 ≤ F) (hFE : F ≤ E)
    (hMx : P ^ 8 * Mx ^ 4 ≤ 65536 * L ^ 16) (hR : 0 ≤ Rr) :
    c / G * N * n ^ 2 * A ^ 2 * F ^ 4 * (P ^ 8 * Mx ^ 4) * Rr ^ 4
      ≤ c * (K + 2) ^ 2 * 65536 * L ^ 22 * (N * W1 ^ 2 * E ^ 6 * (1 / G) * Rr ^ 4) := by
  have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hL
  have a1 : K * L ^ 3 + 2 ≤ (K + 2) * L ^ 3 := by nlinarith
  have a2 : 0 ≤ K * L ^ 3 + 2 := by
    have := mul_nonneg hK (by positivity : (0 : ℝ) ≤ L ^ 3); linarith
  have a3 : (K * L ^ 3 + 2) * W1 ≤ ((K + 2) * L ^ 3) * W1 :=
    mul_le_mul_of_nonneg_right a1 (by linarith)
  have a4 : n ≤ ((K + 2) * L ^ 3) * W1 := hnb.trans a3
  have hn2 : n ^ 2 ≤ (K + 2) ^ 2 * L ^ 6 * W1 ^ 2 := by
    have a5 : n ^ 2 ≤ (((K + 2) * L ^ 3) * W1) ^ 2 := pow_le_pow_left₀ hn0 a4 2
    calc n ^ 2 ≤ (((K + 2) * L ^ 3) * W1) ^ 2 := a5
      _ = (K + 2) ^ 2 * L ^ 6 * W1 ^ 2 := by ring
  have hAF : A ^ 2 * F ^ 4 ≤ E ^ 6 := by
    have hA2 : A ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ hA0 hAE 2
    have hF4 : F ^ 4 ≤ E ^ 4 := pow_le_pow_left₀ hF0 hFE 4
    calc A ^ 2 * F ^ 4 ≤ E ^ 2 * E ^ 4 := mul_le_mul hA2 hF4 (by positivity) (by positivity)
      _ = E ^ 6 := by ring
  have hc' : 0 ≤ c / G * N := mul_nonneg (div_nonneg hc hG.le) hN
  have hR4 : 0 ≤ Rr ^ 4 := by positivity
  have h1 : n ^ 2 * (A ^ 2 * F ^ 4) ≤ (K + 2) ^ 2 * L ^ 6 * W1 ^ 2 * E ^ 6 :=
    mul_le_mul hn2 hAF (by positivity) (by positivity)
  have h2 : n ^ 2 * (A ^ 2 * F ^ 4) * (P ^ 8 * Mx ^ 4)
      ≤ (K + 2) ^ 2 * L ^ 6 * W1 ^ 2 * E ^ 6 * (65536 * L ^ 16) :=
    mul_le_mul h1 hMx (by positivity) (by positivity)
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hc') hR4
  calc c / G * N * n ^ 2 * A ^ 2 * F ^ 4 * (P ^ 8 * Mx ^ 4) * Rr ^ 4
      = c / G * N * (n ^ 2 * (A ^ 2 * F ^ 4) * (P ^ 8 * Mx ^ 4)) * Rr ^ 4 := by ring
    _ ≤ c / G * N * ((K + 2) ^ 2 * L ^ 6 * W1 ^ 2 * E ^ 6 * (65536 * L ^ 16)) * Rr ^ 4 := h3
    _ = c * (K + 2) ^ 2 * 65536 * L ^ 22 * (N * W1 ^ 2 * E ^ 6 * (1 / G) * Rr ^ 4) := by ring

lemma dpfa3_chainA (c G N n A F P Mx Rr L E q0 Mc Zb : ℝ) (hc : 0 ≤ c) (hG : 0 < G)
    (hN : 0 ≤ N) (hA0 : 0 ≤ A) (hAE : A ≤ E) (hF0 : 0 ≤ F) (hFE : F ≤ E)
    (hL : 1 ≤ L) (hP : 0 < P) (hPL : P ≤ 4 * L ^ 2) (hMx : P ^ 6 * Mx ^ 4 ≤ 4096 * L ^ 12)
    (hR : 0 ≤ Rr) (hZ : q0 ^ 2 ≤ Zb) (hMc : F ^ 4 * Mc ^ 2 ≤ E ^ 4)
    (hnAP : n * A * P = q0 * Mc + 2 * A * P) :
    c / G * N * n ^ 2 * A ^ 2 * F ^ 4 * (P ^ 8 * Mx ^ 4) * Rr ^ 4
      ≤ c / G * N * (2 * (Zb * E ^ 4) + 128 * (E ^ 6 * L ^ 4)) * (4096 * L ^ 12) * Rr ^ 4 := by
  have hZ0 : 0 ≤ Zb := le_trans (sq_nonneg q0) hZ
  have hE0 : 0 ≤ E := le_trans hA0 hAE
  have hAP : (A * P) ^ 2 ≤ 16 * E ^ 2 * L ^ 4 := by
    have h1 : A * P ≤ E * (4 * L ^ 2) := mul_le_mul hAE hPL hP.le hE0
    have h2 : (A * P) ^ 2 ≤ (E * (4 * L ^ 2)) ^ 2 := pow_le_pow_left₀ (mul_nonneg hA0 hP.le) h1 2
    calc (A * P) ^ 2 ≤ (E * (4 * L ^ 2)) ^ 2 := h2
      _ = 16 * E ^ 2 * L ^ 4 := by ring
  have hsq : (n * A * P) ^ 2 ≤ 2 * (q0 * Mc) ^ 2 + 128 * E ^ 2 * L ^ 4 := by
    have e : n * A * P = q0 * Mc + 2 * (A * P) := by rw [hnAP]; ring
    rw [e]
    nlinarith [sq_nonneg (q0 * Mc - 2 * (A * P)), hAP]
  have hq2 : F ^ 4 * (q0 * Mc) ^ 2 ≤ q0 ^ 2 * E ^ 4 := by
    have e : F ^ 4 * (q0 * Mc) ^ 2 = q0 ^ 2 * (F ^ 4 * Mc ^ 2) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left hMc (sq_nonneg q0)
  have hq3 : q0 ^ 2 * E ^ 4 ≤ Zb * E ^ 4 := mul_le_mul_of_nonneg_right hZ (by positivity)
  have hF4' : F ^ 4 ≤ E ^ 4 := pow_le_pow_left₀ hF0 hFE 4
  have hT1 : 128 * E ^ 2 * L ^ 4 * F ^ 4 ≤ 128 * (E ^ 6 * L ^ 4) := by
    have := mul_le_mul_of_nonneg_left hF4' (by positivity : (0 : ℝ) ≤ 128 * E ^ 2 * L ^ 4)
    calc 128 * E ^ 2 * L ^ 4 * F ^ 4 ≤ 128 * E ^ 2 * L ^ 4 * E ^ 4 := this
      _ = 128 * (E ^ 6 * L ^ 4) := by ring
  have hF4 : F ^ 4 * (n * A * P) ^ 2 ≤ 2 * (Zb * E ^ 4) + 128 * (E ^ 6 * L ^ 4) := by
    calc F ^ 4 * (n * A * P) ^ 2 ≤ F ^ 4 * (2 * (q0 * Mc) ^ 2 + 128 * E ^ 2 * L ^ 4) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 2 * (F ^ 4 * (q0 * Mc) ^ 2) + 128 * E ^ 2 * L ^ 4 * F ^ 4 := by ring
      _ ≤ 2 * (q0 ^ 2 * E ^ 4) + 128 * (E ^ 6 * L ^ 4) := by linarith [hq2, hT1]
      _ ≤ 2 * (Zb * E ^ 4) + 128 * (E ^ 6 * L ^ 4) := by linarith [hq3]
  have hPos : 0 ≤ c / G * N * Rr ^ 4 :=
    mul_nonneg (mul_nonneg (div_nonneg hc hG.le) hN) (by positivity)
  have hWt : 0 ≤ 2 * (Zb * E ^ 4) + 128 * (E ^ 6 * L ^ 4) := by
    have h1 : 0 ≤ Zb * E ^ 4 := mul_nonneg hZ0 (by positivity)
    have h2 : 0 ≤ E ^ 6 * L ^ 4 := by positivity
    linarith
  calc c / G * N * n ^ 2 * A ^ 2 * F ^ 4 * (P ^ 8 * Mx ^ 4) * Rr ^ 4
      = (c / G * N * Rr ^ 4) * (F ^ 4 * (n * A * P) ^ 2) * (P ^ 6 * Mx ^ 4) := by ring
    _ ≤ (c / G * N * Rr ^ 4) * (2 * (Zb * E ^ 4) + 128 * (E ^ 6 * L ^ 4)) * (4096 * L ^ 12) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hF4 hPos) hMx (by positivity) (mul_nonneg hPos hWt)
    _ = c / G * N * (2 * (Zb * E ^ 4) + 128 * (E ^ 6 * L ^ 4)) * (4096 * L ^ 12) * Rr ^ 4 := by ring

lemma dpfa3_idB (N : ℕ) (hN : 2 ≤ N) (w E0 H x b : ℝ) :
    (N : ℝ) * sc w N ^ 2 * sc E0 N ^ 6 * (1 / sc H N) * (sc x N * sc b N) ^ 4
      = sc (1 + 2 * w + 6 * E0 + -H + 4 * (x + b)) N := by
  rw [dpfa3_one N hN, dpfa3_sq N hN w, dpfa3_pow N hN E0 6, dpfa2_mul N hN x b,
    dpfa3_pow N hN (x + b) 4, one_div, dpfa3_inv N hN H]
  simp only [dpfa2_mul N hN]
  congr 1 <;> push_cast <;> ring

lemma dpfa3_idA1 (N : ℕ) (hN : 2 ≤ N) (E0 H x b Tz : ℝ) :
    (N : ℝ) * (1 / sc H N) * (sc x N * sc b N) ^ 4 * sc E0 N ^ 4 * sc Tz N
      = sc (1 + -H + 4 * (x + b) + 4 * E0 + Tz) N := by
  rw [dpfa3_one N hN, dpfa2_mul N hN x b, dpfa3_pow N hN (x + b) 4, dpfa3_pow N hN E0 4,
    one_div, dpfa3_inv N hN H]
  simp only [dpfa2_mul N hN]
  congr 1 <;> push_cast <;> ring

lemma dpfa3_idA2 (N : ℕ) (hN : 2 ≤ N) (E0 H x b : ℝ) :
    (N : ℝ) * (1 / sc H N) * (sc x N * sc b N) ^ 4 * sc E0 N ^ 6
      = sc (1 + -H + 4 * (x + b) + 6 * E0) N := by
  rw [dpfa3_one N hN, dpfa2_mul N hN x b, dpfa3_pow N hN (x + b) 4, dpfa3_pow N hN E0 6,
    one_div, dpfa3_inv N hN H]
  simp only [dpfa2_mul N hN]
  congr 1 <;> push_cast <;> ring

/-- `F · max(1, c/F) ≤ E` type bound: `F^4 · max(1, c/F)^2 ≤ E^4` for `0 < F ≤ E`, `c ≤ E`. -/
lemma dpfa3_Mc (F c E : ℝ) (hF : 0 < F) (hFE : F ≤ E) (hcE : c ≤ E) :
    F ^ 4 * (max 1 (c / F)) ^ 2 ≤ E ^ 4 := by
  have hE : 0 ≤ E := le_trans hF.le hFE
  have h1 : 1 ≤ E / F := (one_le_div hF).2 hFE
  have h2 : c / F ≤ E / F := div_le_div_of_nonneg_right hcE hF.le
  have hM : max 1 (c / F) ≤ E / F := max_le h1 h2
  have hM0 : 0 ≤ max 1 (c / F) := le_trans zero_le_one (le_max_left _ _)
  have hM2 : (max 1 (c / F)) ^ 2 ≤ (E / F) ^ 2 := pow_le_pow_left₀ hM0 hM 2
  have hF2 : F ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ hF.le hFE 2
  calc F ^ 4 * (max 1 (c / F)) ^ 2 ≤ F ^ 4 * (E / F) ^ 2 :=
        mul_le_mul_of_nonneg_left hM2 (by positivity)
    _ = F ^ 2 * E ^ 2 := by field_simp
    _ ≤ E ^ 2 * E ^ 2 := mul_le_mul_of_nonneg_right hF2 (by positivity)
    _ = E ^ 4 := by ring

/-- From `x * sc(ed0) ≤ sc(eD EStar)`, `x ≤ sc(EStar eP)`. -/
lemma dpfa3_leE (N : ℕ) (hN : 2 ≤ N) (x : ℝ) (h : x * sc ed0 N ≤ sc (eD EStar) N) :
    x ≤ sc (EStar * eP) N := by
  have e : sc (eD EStar) N = sc (EStar * eP) N * sc ed0 N := by
    rw [dpfa2_mul N hN]; congr 1; unfold eD; ring
  rw [e] at h
  exact le_of_mul_le_mul_right h (dpfa2_sc_pos N hN ed0)

end ChaosF.Proofs

end
