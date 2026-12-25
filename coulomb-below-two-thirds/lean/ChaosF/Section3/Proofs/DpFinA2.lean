module

public import ChaosF.Section3.Proofs.DpOk
public import ChaosF.Section3.Proofs.DpCountA
public import ChaosF.Section3.Proofs.DpCountB2
public import ChaosF.Section3.Proofs.DpNum

/-! # Part F, Section 3: helpers for the numerics of `DpFinA` (prefix `dpfa2_`)

Calculus of powers `sc e N = N ^ e`: products, quotients, reciprocals, `min 1`/`max 1`, monotonicity,
absorption of `C L^k N^e` for a negative exponent, and the pure exponent inequalities (linear arithmetic
after unfolding the constants). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset

lemma dpfa2_pos (N : ℕ) (hN : 2 ≤ N) : (0 : ℝ) < N := by
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

lemma dpfa2_sc_pos (N : ℕ) (hN : 2 ≤ N) (a : ℝ) : 0 < sc a N := by
  unfold sc; exact Real.rpow_pos_of_pos (dpfa2_pos N hN) _

lemma dpfa2_mul (N : ℕ) (hN : 2 ≤ N) (a b : ℝ) : sc a N * sc b N = sc (a + b) N := by
  unfold sc; rw [Real.rpow_add (dpfa2_pos N hN)]

lemma dpfa2_div (N : ℕ) (hN : 2 ≤ N) (a b : ℝ) : sc a N / sc b N = sc (a - b) N := by
  unfold sc; rw [Real.rpow_sub (dpfa2_pos N hN)]

lemma dpfa2_zero (N : ℕ) : sc 0 N = 1 := by
  unfold sc; simp

lemma dpfa2_iff (N : ℕ) (hN : 2 ≤ N) (a b : ℝ) : sc a N ≤ sc b N ↔ a ≤ b :=
  dpb2_le N hN a b

lemma dpfa2_mono (N : ℕ) (hN : 2 ≤ N) (a b : ℝ) (h : a ≤ b) : sc a N ≤ sc b N :=
  (dpfa2_iff N hN a b).2 h

lemma dpfa2_ge1 (N : ℕ) (hN : 2 ≤ N) (u : ℝ) (h : 0 ≤ u) : 1 ≤ sc u N := by
  have := dpfa2_mono N hN 0 u h
  rwa [dpfa2_zero] at this

lemma dpfa2_le1 (N : ℕ) (hN : 2 ≤ N) (u : ℝ) (h : u ≤ 0) : sc u N ≤ 1 := by
  have := dpfa2_mono N hN u 0 h
  rwa [dpfa2_zero] at this

lemma dpfa2_min1 (N : ℕ) (hN : 2 ≤ N) (u : ℝ) : min 1 (sc u N) = sc (min 0 u) N := by
  rcases le_total u 0 with h | h
  · rw [min_eq_right h, min_eq_right (dpfa2_le1 N hN u h)]
  · rw [min_eq_left h, dpfa2_zero, min_eq_left (dpfa2_ge1 N hN u h)]

lemma dpfa2_max1 (N : ℕ) (hN : 2 ≤ N) (u : ℝ) : max 1 (sc u N) = sc (max 0 u) N := by
  rcases le_total u 0 with h | h
  · rw [max_eq_left h, dpfa2_zero, max_eq_left (dpfa2_le1 N hN u h)]
  · rw [max_eq_right h, max_eq_right (dpfa2_ge1 N hN u h)]

/-- `a / sc(a') = sc(a - a')` in the form used for `2 sc eH / a`. -/
lemma dpfa2_T (N : ℕ) (hN : 2 ≤ N) (x : ℝ) (e : ℝ) :
    2 * sc e N / sc (e + x) N + 1 = 2 * sc (-x) N + 1 := by
  rw [mul_div_assoc, dpfa2_div N hN, show e - (e + x) = -x by ring]

/-- `sc a * (sc b)⁻¹ * sc c / sc d = sc (a - b + c - d)`. -/
lemma dpfa2_q4 (N : ℕ) (hN : 2 ≤ N) (a b c d : ℝ) :
    sc a N * (sc b N)⁻¹ * sc c N / sc d N = sc (a - b + c - d) N := by
  have hp := dpfa2_pos N hN
  unfold sc
  simp only [Real.rpow_add hp, Real.rpow_sub hp]
  ring

/-- Absorption: a constant times `L^k` times a negative power of `N` is at most `1`. -/
lemma dpfa2_absorb (c : ℝ) (k : ℕ) (e : ℝ) (he : e < 0) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → c * logScale N ^ k * sc e N ≤ 1 := by
  obtain ⟨N₀, h⟩ := dpo_log_pow k c e he
  exact ⟨N₀, fun N hN => by unfold sc; exact h N hN⟩

/-- Case A, size: the exponent of `(Y + 2) T` (with `Y` the count times `4/M`, `T = 2 sc eH/a + 1`). -/
lemma dpfa2_expA (f g u b : ℝ) (hf0 : 0 ≤ f) (hf1 : f ≤ EStar * eP) (hg0 : 0 ≤ g)
    (hg1 : g ≤ EStar * eP) (hu : eU ≤ u) (hb1 : 7 / 10 ≤ b) (hb2 : b ≤ 739 / 1000)
    (hA : xiStar * eP ≤ f + g + min 0 u) :
    max 0 (2 * cStar * eP - f) - (g + ed0 + u - (b - 1))
      + -min 0 (g - min 0 u + xiStar * eP - f) ≤ -(1 / 10000) := by
  unfold eP eU ed0 xiStar EStar cStar eta at *
  simp only [min_def, max_def] at *
  split_ifs at * <;> linarith

/-- The threshold `t = -min 0 ζ` of `a` is between `0` and `EStar eP`. -/
lemma dpfa2_t (f g u : ℝ) (hf1 : f ≤ EStar * eP) (hg0 : 0 ≤ g) :
    0 ≤ -min 0 (g - min 0 u + xiStar * eP - f) ∧
      -min 0 (g - min 0 u + xiStar * eP - f) ≤ EStar * eP := by
  refine ⟨neg_nonneg.2 (min_le_left _ _), ?_⟩
  unfold eP xiStar EStar eta at *
  simp only [min_def, max_def] at *
  split_ifs at * <;> linarith

/-- Case A, size hypothesis `hQ1` (moved from `DpFinA`, same statement). -/
theorem dpfa2_sizeA_body (c₂ CR Ca : ℝ) (hc₂ : 0 < c₂) (hCR : 0 < CR) (hCa : 0 ≤ Ca) (m' : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ β : ℝ, BetaRange β → ∀ (lf lg lU : ℕ) (k X M a n : ℝ),
      likelihoodScale N ≤ k → k ≤ CR * likelihoodScale N →
      (2 : ℝ) ^ lU * sc eU N ≤ 4 * logScale N ^ 2 →
      sc (xiStar * eP) N ≤ 2 ^ lf * 2 ^ lg * min 1 (2 ^ lU * sc eU N) →
      2 ^ lf * sc ed0 N ≤ sc (eD EStar) N → 2 ^ lg * sc ed0 N ≤ sc (eD EStar) N →
      M = c₂ * (2 ^ lg * sc ed0 N) * (2 ^ lU * sc eU N) / (logScale N ^ 2 * sc (β - 1) N) →
      a = sc eH N * min 1 (2 ^ lg * (min 1 (2 ^ lU * sc eU N))⁻¹ * sc (xiStar * eP) N / 2 ^ lf) →
      X = Ca * logScale N ^ m' * k * max 1 (sc (2 * cStar * eP) N / 2 ^ lf) →
      n = X * (4 / M) * Real.log (2 * N) + 2 →
      n * (2 * sc eH N / a + 1) ≤ likelihoodScale N * sc (-(2 / 10000) * eP) N := by
  obtain ⟨N₁, h₁⟩ := dpfa2_absorb 12 0 (-(1 / 20)) (by norm_num)
  obtain ⟨N₂, h₂⟩ := dpfa2_absorb (2 * (12 * Ca * CR / c₂)) (m' + 3)
    (-(1 / 10000) + 2 / 10000 * eP) (by unfold eP eta; norm_num)
  refine ⟨max 2 (max N₁ N₂), fun N hN0 hN β hβ lf lg lU k X M a n hk1 hk2 hU hA hlf hlg hM ha hX hn => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN0
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN0
  have c1 : 12 * sc (-(1 / 20)) N ≤ 1 := by
    have := h₁ N hN1
    simpa using this
  have c2 := h₂ N hN2
  obtain ⟨hb1, hb2⟩ := hβ
  have hNp : (0 : ℝ) < N := dpfa2_pos N hN
  have hL1 : (1 : ℝ) ≤ logScale N := dpc_logScale_ge hN
  have hLpos : 0 < logScale N := by linarith
  have hLSep : likelihoodScale N = sc ep N := rfl
  have hLog : Real.log (2 * (N : ℝ)) = logScale N := rfl
  have hpos : 0 < likelihoodScale N := Real.rpow_pos_of_pos hNp _
  have hk0 : 0 ≤ k := le_trans hpos.le hk1
  obtain ⟨f, hf⟩ : ∃ f : ℝ, (2 : ℝ) ^ lf = sc f N :=
    ⟨Real.log ((2 : ℝ) ^ lf) / Real.log N, (dpb2_eq N hN _ (by positivity)).symm⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, (2 : ℝ) ^ lg = sc g N :=
    ⟨Real.log ((2 : ℝ) ^ lg) / Real.log N, (dpb2_eq N hN _ (by positivity)).symm⟩
  obtain ⟨u, hu'⟩ : ∃ u : ℝ, (2 : ℝ) ^ lU * sc eU N = sc u N :=
    ⟨Real.log ((2 : ℝ) ^ lU * sc eU N) / Real.log N,
      (dpb2_eq N hN _ (mul_pos (by positivity) (dpfa2_sc_pos N hN _))).symm⟩
  have h2lf : (1 : ℝ) ≤ 2 ^ lf := one_le_pow₀ (by norm_num)
  have h2lg : (1 : ℝ) ≤ 2 ^ lg := one_le_pow₀ (by norm_num)
  have h2lU : (1 : ℝ) ≤ 2 ^ lU := one_le_pow₀ (by norm_num)
  have hf0 : 0 ≤ f := (dpfa2_iff N hN 0 f).1 (by rw [dpfa2_zero, ← hf]; exact h2lf)
  have hg0 : 0 ≤ g := (dpfa2_iff N hN 0 g).1 (by rw [dpfa2_zero, ← hg]; exact h2lg)
  have hu0 : eU ≤ u := (dpfa2_iff N hN eU u).1 (by
    rw [← hu']; exact le_mul_of_one_le_left (dpfa2_sc_pos N hN _).le h2lU)
  have hf1 : f ≤ EStar * eP := by
    have h := hlf
    rw [hf, dpfa2_mul N hN] at h
    have := (dpfa2_iff N hN _ _).1 h
    unfold eD at this; linarith
  have hg1 : g ≤ EStar * eP := by
    have h := hlg
    rw [hg, dpfa2_mul N hN] at h
    have := (dpfa2_iff N hN _ _).1 h
    unfold eD at this; linarith
  have hA' : xiStar * eP ≤ f + g + min 0 u := by
    rw [hu'] at hA
    rw [hf, hg, dpfa2_min1 N hN, dpfa2_mul N hN, dpfa2_mul N hN] at hA
    exact (dpfa2_iff N hN _ _).1 hA
  rw [hu'] at ha hM
  rw [hf, hg, dpfa2_min1 N hN, dpfa2_q4 N hN, dpfa2_min1 N hN, dpfa2_mul N hN] at ha
  rw [hf, dpfa2_div N hN, dpfa2_max1 N hN] at hX
  rw [hg] at hM
  have e1 : sc (g + ed0 + u) N = sc g N * sc ed0 N * sc u N := by
    rw [dpfa2_mul N hN, dpfa2_mul N hN]
  have hM2 : M = c₂ * sc (g + ed0 + u) N / (logScale N ^ 2 * sc (β - 1) N) := by
    rw [hM, e1]; ring
  have hinv : 4 / M = 4 * logScale N ^ 2 / c₂ * sc (-(g + ed0 + u - (β - 1))) N := by
    have hr : sc (-(g + ed0 + u - (β - 1))) N = sc (β - 1) N / sc (g + ed0 + u) N := by
      rw [dpfa2_div N hN, show (β - 1) - (g + ed0 + u) = -(g + ed0 + u - (β - 1)) by ring]
    have h1 := (dpfa2_sc_pos N hN (g + ed0 + u)).ne'
    have h2 := (dpfa2_sc_pos N hN (β - 1)).ne'
    rw [hr, hM2]
    field_simp
  have hY : X * (4 / M) * Real.log (2 * N) =
      (4 * Ca / c₂) * logScale N ^ (m' + 3) * k *
        sc (max 0 (2 * cStar * eP - f) + -(g + ed0 + u - (β - 1))) N := by
    rw [hX, hinv, hLog, ← dpfa2_mul N hN (max 0 (2 * cStar * eP - f)) (-(g + ed0 + u - (β - 1)))]
    ring
  obtain ⟨ht0, ht1⟩ := dpfa2_t f g u hf1 hg0
  have hE := dpfa2_expA f g u β hf0 hf1 hg0 hg1 hu0 hb1 hb2 hA'
  have hS0 : 0 < sc (ep + -(2 / 10000) * eP) N := dpfa2_sc_pos N hN _
  have hsc1 : 1 ≤ sc (-min 0 (g - min 0 u + xiStar * eP - f)) N := dpfa2_ge1 N hN _ ht0
  have hst : sc (-min 0 (g - min 0 u + xiStar * eP - f)) N ≤ sc (EStar * eP) N :=
    dpfa2_mono N hN _ _ ht1
  have hB3 : sc (EStar * eP) N ≤ sc (-(1 / 20)) N * sc (ep + -(2 / 10000) * eP) N := by
    have h := dpfa2_mono N hN (EStar * eP) (-(1 / 20) + (ep + -(2 / 10000) * eP))
      (by unfold eP EStar ep eta; norm_num)
    rw [← dpfa2_mul N hN (-(1 / 20)) (ep + -(2 / 10000) * eP)] at h
    exact h
  have hc1S := mul_le_mul_of_nonneg_right c1 hS0.le
  have hT2 : 2 * (2 * sc (-min 0 (g - min 0 u + xiStar * eP - f)) N + 1) ≤
      sc (ep + -(2 / 10000) * eP) N / 2 := by
    linarith
  -- the count term
  have hcoefL : 0 ≤ (12 * Ca / c₂) * logScale N ^ (m' + 3) :=
    mul_nonneg (div_nonneg (by linarith) hc₂.le) (pow_nonneg hLpos.le _)
  have hsA : 0 ≤ sc (max 0 (2 * cStar * eP - f) + -(g + ed0 + u - (β - 1))) N :=
    (dpfa2_sc_pos N hN _).le
  have hP0 : 0 ≤ (4 * Ca / c₂) * logScale N ^ (m' + 3) * k *
      sc (max 0 (2 * cStar * eP - f) + -(g + ed0 + u - (β - 1))) N :=
    mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (by linarith) hc₂.le)
      (pow_nonneg hLpos.le _)) hk0) hsA
  have hTle : 2 * sc (-min 0 (g - min 0 u + xiStar * eP - f)) N + 1 ≤
      3 * sc (-min 0 (g - min 0 u + xiStar * eP - f)) N := by linarith
  have hYT : (4 * Ca / c₂) * logScale N ^ (m' + 3) * k *
      sc (max 0 (2 * cStar * eP - f) + -(g + ed0 + u - (β - 1))) N *
      (2 * sc (-min 0 (g - min 0 u + xiStar * eP - f)) N + 1) ≤
      (12 * Ca / c₂) * logScale N ^ (m' + 3) * k *
        (sc (max 0 (2 * cStar * eP - f) + -(g + ed0 + u - (β - 1))) N *
          sc (-min 0 (g - min 0 u + xiStar * eP - f)) N) := by
    have h := mul_le_mul_of_nonneg_left hTle hP0
    have e2 : (4 * Ca / c₂) * logScale N ^ (m' + 3) * k *
        sc (max 0 (2 * cStar * eP - f) + -(g + ed0 + u - (β - 1))) N *
        (3 * sc (-min 0 (g - min 0 u + xiStar * eP - f)) N) =
        (12 * Ca / c₂) * logScale N ^ (m' + 3) * k *
        (sc (max 0 (2 * cStar * eP - f) + -(g + ed0 + u - (β - 1))) N *
          sc (-min 0 (g - min 0 u + xiStar * eP - f)) N) := by ring
    linarith
  rw [dpfa2_mul N hN] at hYT
  have hk' : k ≤ CR * sc ep N := by
    have := hk2; rw [hLSep] at this; exact this
  have hRHS : likelihoodScale N * sc (-(2 / 10000) * eP) N = sc (ep + -(2 / 10000) * eP) N := by
    rw [← dpfa2_mul N hN]; rfl
  have hE0 : 0 ≤ sc (max 0 (2 * cStar * eP - f) + -(g + ed0 + u - (β - 1)) +
      -min 0 (g - min 0 u + xiStar * eP - f)) N := (dpfa2_sc_pos N hN _).le
  have hk'' : (12 * Ca / c₂) * logScale N ^ (m' + 3) * k *
      sc (max 0 (2 * cStar * eP - f) + -(g + ed0 + u - (β - 1)) +
        -min 0 (g - min 0 u + xiStar * eP - f)) N ≤
      (12 * Ca * CR / c₂) * logScale N ^ (m' + 3) *
        (sc ep N * sc (max 0 (2 * cStar * eP - f) + -(g + ed0 + u - (β - 1)) +
          -min 0 (g - min 0 u + xiStar * eP - f)) N) := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk' hcoefL) hE0
    calc _ ≤ _ := h
      _ = _ := by ring
  have hsplit2 : sc ep N * sc (max 0 (2 * cStar * eP - f) + -(g + ed0 + u - (β - 1)) +
      -min 0 (g - min 0 u + xiStar * eP - f)) N ≤
      sc (-(1 / 10000) + 2 / 10000 * eP) N * sc (ep + -(2 / 10000) * eP) N := by
    rw [dpfa2_mul N hN ep, dpfa2_mul N hN (-(1 / 10000) + 2 / 10000 * eP) (ep + -(2 / 10000) * eP)]
    exact dpfa2_mono N hN _ _ (by linarith [hE])
  have hcoefCR : 0 ≤ (12 * Ca * CR / c₂) * logScale N ^ (m' + 3) := by
    have : 0 ≤ 12 * Ca * CR / c₂ := div_nonneg (by have := mul_nonneg hCa hCR.le; linarith) hc₂.le
    exact mul_nonneg this (pow_nonneg hLpos.le _)
  have hfinalS := mul_le_mul_of_nonneg_left hsplit2 hcoefCR
  have hc2S := mul_le_mul_of_nonneg_right c2 hS0.le
  have hYfin : (4 * Ca / c₂) * logScale N ^ (m' + 3) * k *
      sc (max 0 (2 * cStar * eP - f) + -(g + ed0 + u - (β - 1))) N *
      (2 * sc (-min 0 (g - min 0 u + xiStar * eP - f)) N + 1) ≤
      sc (ep + -(2 / 10000) * eP) N / 2 := by
    calc _ ≤ _ := hYT
      _ ≤ _ := hk''
      _ ≤ _ := hfinalS
      _ = (2 * (12 * Ca * CR / c₂) * logScale N ^ (m' + 3) * sc (-(1 / 10000) + 2 / 10000 * eP) N *
          sc (ep + -(2 / 10000) * eP) N) / 2 := by ring
      _ ≤ 1 * sc (ep + -(2 / 10000) * eP) N / 2 := by linarith [hc2S]
      _ = sc (ep + -(2 / 10000) * eP) N / 2 := by ring
  rw [hRHS, ha, dpfa2_T N hN, hn, hY, add_mul]
  linarith [hYfin, hT2]

end ChaosF.Proofs

end
