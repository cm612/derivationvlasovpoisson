module

public import ChaosF.Section3.Proofs.DpList
public import ChaosF.Section3.Proofs.DpCountB
public import ChaosF.Section3.Proofs.DpCountA
public import ChaosF.Section3.Proofs.DpNum
public import ChaosF.Section3.Proofs.DpOk
public import ChaosF.Section3.Proofs.DpSetup
public import ChaosF.Section3.Proofs.DpFinA2
public import ChaosF.Section3.Proofs.DpFinA3

/-! # Part F, Section 3: numerics for `displaced_recipients` (prefix `dpfa_`)

Pure exponent inequalities in `sc`/`logScale`, one per hypothesis of `dp_list` (`hQ1`: size, `hQ2`: mean)
for the two cases of the triple, and the bounds `19/10 ≤ r+g-v ≤ 6` of `dp_countB` in case B.
All statements are uniform over the triples `(lg, lf, lU)`: `N₀` depends only on the constants. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset

/-- The size hypothesis `hQ1` of `dp_list`. -/
abbrev dpfaQ1 (N : ℕ) (a n : ℝ) : Prop :=
  n * (2 * sc eH N / a + 1) ≤ likelihoodScale N * sc (-(2 / 10000) * eP) N

/-- The mean hypothesis `hQ2` of `dp_list`. -/
abbrev dpfaQ2 (N : ℕ) (U y D2 n : ℝ) : Prop :=
  N * n ^ 2 * (4 * U) ^ 2 * y ^ 4 * (3 * sc eH N) * 4 / D2 ^ 2 ≤
    likelihoodScale N * sc (-(2 / 10000) * eP) N

/-- Case B: the exponent of `m_r = P^(r+g-v)` lies in `[19/10, 6]` (in units of `eP`). -/
theorem dpfa_mrB : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ β : ℝ, BetaRange β →
    ∀ (lf lg lU : ℕ) (S2 : ℝ), S2 = sc (β - 1) N →
    (2 : ℝ) ^ lf * 2 ^ lg * min 1 ((2 : ℝ) ^ lU * sc eU N) ≤ sc (xiStar * eP) N →
    (2 : ℝ) ^ lg ≤ 2 * ((2 : ℝ) ^ lf) ^ 2 * ((2 : ℝ) ^ lU * sc eU N) ^ 3 →
    2 ^ lf * sc ed0 N ≤ sc (eD EStar) N → 2 ^ lg * sc ed0 N ≤ sc (eD EStar) N →
    sc (19 / 10 * eP) N ≤ 2 ^ lg * sc ed0 N * min 1 (2 ^ lU * sc eU N) / S2 ∧
      2 ^ lg * sc ed0 N * min 1 (2 ^ lU * sc eU N) / S2 ≤ sc (6 * eP) N := by
  refine ⟨2 ^ 1000, fun N hNb hN β hβ lf lg lU S2 hS2 hB hD2 hlf hlg => ?_⟩
  obtain ⟨hb1, hb2⟩ := hβ
  have h2 : (2 : ℝ) ≤ sc (1 / 1000) N := dpfa3_two_le N hNb
  obtain ⟨f, hf⟩ : ∃ f : ℝ, (2 : ℝ) ^ lf = sc f N :=
    ⟨Real.log ((2 : ℝ) ^ lf) / Real.log N, (dpb2_eq N hN _ (by positivity)).symm⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, (2 : ℝ) ^ lg = sc g N :=
    ⟨Real.log ((2 : ℝ) ^ lg) / Real.log N, (dpb2_eq N hN _ (by positivity)).symm⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, (2 : ℝ) ^ lU * sc eU N = sc u N :=
    ⟨Real.log ((2 : ℝ) ^ lU * sc eU N) / Real.log N,
      (dpb2_eq N hN _ (mul_pos (by positivity) (dpfa2_sc_pos N hN _))).symm⟩
  have h2lf : (1 : ℝ) ≤ 2 ^ lf := one_le_pow₀ (by norm_num)
  have h2lg : (1 : ℝ) ≤ 2 ^ lg := one_le_pow₀ (by norm_num)
  have hf0 : 0 ≤ f := (dpfa2_iff N hN 0 f).1 (by rw [dpfa2_zero, ← hf]; exact h2lf)
  have hg0 : 0 ≤ g := (dpfa2_iff N hN 0 g).1 (by rw [dpfa2_zero, ← hg]; exact h2lg)
  have hB' : f + g + min 0 u ≤ xiStar * eP := by
    rw [hu, hf, hg, dpfa2_min1 N hN, dpfa2_mul N hN, dpfa2_mul N hN] at hB
    exact (dpfa2_iff N hN _ _).1 hB
  have hD : sc g N ≤ sc (1 / 1000 + (2 * f + 3 * u)) N := by
    have e : sc (1 / 1000 + (2 * f + 3 * u)) N = sc (1 / 1000) N * (sc f N ^ 2 * sc u N ^ 3) := by
      rw [dpfa3_sq N hN f, dpfa3_cube N hN u, dpfa2_mul N hN, dpfa2_mul N hN]
    rw [e]
    have h := hD2
    rw [hg, hf, hu] at h
    have hpos : 0 ≤ sc f N ^ 2 * sc u N ^ 3 :=
      mul_nonneg (sq_nonneg _) (pow_nonneg (dpfa2_sc_pos N hN u).le 3)
    have h2' := mul_le_mul_of_nonneg_right h2 hpos
    linarith
  have hD' : g ≤ 2 * f + 3 * u + 1 / 1000 := by
    have := (dpfa2_iff N hN _ _).1 hD
    linarith
  have hconc : 2 ^ lg * sc ed0 N * min 1 (2 ^ lU * sc eU N) / S2
      = sc (g + ed0 + min 0 u - (β - 1)) N := by
    rw [hg, hu, dpfa2_min1 N hN, hS2, dpfa3_q3 N hN]
  rw [hconc]
  obtain ⟨c1, c2⟩ := dpfa3_mrB_exp f g u β hb1 hb2 hf0 hg0 hB' hD'
  exact ⟨(dpfa2_iff N hN _ _).2 c1, (dpfa2_iff N hN _ _).2 c2⟩

/-- Case A, size hypothesis `hQ1` of `dp_list`, with `n` the threshold of the count `X`. -/
theorem dpfa_sizeA (c₂ CR Ca : ℝ) (hc₂ : 0 < c₂) (hCR : 0 < CR) (hCa : 0 ≤ Ca) (m' : ℕ) :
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
  exact dpfa2_sizeA_body c₂ CR Ca hc₂ hCR hCa m'


/-- Case A, mean hypothesis `hQ2` of `dp_list`. -/
theorem dpfa_meanA (c₂ CR Ca : ℝ) (hc₂ : 0 < c₂) (hCR : 0 < CR) (hCa : 0 ≤ Ca) (m' : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ β : ℝ, BetaRange β → ∀ (lf lg lU : ℕ) (k X M n y D2 : ℝ),
      likelihoodScale N ≤ k → k ≤ CR * likelihoodScale N →
      (2 : ℝ) ^ lU * sc eU N ≤ 4 * logScale N ^ 2 →
      sc (xiStar * eP) N ≤ 2 ^ lf * 2 ^ lg * min 1 (2 ^ lU * sc eU N) →
      2 ^ lf * sc ed0 N ≤ sc (eD EStar) N → 2 ^ lg * sc ed0 N ≤ sc (eD EStar) N →
      M = c₂ * (2 ^ lg * sc ed0 N) * (2 ^ lU * sc eU N) / (logScale N ^ 2 * sc (β - 1) N) →
      y = 40 * 2 ^ lg * (max 1 (2 ^ lU * sc eU N)⁻¹) * sc (xiStar * eP) N * sc eb N →
      D2 = sc eH N * 2 ^ lg / ((2 ^ lf) ^ 2 * (2 ^ lU * sc eU N) ^ 3) →
      X = Ca * logScale N ^ m' * k * max 1 (sc (2 * cStar * eP) N / 2 ^ lf) →
      n = X * (4 / M) * Real.log (2 * N) + 2 →
      N * n ^ 2 * (4 * (2 ^ lU * sc eU N)) ^ 2 * y ^ 4 * (3 * sc eH N) * 4 / D2 ^ 2 ≤
        likelihoodScale N * sc (-(2 / 10000) * eP) N := by
  obtain ⟨N₃, h₃⟩ := dpfa3_abs (2 * (2 * (16 * 12 * 40 ^ 4) * 4096 * ((4 * Ca / c₂) ^ 2 * CR ^ 2)))
    (2 * m' + 18)
    (1 + -eH + 4 * (xiStar * eP + eb) + 4 * (EStar * eP)
      + (2 * ep + 2 * (-(261 / 1000)) + 2 * (-ed0)))
    (ep + -(2 / 10000) * eP) (by unfold ep eP EStar eH xiStar eb ed0 eta; norm_num)
  obtain ⟨N₄, h₄⟩ := dpfa3_abs (2 * (128 * (16 * 12 * 40 ^ 4) * 4096)) 16
    (1 + -eH + 4 * (xiStar * eP + eb) + 6 * (EStar * eP)) (ep + -(2 / 10000) * eP)
    (by unfold ep eP EStar eH xiStar eb eta; norm_num)
  refine ⟨max N₃ N₄, fun N hN0 hN β hβ lf lg lU k X M n y D2 hk1 hk2 hU hA hlf hlg hM hy hD2 hX hn
    => ?_⟩
  have hN3 : N₃ ≤ N := le_trans (le_max_left _ _) hN0
  have hN4 : N₄ ≤ N := le_trans (le_max_right _ _) hN0
  have hL1 : (1 : ℝ) ≤ logScale N := dpc_logScale_ge hN
  have hL0 : 0 ≤ logScale N := by linarith
  have hNp := dpfa2_pos N hN
  have hk0 : 0 ≤ k := le_trans (Real.rpow_pos_of_pos hNp _).le hk1
  have hk' : k ≤ CR * sc ep N := hk2
  have hLog : Real.log (2 * (N : ℝ)) = logScale N := rfl
  have hLS : likelihoodScale N = sc ep N := rfl
  have hPpos : 0 < (2 : ℝ) ^ lU * sc eU N := mul_pos (by positivity) (dpfa2_sc_pos N hN _)
  have hFpos : 0 < (2 : ℝ) ^ lf := by positivity
  have hAE : (2 : ℝ) ^ lg ≤ sc (EStar * eP) N := dpfa3_leE N hN _ hlg
  have hFE : (2 : ℝ) ^ lf ≤ sc (EStar * eP) N := dpfa3_leE N hN _ hlf
  have hE1 : (1 : ℝ) ≤ sc (EStar * eP) N := dpfa2_ge1 N hN _ (by unfold EStar eP eta; norm_num)
  have hcE : sc (2 * cStar * eP) N ≤ sc (EStar * eP) N :=
    dpfa2_mono N hN _ _ (by unfold cStar EStar eP eta; norm_num)
  have hMx := dpfa3_P6 ((2 : ℝ) ^ lU * sc eU N) (logScale N) hPpos hU hL1
  have hMc := dpfa3_Mc ((2 : ℝ) ^ lf) (sc (2 * cStar * eP) N) (sc (EStar * eP) N) hFpos hFE hcE
  have hS2nn : 0 ≤ sc (β - 1) N := (dpfa2_sc_pos N hN _).le
  have hS2le : sc (β - 1) N ≤ sc (-(261 / 1000)) N :=
    dpfa2_mono N hN _ _ (by linarith [hβ.2])
  have hS2sq : (sc (β - 1) N) ^ 2 ≤ sc (2 * (-(261 / 1000))) N := by
    calc (sc (β - 1) N) ^ 2 ≤ (sc (-(261 / 1000)) N) ^ 2 := pow_le_pow_left₀ hS2nn hS2le 2
      _ = sc (2 * (-(261 / 1000))) N := dpfa3_sq N hN _
  have hk2sq : k ^ 2 ≤ CR ^ 2 * sc (2 * ep) N := by
    rw [← dpfa3_sq N hN ep]
    calc k ^ 2 ≤ (CR * sc ep N) ^ 2 := pow_le_pow_left₀ hk0 hk' 2
      _ = CR ^ 2 * sc ep N ^ 2 := by ring
  have hDsq : (sc (-ed0) N) ^ 2 = sc (2 * (-ed0)) N := dpfa3_sq N hN _
  have hinv : sc (-ed0) N = (sc ed0 N)⁻¹ := (dpfa3_inv N hN ed0).symm
  have hD0 : sc ed0 N ≠ 0 := (dpfa2_sc_pos N hN _).ne'
  have hS0 : sc (β - 1) N ≠ 0 := (dpfa2_sc_pos N hN _).ne'
  have hL0' : logScale N ≠ 0 := by linarith
  have hPne : (2 : ℝ) ^ lU * sc eU N ≠ 0 := hPpos.ne'
  have hAne : (2 : ℝ) ^ lg ≠ 0 := by positivity
  have hcne : c₂ ≠ 0 := hc₂.ne'
  have heU : sc eU N ≠ 0 := (dpfa2_sc_pos N hN _).ne'
  set q0 : ℝ := 4 * Ca / c₂ * logScale N ^ (m' + 3) * k * sc (β - 1) N * sc (-ed0) N with hq0def
  set Mc : ℝ := max 1 (sc (2 * cStar * eP) N / 2 ^ lf) with hMcdef
  have key : X * (4 / M) * Real.log (2 * N) * ((2 : ℝ) ^ lg * ((2 : ℝ) ^ lU * sc eU N))
      = q0 * Mc := by
    rw [hX, hM, hLog, hq0def, hMcdef, hinv]
    field_simp
    ring
  have hnAP : n * (2 : ℝ) ^ lg * ((2 : ℝ) ^ lU * sc eU N)
      = q0 * Mc + 2 * (2 : ℝ) ^ lg * ((2 : ℝ) ^ lU * sc eU N) := by
    have e : n * (2 : ℝ) ^ lg * ((2 : ℝ) ^ lU * sc eU N)
        = X * (4 / M) * Real.log (2 * N) * ((2 : ℝ) ^ lg * ((2 : ℝ) ^ lU * sc eU N))
          + 2 * (2 : ℝ) ^ lg * ((2 : ℝ) ^ lU * sc eU N) := by
      rw [hn]; ring
    rw [e, key]
  have hZ : q0 ^ 2 ≤ (4 * Ca / c₂) ^ 2 * logScale N ^ (2 * m' + 6) * (CR ^ 2 * sc (2 * ep) N)
      * sc (2 * (-(261 / 1000))) N * sc (2 * (-ed0)) N := by
    have hq : q0 ^ 2 = (4 * Ca / c₂) ^ 2 * logScale N ^ (2 * m' + 6) * k ^ 2
        * (sc (β - 1) N) ^ 2 * (sc (-ed0) N) ^ 2 := by
      rw [hq0def]; ring
    have hka : k ^ 2 * (sc (β - 1) N) ^ 2 ≤ (CR ^ 2 * sc (2 * ep) N) * sc (2 * (-(261 / 1000))) N :=
      mul_le_mul hk2sq hS2sq (sq_nonneg _) (mul_nonneg (sq_nonneg _) (dpfa2_sc_pos N hN _).le)
    have hkad : k ^ 2 * (sc (β - 1) N) ^ 2 * (sc (-ed0) N) ^ 2
        ≤ (CR ^ 2 * sc (2 * ep) N) * sc (2 * (-(261 / 1000))) N * sc (2 * (-ed0)) N := by
      rw [hDsq]
      exact mul_le_mul hka (le_of_eq rfl) (by rw [← hDsq]; positivity)
        (mul_nonneg (mul_nonneg (sq_nonneg _) (dpfa2_sc_pos N hN _).le)
          (dpfa2_sc_pos N hN _).le)
    have hpre : (0 : ℝ) ≤ (4 * Ca / c₂) ^ 2 * logScale N ^ (2 * m' + 6) :=
      mul_nonneg (sq_nonneg _) (pow_nonneg hL0 _)
    rw [hq]
    calc (4 * Ca / c₂) ^ 2 * logScale N ^ (2 * m' + 6) * k ^ 2 * (sc (β - 1) N) ^ 2 * (sc (-ed0) N) ^ 2
        = (4 * Ca / c₂) ^ 2 * logScale N ^ (2 * m' + 6) * (k ^ 2 * (sc (β - 1) N) ^ 2 * (sc (-ed0) N) ^ 2) := by ring
      _ ≤ (4 * Ca / c₂) ^ 2 * logScale N ^ (2 * m' + 6) * ((CR ^ 2 * sc (2 * ep) N) * sc (2 * (-(261 / 1000))) N * sc (2 * (-ed0)) N) :=
          mul_le_mul_of_nonneg_left hkad hpre
      _ = (4 * Ca / c₂) ^ 2 * logScale N ^ (2 * m' + 6) * (CR ^ 2 * sc (2 * ep) N) * sc (2 * (-(261 / 1000))) N * sc (2 * (-ed0)) N := by ring
  have hYz : sc (2 * ep) N * sc (2 * (-(261 / 1000))) N * sc (2 * (-ed0)) N
      = sc (2 * ep + 2 * (-(261 / 1000)) + 2 * (-ed0)) N := by
    rw [dpfa2_mul N hN, dpfa2_mul N hN]
  have hid := dpfa3_alg (N : ℝ) n ((2 : ℝ) ^ lg) ((2 : ℝ) ^ lf) ((2 : ℝ) ^ lU * sc eU N)
    (sc eH N) (sc (xiStar * eP) N) (sc eb N) (max 1 ((2 : ℝ) ^ lU * sc eU N)⁻¹) y D2
    hAne hFpos.ne' hPne (dpfa2_sc_pos N hN _).ne' hy hD2
  rw [hid]
  have hch := dpfa3_chainA (16 * 12 * 40 ^ 4) (sc eH N) (N : ℝ) n ((2 : ℝ) ^ lg) ((2 : ℝ) ^ lf)
    ((2 : ℝ) ^ lU * sc eU N) (max 1 ((2 : ℝ) ^ lU * sc eU N)⁻¹) (sc (xiStar * eP) N * sc eb N)
    (logScale N) (sc (EStar * eP) N) q0 Mc _
    (by norm_num) (dpfa2_sc_pos N hN _) (Nat.cast_nonneg N) (by positivity) hAE hFpos.le hFE hL1
    hPpos hU hMx
    (mul_nonneg (dpfa2_sc_pos N hN _).le (dpfa2_sc_pos N hN _).le) hZ hMc hnAP
  refine le_trans hch ?_
  have e : 16 * 12 * 40 ^ 4 / sc eH N * (N : ℝ)
      * (2 * (((4 * Ca / c₂) ^ 2 * logScale N ^ (2 * m' + 6) * (CR ^ 2 * sc (2 * ep) N)
          * sc (2 * (-(261 / 1000))) N * sc (2 * (-ed0)) N) * sc (EStar * eP) N ^ 4)
        + 128 * (sc (EStar * eP) N ^ 6 * logScale N ^ 4)) * (4096 * logScale N ^ 12)
      * (sc (xiStar * eP) N * sc eb N) ^ 4
      = 2 * (16 * 12 * 40 ^ 4) * 4096 * ((4 * Ca / c₂) ^ 2 * CR ^ 2) * logScale N ^ (2 * m' + 18)
          * ((N : ℝ) * (1 / sc eH N) * (sc (xiStar * eP) N * sc eb N) ^ 4 * sc (EStar * eP) N ^ 4
            * (sc (2 * ep) N * sc (2 * (-(261 / 1000))) N * sc (2 * (-ed0)) N))
        + 128 * (16 * 12 * 40 ^ 4) * 4096 * logScale N ^ 16
          * ((N : ℝ) * (1 / sc eH N) * (sc (xiStar * eP) N * sc eb N) ^ 4 * sc (EStar * eP) N ^ 6) := by
    ring
  rw [e, hYz, dpfa3_idA1 N hN (EStar * eP) eH (xiStar * eP) eb
    (2 * ep + 2 * (-(261 / 1000)) + 2 * (-ed0)), dpfa3_idA2 N hN (EStar * eP) eH (xiStar * eP) eb]
  have h3 := h₃ N hN3 hN
  have h4 := h₄ N hN4 hN
  rw [hLS, dpfa2_mul N hN]
  linarith [h3, h4]

/-- Case B, size hypothesis `hQ1` of `dp_list`; `X` is the count of `dp_countB`, with `mr` its `m_r`. -/
theorem dpfa_sizeB (c₂ CR : ℝ) (hc₂ : 0 < c₂) (hCR : 0 < CR) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ β : ℝ, BetaRange β → ∀ (lf lg lU : ℕ) (k X M a n S2 : ℝ),
      likelihoodScale N ≤ k → k ≤ CR * likelihoodScale N →
      (2 : ℝ) ^ lU * sc eU N ≤ 4 * logScale N ^ 2 →
      2 ^ lf * 2 ^ lg * min 1 (2 ^ lU * sc eU N) ≤ sc (xiStar * eP) N →
      (2 : ℝ) ^ lg ≤ 2 * ((2 : ℝ) ^ lf) ^ 2 * ((2 : ℝ) ^ lU * sc eU N) ^ 3 →
      2 ^ lf * sc ed0 N ≤ sc (eD EStar) N → 2 ^ lg * sc ed0 N ≤ sc (eD EStar) N →
      S2 = sc (β - 1) N →
      M = c₂ * (2 ^ lg * sc ed0 N) * (2 ^ lU * sc eU N) / (logScale N ^ 2 * S2) →
      a = sc eH N * min 1 (2 ^ lg * (min 1 (2 ^ lU * sc eU N))⁻¹ * sc (xiStar * eP) N / 2 ^ lf) →
      X = k * (2 ^ lg * sc ed0 N * min 1 (2 ^ lU * sc eU N) / S2) * max 1 (2 ^ lU * sc eU N) *
        sc (-(1 / 2000) * eP) N →
      n = X * (4 / M) * Real.log (2 * N) + 2 →
      n * (2 * sc eH N / a + 1) ≤ likelihoodScale N * sc (-(2 / 10000) * eP) N := by
  obtain ⟨N₁, h₁⟩ := dpfa3_abs (6 * (4 * CR / c₂)) 3 (ep + -(1 / 2000) * eP) (ep + -(2 / 10000) * eP)
    (by unfold eP eta; linarith)
  obtain ⟨N₂, h₂⟩ := dpfa3_big 12 (ep + -(2 / 10000) * eP) (by unfold ep eP eta; norm_num)
  refine ⟨max 2 (max N₁ N₂), fun N hN0 hN β hβ lf lg lU k X M a n S2 hk1 hk2 _hU hB _hD2 hlf hlg
    hS2 hM ha hX hn => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left N₁ N₂) (le_max_right 2 _)) hN0
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right N₁ N₂) (le_max_right 2 _)) hN0
  have hN2' : 2 ≤ N := le_trans (le_max_left _ _) hN0
  have hc1 := h₁ N hN1 hN2'
  have hc2 := h₂ N hN2
  have hNp := dpfa2_pos N hN2'
  have hk0 : 0 ≤ k := le_trans (Real.rpow_pos_of_pos hNp _).le hk1
  have hk' : k ≤ CR * sc ep N := hk2
  obtain ⟨f, hf⟩ : ∃ f : ℝ, (2 : ℝ) ^ lf = sc f N :=
    ⟨Real.log ((2 : ℝ) ^ lf) / Real.log N, (dpb2_eq N hN2' _ (by positivity)).symm⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, (2 : ℝ) ^ lg = sc g N :=
    ⟨Real.log ((2 : ℝ) ^ lg) / Real.log N, (dpb2_eq N hN2' _ (by positivity)).symm⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, (2 : ℝ) ^ lU * sc eU N = sc u N :=
    ⟨Real.log ((2 : ℝ) ^ lU * sc eU N) / Real.log N,
      (dpb2_eq N hN2' _ (mul_pos (by positivity) (dpfa2_sc_pos N hN2' _))).symm⟩
  have h2lf : (1 : ℝ) ≤ 2 ^ lf := one_le_pow₀ (by norm_num)
  have h2lg : (1 : ℝ) ≤ 2 ^ lg := one_le_pow₀ (by norm_num)
  have hf0 : 0 ≤ f := (dpfa2_iff N hN2' 0 f).1 (by rw [dpfa2_zero, ← hf]; exact h2lf)
  have hg0 : 0 ≤ g := (dpfa2_iff N hN2' 0 g).1 (by rw [dpfa2_zero, ← hg]; exact h2lg)
  have hB' : f + g + min 0 u ≤ xiStar * eP := by
    rw [hu, hf, hg, dpfa2_min1 N hN2', dpfa2_mul N hN2', dpfa2_mul N hN2'] at hB
    exact (dpfa2_iff N hN2' _ _).1 hB
  have hζ : 0 ≤ g - min 0 u + xiStar * eP - f := by linarith
  have ha' : a = sc eH N := by
    rw [ha, hu, dpfa2_min1 N hN2', hg, hf, dpfa2_q4 N hN2', min_eq_left (dpfa2_ge1 N hN2' _ hζ),
      mul_one]
  have hT : 2 * sc eH N / a + 1 = 3 := by
    rw [ha', mul_div_assoc, div_self (dpfa2_sc_pos N hN2' eH).ne', mul_one]; norm_num
  have hS2pos : 0 < S2 := by rw [hS2]; exact dpfa2_sc_pos N hN2' _
  have hXn := dpfa3_Xn N hN2' c₂ hc₂ lg lU k X M S2 hS2pos hM hX
  have hYb := dpfa3_Ybound N hN2' c₂ CR k hc₂ hk0 hk' hCR.le
  rw [hT, hn, hXn]
  have hLS : likelihoodScale N = sc ep N := rfl
  rw [hLS, dpfa2_mul N hN2']
  linarith [hYb, hc1, hc2]

/-- Case B, mean hypothesis `hQ2` of `dp_list`. -/
theorem dpfa_meanB (c₂ CR : ℝ) (hc₂ : 0 < c₂) (hCR : 0 < CR) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ β : ℝ, BetaRange β → ∀ (lf lg lU : ℕ) (k X M n y D2 S2 : ℝ),
      likelihoodScale N ≤ k → k ≤ CR * likelihoodScale N →
      (2 : ℝ) ^ lU * sc eU N ≤ 4 * logScale N ^ 2 →
      2 ^ lf * 2 ^ lg * min 1 (2 ^ lU * sc eU N) ≤ sc (xiStar * eP) N →
      (2 : ℝ) ^ lg ≤ 2 * ((2 : ℝ) ^ lf) ^ 2 * ((2 : ℝ) ^ lU * sc eU N) ^ 3 →
      2 ^ lf * sc ed0 N ≤ sc (eD EStar) N → 2 ^ lg * sc ed0 N ≤ sc (eD EStar) N →
      S2 = sc (β - 1) N →
      M = c₂ * (2 ^ lg * sc ed0 N) * (2 ^ lU * sc eU N) / (logScale N ^ 2 * S2) →
      y = 40 * 2 ^ lg * (max 1 (2 ^ lU * sc eU N)⁻¹) * sc (xiStar * eP) N * sc eb N →
      D2 = sc eH N * 2 ^ lg / ((2 ^ lf) ^ 2 * (2 ^ lU * sc eU N) ^ 3) →
      X = k * (2 ^ lg * sc ed0 N * min 1 (2 ^ lU * sc eU N) / S2) * max 1 (2 ^ lU * sc eU N) *
        sc (-(1 / 2000) * eP) N →
      n = X * (4 / M) * Real.log (2 * N) + 2 →
      N * n ^ 2 * (4 * (2 ^ lU * sc eU N)) ^ 2 * y ^ 4 * (3 * sc eH N) * 4 / D2 ^ 2 ≤
        likelihoodScale N * sc (-(2 / 10000) * eP) N := by
  obtain ⟨N₃, h₃⟩ := dpfa3_abs (16 * 12 * 40 ^ 4 * (4 * CR / c₂ + 2) ^ 2 * 65536) 22
    (1 + 2 * (ep + -(1 / 2000) * eP) + 6 * (EStar * eP) + -eH + 4 * (xiStar * eP + eb))
    (ep + -(2 / 10000) * eP) (by unfold ep eP EStar eH xiStar eb eta; norm_num)
  refine ⟨N₃, fun N hN3 hN β hβ lf lg lU k X M n y D2 S2 hk1 hk2 hU hB _hD2c hlf hlg hS2 hM hy
    hD2 hX hn => ?_⟩
  have hL1 : (1 : ℝ) ≤ logScale N := dpc_logScale_ge hN
  have hNp := dpfa2_pos N hN
  have hk0 : 0 ≤ k := le_trans (Real.rpow_pos_of_pos hNp _).le hk1
  have hk' : k ≤ CR * sc ep N := hk2
  have hS2pos : 0 < S2 := by rw [hS2]; exact dpfa2_sc_pos N hN _
  have hXn := dpfa3_Xn N hN c₂ hc₂ lg lU k X M S2 hS2pos hM hX
  have hYb := dpfa3_Ybound N hN c₂ CR k hc₂ hk0 hk' hCR.le
  have hW1 : (1 : ℝ) ≤ sc (ep + -(1 / 2000) * eP) N :=
    dpfa2_ge1 N hN _ (by unfold ep eP eta; norm_num)
  have hs0 : 0 ≤ sc (-(1 / 2000) * eP) N := (dpfa2_sc_pos N hN _).le
  have hL3 : 0 ≤ logScale N ^ 3 := pow_nonneg (by linarith) 3
  have hY0 : 0 ≤ 4 / c₂ * logScale N ^ 3 * k * sc (-(1 / 2000) * eP) N :=
    mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hc₂.le) hL3) hk0) hs0
  have hn0 : 0 ≤ n := by rw [hn, hXn]; linarith
  have hnb : n ≤ (4 * CR / c₂ * logScale N ^ 3 + 2) * sc (ep + -(1 / 2000) * eP) N := by
    rw [hn, hXn]; nlinarith [hYb, hW1]
  have hPpos : 0 < (2 : ℝ) ^ lU * sc eU N := mul_pos (by positivity) (dpfa2_sc_pos N hN _)
  have hMx := dpfa3_P8 ((2 : ℝ) ^ lU * sc eU N) (logScale N) hPpos hU hL1
  have hAE : (2 : ℝ) ^ lg ≤ sc (EStar * eP) N := dpfa3_leE N hN _ hlg
  have hFE : (2 : ℝ) ^ lf ≤ sc (EStar * eP) N := dpfa3_leE N hN _ hlf
  have hR : 0 ≤ sc (xiStar * eP) N * sc eb N :=
    mul_nonneg (dpfa2_sc_pos N hN _).le (dpfa2_sc_pos N hN _).le
  have hid := dpfa3_alg (N : ℝ) n ((2 : ℝ) ^ lg) ((2 : ℝ) ^ lf) ((2 : ℝ) ^ lU * sc eU N)
    (sc eH N) (sc (xiStar * eP) N) (sc eb N) (max 1 ((2 : ℝ) ^ lU * sc eU N)⁻¹) y D2
    (by positivity) (by positivity) hPpos.ne' (dpfa2_sc_pos N hN _).ne' hy hD2
  rw [hid]
  have hch := dpfa3_chainB (16 * 12 * 40 ^ 4) (sc eH N) (N : ℝ) n ((2 : ℝ) ^ lg) ((2 : ℝ) ^ lf)
    ((2 : ℝ) ^ lU * sc eU N) (max 1 ((2 : ℝ) ^ lU * sc eU N)⁻¹) (sc (xiStar * eP) N * sc eb N)
    (4 * CR / c₂) (logScale N) (sc (ep + -(1 / 2000) * eP) N) (sc (EStar * eP) N)
    (by norm_num) (dpfa2_sc_pos N hN _) (Nat.cast_nonneg N) hn0 hnb
    (div_nonneg (by linarith) hc₂.le) hL1 hW1 (by positivity) hAE (by positivity) hFE hMx hR
  refine le_trans hch ?_
  rw [dpfa3_idB N hN _ _ _ _ _]
  have hLS : likelihoodScale N = sc ep N := rfl
  rw [hLS, dpfa2_mul N hN]
  exact h₃ N hN3 hN

/-- Both cases of the numerics, for all `N ≥ N₀` and all triples. -/
theorem dpfa_all (c₂ CR Ca : ℝ) (hc₂ : 0 < c₂) (hCR : 0 < CR) (hCa : 0 ≤ Ca) (m' : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ β : ℝ, BetaRange β → ∀ (lf lg lU : ℕ) (k M a y D2 S2 XA XB nA nB : ℝ),
      likelihoodScale N ≤ k → k ≤ CR * likelihoodScale N →
      (2 : ℝ) ^ lU * sc eU N ≤ 4 * logScale N ^ 2 →
      2 ^ lf * sc ed0 N ≤ sc (eD EStar) N → 2 ^ lg * sc ed0 N ≤ sc (eD EStar) N →
      S2 = sc (β - 1) N →
      M = c₂ * (2 ^ lg * sc ed0 N) * (2 ^ lU * sc eU N) / (logScale N ^ 2 * S2) →
      a = sc eH N * min 1 (2 ^ lg * (min 1 (2 ^ lU * sc eU N))⁻¹ * sc (xiStar * eP) N / 2 ^ lf) →
      y = 40 * 2 ^ lg * (max 1 (2 ^ lU * sc eU N)⁻¹) * sc (xiStar * eP) N * sc eb N →
      D2 = sc eH N * 2 ^ lg / ((2 ^ lf) ^ 2 * (2 ^ lU * sc eU N) ^ 3) →
      ((sc (xiStar * eP) N ≤ 2 ^ lf * 2 ^ lg * min 1 (2 ^ lU * sc eU N)) →
        XA = Ca * logScale N ^ m' * k * max 1 (sc (2 * cStar * eP) N / 2 ^ lf) →
        nA = XA * (4 / M) * Real.log (2 * N) + 2 → dpfaQ1 N a nA ∧ dpfaQ2 N (2 ^ lU * sc eU N) y D2 nA) ∧
      ((2 ^ lf * 2 ^ lg * min 1 (2 ^ lU * sc eU N) ≤ sc (xiStar * eP) N) →
        (2 : ℝ) ^ lg ≤ 2 * ((2 : ℝ) ^ lf) ^ 2 * ((2 : ℝ) ^ lU * sc eU N) ^ 3 →
        XB = k * (2 ^ lg * sc ed0 N * min 1 (2 ^ lU * sc eU N) / S2) * max 1 (2 ^ lU * sc eU N) *
          sc (-(1 / 2000) * eP) N →
        nB = XB * (4 / M) * Real.log (2 * N) + 2 → dpfaQ1 N a nB ∧ dpfaQ2 N (2 ^ lU * sc eU N) y D2 nB) := by
  obtain ⟨N1, h1⟩ := dpfa_sizeA c₂ CR Ca hc₂ hCR hCa m'
  obtain ⟨N2, h2⟩ := dpfa_meanA c₂ CR Ca hc₂ hCR hCa m'
  obtain ⟨N3, h3⟩ := dpfa_sizeB c₂ CR hc₂ hCR
  obtain ⟨N4, h4⟩ := dpfa_meanB c₂ CR hc₂ hCR
  refine ⟨max N1 (max N2 (max N3 N4)), fun N hN0 hN β hβ lf lg lU k M a y D2 S2 XA XB nA nB
    hk1 hk2 hU hlf hlg hS2 hM ha hy hD2 => ?_⟩
  have hN1 : N1 ≤ N := le_trans (le_max_left _ _) hN0
  have hN2 : N2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN0
  have hN3 : N3 ≤ N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hN0
  have hN4 : N4 ≤ N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hN0
  have hM' : M = c₂ * (2 ^ lg * sc ed0 N) * (2 ^ lU * sc eU N) / (logScale N ^ 2 * sc (β - 1) N) := by
    rw [hM, hS2]
  refine ⟨fun hA hXA hnA => ⟨?_, ?_⟩, fun hB hD2c hXB hnB => ⟨?_, ?_⟩⟩
  · exact h1 N hN1 hN β hβ lf lg lU k XA M a nA hk1 hk2 hU hA hlf hlg hM' ha hXA hnA
  · exact (h2 N hN2 hN β hβ lf lg lU k XA M nA y D2 hk1 hk2 hU hA hlf hlg hM' hy hD2 hXA hnA)
  · exact h3 N hN3 hN β hβ lf lg lU k XB M a nB S2 hk1 hk2 hU hB hD2c hlf hlg hS2 hM ha hXB hnB
  · exact (h4 N hN4 hN β hβ lf lg lU k XB M nB y D2 S2 hk1 hk2 hU hB hD2c hlf hlg hS2 hM hy hD2 hXB hnB)

end ChaosF.Proofs

end
