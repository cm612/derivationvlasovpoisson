module

public import ChaosF.Section3.SamplingDefs

/-! # Part F, Section 3: the exponent of the forest rate (proof of `forest_rate`) -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

open ChaosF S3

/-- Logarithm of the product in the forest estimate, with the two min/max factors left abstract. -/
lemma sp_fr_logLHS (n k S2 A D m M U θ W J Q : ℝ) (hn : 0 < n) (hk : 0 < k) (hS2 : 0 < S2) (hA : 0 < A)
    (hD : 0 < D) (hm : 0 < m) (hM : 0 < M) (hU : 0 < U) (hθ : 0 < θ) (hW : 0 < W) (hJ : 0 < J) (hQ : 0 < Q) :
    Real.log (n * (k * S2 * A / (D * m) * (θ / M * (θ * W / J) ^ 2 * U * Q ^ 3))) =
      Real.log n + Real.log k + Real.log S2 + Real.log A - Real.log D - Real.log m + Real.log θ - Real.log M +
        2 * (Real.log θ + Real.log W - Real.log J) + Real.log U + 3 * Real.log Q := by
  simp only [Real.log_mul, Real.log_div, Real.log_pow, hn.ne', hk.ne', hS2.ne', hA.ne', hD.ne', hm.ne', hM.ne',
    hU.ne', hθ.ne', hW.ne', hJ.ne', hQ.ne', Nat.cast_ofNat, ne_eq, mul_eq_zero, div_eq_zero_iff, pow_eq_zero_iff,
    OfNat.ofNat_ne_zero, not_false_eq_true, or_self, or_false]
  ring

lemma sp_fr_sc_log (N : ℕ) (hn : 0 < (N : ℝ)) (e : ℝ) : Real.log (sc e N) = e * Real.log N :=
  Real.log_rpow hn e

lemma sp_fr_s2 (N : ℕ) (hn : 0 < (N : ℝ)) (β : ℝ) : Real.log (scS β N ^ 2) = (β - 1) * Real.log N := by
  have hq : 0 < charge N / coreRadius β N := div_pos (inv_pos.2 hn) (Real.rpow_pos_of_pos hn _)
  unfold scS
  rw [Real.sq_sqrt hq.le]
  unfold charge coreRadius
  rw [Real.log_div (inv_pos.2 hn).ne' (Real.rpow_pos_of_pos hn _).ne', Real.log_inv, Real.log_rpow hn]
  ring

lemma sp_fr_lik (N : ℕ) (hn : 0 < (N : ℝ)) : Real.log (likelihoodScale N) = 100315 / 1000000 * Real.log N := by
  unfold likelihoodScale
  rw [Real.log_rpow hn]
  simp only [eta]
  ring

lemma sp_fr_pos (n k S2 A D m M U θ W J Q : ℝ) (hn : 0 < n) (hk : 0 < k) (hS2 : 0 < S2) (hA : 0 < A)
    (hD : 0 < D) (hm : 0 < m) (hM : 0 < M) (hU : 0 < U) (hθ : 0 < θ) (hW : 0 < W) (hJ : 0 < J) (hQ : 0 < Q) :
    0 < n * (k * S2 * A / (D * m) * (θ / M * (θ * W / J) ^ 2 * U * Q ^ 3)) :=
  mul_pos hn (mul_pos (div_pos (mul_pos (mul_pos hk hS2) hA) (mul_pos hD hm))
    (mul_pos (mul_pos (mul_pos (div_pos hθ hM) (pow_pos (div_pos (mul_pos hθ hW) hJ) 2)) hU) (pow_pos hQ 3)))

lemma sp_le_of_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : Real.log x ≤ Real.log y) : x ≤ y :=
  (Real.log_le_log_iff hx hy).1 h

/-- `forest:rate` (L1645-1656): `N P₀ ≤ P^{2c_* - g - κ}` for the one-mark bound `P₀ = m_{*,2} (θ₂/max(1,U₂)) (θ₂W/J₂)² U₂ R³` of the forest lists. -/
theorem forest_rate_proof :
    ∃ κ : ℝ, 0 < κ ∧ ∀ β : ℝ, BetaRange β → ∀ N : ℕ, 1 ≤ N → ∀ g ∈ Icc cStar EStar, ∀ U₂ k : ℝ, 0 < U₂ → 0 ≤ k →
      N * (forestListSize β N k g U₂ 1 * (theta2 N g / max 1 U₂ * (theta2 N g * sc eW N / J2 N g) ^ 2 * U₂ * sc (-(v1 g) * eP) N ^ 3)) ≤
        k / likelihoodScale N * sc ((2 * cStar - g - κ) * eP) N := by
  refine ⟨1 / 100000, by norm_num, ?_⟩
  intro β hβ N hN g hg U k hU hk
  rcases hk.eq_or_lt with h0 | hkpos
  · subst h0
    simp [forestListSize]
  · have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hn0 : (0 : ℝ) < N := by linarith
    have hL : 0 ≤ Real.log N := Real.log_nonneg hn1
    obtain ⟨hg1, hg2⟩ := hg
    have hm : 0 < min 1 U := lt_min one_pos hU
    have hM : 0 < max 1 U := lt_max_of_lt_left one_pos
    have hmM : Real.log (min 1 U) + Real.log (max 1 U) = Real.log U := by
      rw [← Real.log_mul hm.ne' hM.ne', min_mul_max, one_mul]
    have hq : 0 < charge N / coreRadius β N := div_pos (inv_pos.2 hn0) (Real.rpow_pos_of_pos hn0 _)
    have hS2 : 0 < scS β N ^ 2 := pow_pos (Real.sqrt_pos.2 hq) 2
    have hA : 0 < sc (T2 g * eP) N := Real.rpow_pos_of_pos hn0 _
    have hD : 0 < sc (eD g) N := Real.rpow_pos_of_pos hn0 _
    have hθ : 0 < sc (eH - T2 g * eP) N := Real.rpow_pos_of_pos hn0 _
    have hW : 0 < sc eW N := Real.rpow_pos_of_pos hn0 _
    have hJ : 0 < sc ((T2 g / 3 - 1 / 1000) * eP) N := Real.rpow_pos_of_pos hn0 _
    have hQ : 0 < sc (-(v1 g) * eP) N := Real.rpow_pos_of_pos hn0 _
    have hlik : 0 < likelihoodScale N := Real.rpow_pos_of_pos hn0 _
    have hRHS : 0 < k / likelihoodScale N * sc ((2 * cStar - g - 1 / 100000) * eP) N :=
      mul_pos (div_pos hkpos hlik) (Real.rpow_pos_of_pos hn0 _)
    have hF0 : 1 + (β - 1) + T2 g * eP - eD g + 3 * (eH - T2 g * eP) + 2 * eW - 2 * (T2 g / 3 - 1 / 1000) * eP
        - 3 * (v1 g * eP) + 100315 / 1000000 - (2 * cStar - g - 1 / 100000) * eP ≤ 0 := by
      unfold T2 eD v1 affineLevel ed0 eP eH eW eta cStar EStar at *
      have hb := hβ.2
      norm_num
      linarith
    have hF : (1 + (β - 1) + T2 g * eP - eD g + 3 * (eH - T2 g * eP) + 2 * eW - 2 * (T2 g / 3 - 1 / 1000) * eP
        - 3 * (v1 g * eP) + 100315 / 1000000 - (2 * cStar - g - 1 / 100000) * eP) * Real.log N ≤ 0 :=
      mul_nonpos_iff.2 (Or.inr ⟨hF0, hL⟩)
    unfold forestListSize J2 theta2
    simp only [one_mul]
    have hRs : 0 < sc ((2 * cStar - g - 1 / 100000) * eP) N := Real.rpow_pos_of_pos hn0 _
    apply sp_le_of_log (sp_fr_pos (N : ℝ) k (scS β N ^ 2) (sc (T2 g * eP) N) (sc (eD g) N) (min 1 U) (max 1 U) U
      (sc (eH - T2 g * eP) N) (sc eW N) (sc ((T2 g / 3 - 1 / 1000) * eP) N) (sc (-(v1 g) * eP) N) hn0 hkpos hS2 hA hD hm hM hU hθ hW hJ hQ) hRHS
    rw [sp_fr_logLHS (N : ℝ) k (scS β N ^ 2) (sc (T2 g * eP) N) (sc (eD g) N) (min 1 U) (max 1 U) U
      (sc (eH - T2 g * eP) N) (sc eW N) (sc ((T2 g / 3 - 1 / 1000) * eP) N) (sc (-(v1 g) * eP) N) hn0 hkpos hS2 hA hD hm hM hU hθ hW hJ hQ]
    rw [Real.log_mul (div_pos hkpos hlik).ne' hRs.ne', Real.log_div hkpos.ne' hlik.ne',
      sp_fr_lik N hn0]
    simp only [sp_fr_sc_log N hn0, sp_fr_s2 N hn0 β]
    unfold T2 eD v1 affineLevel ed0 eP eH eW eta cStar EStar at hF ⊢
    linarith [hF, hmM]

end ChaosF.Proofs

end
