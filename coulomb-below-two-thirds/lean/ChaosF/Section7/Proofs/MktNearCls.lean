module

public import ChaosF.Section7.Proofs.MktClass
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Job MKt, lemma D3 (arithmetic part): dyadic classes of a near pair

For a near pair with `p = pr ∈ [ε, dp]` and `v = pu` with `p ≤ h v`, and the dyadic scales
`r_a = ε 2^a` (`a ≤ K`) and `u_b = (ε/h) 2^b` (`b ≤ K`), there are `a, b` with
`p ≤ r_a ≤ 2p` and `v ≤ u_b ≤ 2v`; then `r_a ≤ 2 h u_b`, `r_a ≤ 2 d₊` and `q/(p v) ≤ 4 q/(r_a u_b)`.
The number `K` of dyadic scales can be chosen with `2^K ≥ M` and `K ≤ log₂ M + 1`, so the class type
`mkt_cls K = Fin (K+1) × Fin (K+1)` has `(K+1)²` elements, which is `O((log M)²)`.

The measure-theoretic parts (tube events and the fibre bound) are not in this file.
-/

@[expose] public section

namespace ChaosF.Proofs

/-- The number of dyadic scales needed: `M ≤ 2^K` with `K ≤ log₂ M + 1`. -/
theorem mkt_log_count (M : ℝ) (hM : 1 ≤ M) : ∃ K : ℕ, M ≤ 2 ^ K ∧ (K : ℝ) ≤ Real.logb 2 M + 1 := by
  have hL0 : 0 ≤ Real.logb 2 M := Real.logb_nonneg one_lt_two hM
  refine ⟨⌈Real.logb 2 M⌉₊, ?_, ?_⟩
  · have h1 : Real.logb 2 M ≤ (⌈Real.logb 2 M⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (2 : ℝ) ^ Real.logb 2 M = M := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
    calc M = (2 : ℝ) ^ Real.logb 2 M := h2.symm
      _ ≤ (2 : ℝ) ^ (⌈Real.logb 2 M⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
      _ = (2 : ℝ) ^ ⌈Real.logb 2 M⌉₊ := by rw [Real.rpow_natCast]
  · exact (Nat.ceil_lt_add_one hL0).le

/-- The class type of near pairs: a pair of dyadic indices in `{0,…,K}`. -/
abbrev mkt_cls (K : ℕ) := Fin (K + 1) × Fin (K + 1)

theorem mkt_cls_card (K : ℕ) : Fintype.card (mkt_cls K) = (K + 1) ^ 2 := by
  simp [mkt_cls, sq]

/-- Dyadic arithmetic of one near pair, with `K` large enough for the speeds and distances. -/
theorem mkt_dyadic_arith (ε h p v dp V q : ℝ) (K : ℕ) (hε : 0 < ε) (hh : 0 < h) (hq : 0 ≤ q)
    (hp1 : ε ≤ p) (hp2 : p ≤ h * v) (hpd : p ≤ dp) (hv : v ≤ V)
    (hK1 : 2 * dp ≤ ε * 2 ^ K) (hK2 : 2 * V * h ≤ ε * 2 ^ K) :
    ∃ a b : ℕ, a ≤ K ∧ b ≤ K ∧ p ≤ ε * 2 ^ a ∧ ε * 2 ^ a ≤ 2 * p ∧
      v ≤ ε / h * 2 ^ b ∧ ε / h * 2 ^ b ≤ 2 * v ∧ ε * 2 ^ a ≤ 2 * dp ∧
      ε * 2 ^ a ≤ 2 * h * (ε / h * 2 ^ b) ∧ q / (p * v) ≤ 4 * q / (ε * 2 ^ a * (ε / h * 2 ^ b)) := by
  obtain ⟨a, ha1, ha2⟩ := mkt_dyadic_pick ε p hε hp1
  have hεh : 0 < ε / h := div_pos hε hh
  have hvε : ε / h ≤ v := by
    rw [div_le_iff₀ hh]
    linarith
  obtain ⟨b, hb1, hb2⟩ := mkt_dyadic_pick (ε / h) v hεh hvε
  have hpow_a : (2 : ℝ) ^ a ≤ 2 ^ K := by
    have : ε * 2 ^ a ≤ ε * 2 ^ K := by linarith
    exact le_of_mul_le_mul_left this hε
  have haK : a ≤ K := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 hpow_a
  have hvb : ε / h * 2 ^ b ≤ 2 * V := by linarith
  have hεb : ε * 2 ^ b = (ε / h * 2 ^ b) * h := by field_simp
  have hεb2 : ε * 2 ^ b ≤ 2 * V * h := by
    rw [hεb]
    exact mul_le_mul_of_nonneg_right hvb hh.le
  have hpow_b : (2 : ℝ) ^ b ≤ 2 ^ K := by
    have : ε * 2 ^ b ≤ ε * 2 ^ K := by linarith
    exact le_of_mul_le_mul_left this hε
  have hbK : b ≤ K := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 hpow_b
  have hr1 : 0 < ε * 2 ^ a := by positivity
  have hu1 : 0 < ε / h * 2 ^ b := by positivity
  have hpv : p * v ≥ (ε * 2 ^ a / 2) * (ε / h * 2 ^ b / 2) := by
    have hp' : ε * 2 ^ a / 2 ≤ p := by linarith
    have hv' : ε / h * 2 ^ b / 2 ≤ v := by linarith
    have hpos : 0 ≤ ε * 2 ^ a / 2 := by positivity
    exact mul_le_mul hp' hv' (by positivity) (by linarith)
  have hpvpos : 0 < p * v := lt_of_lt_of_le (by positivity) hpv
  refine ⟨a, b, haK, hbK, ha1, ha2, hb1, hb2, by linarith, ?_, ?_⟩
  · have hm := mul_le_mul_of_nonneg_left hb1 (by positivity : (0 : ℝ) ≤ 2 * h)
    linarith
  · have hden : 0 < ε * 2 ^ a * (ε / h * 2 ^ b) := by positivity
    have hru : ε * 2 ^ a * (ε / h * 2 ^ b) ≤ 4 * (p * v) := by linarith [hpv]
    rw [div_le_div_iff₀ hpvpos hden]
    nlinarith [mul_le_mul_of_nonneg_left hru hq]

/-- **D3 (arithmetic)**: for a near pair with parameters `p`, `v` and any bound `M ≥ 1` with
`2 dp ≤ M ε` and `2 V h ≤ M ε`, there is `K` with `K + 1 ≤ log₂ M + 2` and a class `(a,b) ∈ mkt_cls K`
satisfying the dyadic conclusions of `mkt_dyadic_arith`. -/
theorem mkt_near_cls (ε h p v dp V q M : ℝ) (hM : 1 ≤ M) (hε : 0 < ε) (hh : 0 < h) (hq : 0 ≤ q)
    (hp1 : ε ≤ p) (hp2 : p ≤ h * v) (hpd : p ≤ dp) (hv : v ≤ V)
    (hdM : 2 * dp ≤ M * ε) (hVM : 2 * V * h ≤ M * ε) :
    ∃ K : ℕ, ((K + 1 : ℕ) : ℝ) ≤ Real.logb 2 M + 2 ∧
      ∃ a b : ℕ, a ≤ K ∧ b ≤ K ∧
        p ≤ ε * 2 ^ a ∧ ε * 2 ^ a ≤ 2 * p ∧ v ≤ ε / h * 2 ^ b ∧ ε / h * 2 ^ b ≤ 2 * v ∧
        ε * 2 ^ a ≤ 2 * dp ∧ ε * 2 ^ a ≤ 2 * h * (ε / h * 2 ^ b) ∧
        q / (p * v) ≤ 4 * q / (ε * 2 ^ a * (ε / h * 2 ^ b)) := by
  obtain ⟨K, hKM, hKl⟩ := mkt_log_count M hM
  have hK1 : 2 * dp ≤ ε * 2 ^ K := by nlinarith
  have hK2 : 2 * V * h ≤ ε * 2 ^ K := by nlinarith
  obtain ⟨a, b, haK, hbK, h1, h2, h3, h4, h5, h6, h7⟩ :=
    mkt_dyadic_arith ε h p v dp V q K hε hh hq hp1 hp2 hpd hv hK1 hK2
  refine ⟨K, ?_, a, b, haK, hbK, h1, h2, h3, h4, h5, h6, h7⟩
  push_cast
  linarith

end ChaosF.Proofs
