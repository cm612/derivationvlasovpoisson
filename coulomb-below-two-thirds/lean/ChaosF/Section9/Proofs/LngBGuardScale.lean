module

public import ChaosF.Section9.Proofs.LongParams

/-! # Part F, Section 9: scale comparisons for ordinary and mild guards (L10020–10082) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc)
open S9 (xD xDm xs xUm xe xb xT lp_absorb)

private lemma lngB_guard_case {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : BetaRange β)
    {Cf : ℝ} (hCf : 0 < Cf) (m₀ : ℕ)
    (hvel : 2 + 2 * Cf ≤ sc (1 / 1000) N)
    (hhalf : 2 ≤ sc (1 / 1000) N)
    (hcoef : 8 * ((m₀ : ℝ) * (16 * Real.pi)) ≤ sc (1 / 1000) N)
    {e v k : ℝ}
    (hcase : (e = xD ∧ v = xs ∧ k = 2) ∨ (e = xDm ∧ v = xUm ∧ k = 1)) :
    let d := sc e N
    let a := k * d
    let U := sc v N
    0 < d ∧ 0 < a ∧ 0 < U ∧ a + Cf * (2 * sc xT N) ≤ U ∧
      sc xb N + 2 * (2 * sc xT N) * a ≤ 100 * sc xT N * d ∧ sc xe N ≤ a ∧
      sc xD N + (m₀ : ℝ) * (16 * Real.pi * (charge N / coreRadius β N) / U) ≤ (5 / 8) * a := by
  intro d a U
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn : (0 : ℝ) < N := zero_lt_one.trans_le hn1
  have hle {x y : ℝ} (h : x ≤ y) : sc x N ≤ sc y N := Real.rpow_le_rpow_of_exponent_le hn1 h
  have hpos (x : ℝ) : 0 < sc x N := Real.rpow_pos_of_pos hn x
  have hadd (x y : ℝ) : sc x N * sc y N = sc (x + y) N := (Real.rpow_add hn x y).symm
  have hk : 1 ≤ k ∧ k ≤ 2 := by rcases hcase with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> norm_num
  have hexp : e ≤ v - 1 / 1000 ∧ xT ≤ v - 1 / 1000 ∧ xb ≤ xT + e ∧ xe ≤ e ∧
      -1 + β - v + 1 / 1000 ≤ e := by
    rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
      norm_num [xD, xDm, xs, xUm, xb, xe, xT, S9.xf, eta] <;> linarith [hβ.2]
  obtain ⟨hed, heT, heb, hee, heimp⟩ := hexp
  have hd : 0 < d := hpos _
  have ha : 0 < a := mul_pos (zero_lt_one.trans_le hk.1) hd
  have ha₁ : d ≤ a := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hk.1 hd.le
  have ha₂ : a ≤ 2 * d := mul_le_mul_of_nonneg_right hk.2 hd.le
  refine ⟨hd, ha, hpos _, ?_, ?_, (hle hee).trans ha₁, ?_⟩
  · have h1 : a ≤ 2 * sc (v - 1 / 1000) N :=
      ha₂.trans (mul_le_mul_of_nonneg_left (hle hed) (by norm_num))
    have h2 : Cf * (2 * sc xT N) ≤ (2 * Cf) * sc (v - 1 / 1000) N := by
      calc
        _ = (2 * Cf) * sc xT N := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hle heT) (by positivity)
    calc
      _ ≤ 2 * sc (v - 1 / 1000) N + (2 * Cf) * sc (v - 1 / 1000) N := add_le_add h1 h2
      _ = (2 + 2 * Cf) * sc (v - 1 / 1000) N := by ring
      _ ≤ sc (1 / 1000) N * sc (v - 1 / 1000) N :=
        mul_le_mul_of_nonneg_right hvel (hpos _).le
      _ = U := by rw [hadd, show (1 / 1000 : ℝ) + (v - 1 / 1000) = v by ring]
  · have hb : sc xb N ≤ sc xT N * d := by rw [hadd]; exact hle heb
    have h2 : 2 * (2 * sc xT N) * a ≤ 2 * (2 * sc xT N) * (2 * d) :=
      mul_le_mul_of_nonneg_left ha₂ (by have := hpos xT; positivity)
    have htd : 0 ≤ sc xT N * d := mul_nonneg (hpos _).le hd.le
    linarith
  · have hDhalf : sc xD N ≤ a / 2 := by
      rcases hcase with ⟨he, _, hk⟩ | ⟨he, _, hk⟩
      · dsimp only [a, d]
        rw [he, hk]
        linarith
      · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
        dsimp only [a, d]
        rw [he, hk, one_mul]
        calc
          _ ≤ sc xD N * sc (1 / 1000) N := mul_le_mul_of_nonneg_left hhalf (hpos _).le
          _ = sc (xD + 1 / 1000) N := hadd _ _
          _ ≤ _ := hle (by norm_num [xDm, xD, S9.xf, eta])
    have hq : (charge N / coreRadius β N) / U = sc (-1 + β - v) N := by
      unfold U sc charge coreRadius
      rw [← Real.rpow_neg_one, ← Real.rpow_sub hn, ← Real.rpow_sub hn]
      congr 1
      ring
    have hI : (m₀ : ℝ) * (16 * Real.pi * (charge N / coreRadius β N) / U) ≤ a / 8 := by
      rw [show (m₀ : ℝ) * (16 * Real.pi * (charge N / coreRadius β N) / U) =
        ((m₀ : ℝ) * (16 * Real.pi)) * ((charge N / coreRadius β N) / U) by ring, hq]
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).2
      calc
        _ = (8 * ((m₀ : ℝ) * (16 * Real.pi))) * sc (-1 + β - v) N := by ring
        _ ≤ sc (1 / 1000) N * sc (-1 + β - v) N :=
          mul_le_mul_of_nonneg_right hcoef (hpos _).le
        _ = sc (-1 + β - v + 1 / 1000) N := by rw [mul_comm, hadd]
        _ ≤ d := hle heimp
        _ ≤ a := ha₁
    linarith

theorem lngB_guard_scale (Cf : ℝ) (hCf : 0 < Cf) (m₀ : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ β, BetaRange β → ∀ d a U : ℝ,
      ((d = sc xD N ∧ a = 2 * d ∧ U = sc xs N) ∨
        (d = sc xDm N ∧ a = d ∧ U = sc xUm N)) →
      0 < d ∧ 0 < a ∧ 0 < U ∧ a + Cf * (2 * sc xT N) ≤ U ∧
      sc xb N + 2 * (2 * sc xT N) * a ≤ 100 * sc xT N * d ∧ sc xe N ≤ a ∧
      sc xD N + (m₀ : ℝ) * (16 * Real.pi * (charge N / coreRadius β N) / U) ≤ (5 / 8) * a := by
  let A := max (2 + 2 * Cf) (max 2 (8 * ((m₀ : ℝ) * (16 * Real.pi))))
  obtain ⟨N₀, hA⟩ := lp_absorb A (1 / 1000) (by norm_num)
  refine ⟨N₀, ?_⟩
  intro N hlarge hN β hβ d a U hd
  have hn : A ≤ sc (1 / 1000) N := hA N hlarge
  have hv := (le_max_left (2 + 2 * Cf) _).trans hn
  have hh := (le_max_left (2 : ℝ) _).trans ((le_max_right (2 + 2 * Cf) _).trans hn)
  have hp := (le_max_right (2 : ℝ) (8 * ((m₀ : ℝ) * (16 * Real.pi)))).trans
    ((le_max_right (2 + 2 * Cf) _).trans hn)
  rcases hd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact lngB_guard_case hN hβ hCf m₀ hv hh hp (Or.inl ⟨rfl, rfl, rfl⟩)
  · simpa only [one_mul] using
      (lngB_guard_case hN hβ hCf m₀ hv hh hp (Or.inr ⟨rfl, rfl, rfl⟩))

#print axioms lngB_guard_scale

end ChaosF.Proofs
