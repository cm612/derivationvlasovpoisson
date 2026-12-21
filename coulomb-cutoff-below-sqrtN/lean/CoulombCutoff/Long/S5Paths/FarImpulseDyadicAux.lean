module

public import CoulombCutoff.Long.S5Paths.Exponents
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace CoulombCutoff

/-- Summing the impulse cost over the ascending dyadic initial-distance bins costs no
extra logarithmic factor in the main term. -/
theorem farImpulse_mid_dyadic_budget {η A B a b : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : 0 < a) (hb : 0 ≤ b) (n : ℕ) (htop : a * (2 : ℝ)^n ≤ 2 * b) :
    (∑ k ∈ Finset.range n, (η^2 / (a * (2 : ℝ)^k)) * (A * (a * (2 : ℝ)^k)^4 + B)) ≤
      2 * A * η^2 * b^3 + 2 * B * η^2 / a := by
  let W (k : ℕ) := a * (2 : ℝ)^k
  have hw (k : ℕ) : 0 < W k := by dsimp [W]; positivity
  have h8 : (∑ k ∈ Finset.range n, (8 : ℝ)^k) ≤ (8 : ℝ)^n / 7 := by
    have hg := geom_sum_mul (8 : ℝ) n
    norm_num at hg
    linarith
  have hhalf : (∑ k ∈ Finset.range n, (1 / 2 : ℝ)^k) ≤ 2 := by
    have hg := geom_sum_mul_neg (1 / 2 : ℝ) n
    norm_num at hg
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
  have h8e (k : ℕ) : W k ^ 3 = a^3 * (8 : ℝ)^k := by
    unfold W
    rw [mul_pow, ← pow_mul, Nat.mul_comm k 3, pow_mul]
    norm_num
  have h3 : (∑ k ∈ Finset.range n, W k ^ 3) ≤ 2 * b^3 := by
    simp_rw [h8e]
    rw [← Finset.mul_sum]
    calc
      _ ≤ a^3 * ((8 : ℝ)^n / 7) := mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = W n ^ 3 / 7 := by rw [h8e]; ring
      _ ≤ (2 * b)^3 / 7 := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (hw n).le htop 3) (by norm_num)
      _ ≤ _ := by nlinarith only [pow_nonneg hb 3]
  have hInv (k : ℕ) : (W k)⁻¹ = a⁻¹ * (1 / 2 : ℝ)^k := by
    simp [W, inv_pow, one_div, mul_comm]
  have hneg : (∑ k ∈ Finset.range n, (W k)⁻¹) ≤ 2 / a := by
    simp_rw [hInv]
    rw [← Finset.mul_sum]
    calc
      _ ≤ a⁻¹ * 2 := mul_le_mul_of_nonneg_left hhalf (by positivity)
      _ = _ := by ring
  change (∑ k ∈ Finset.range n, (η^2 / W k) * (A * W k^4 + B)) ≤ _
  calc
    _ = ∑ k ∈ Finset.range n, (A * η^2 * W k^3 + B * η^2 * (W k)⁻¹) := by
      apply Finset.sum_congr rfl
      intro k _
      field_simp [(hw k).ne'] <;> ring
    _ = A * η^2 * (∑ k ∈ Finset.range n, W k^3) +
          B * η^2 * (∑ k ∈ Finset.range n, (W k)⁻¹) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ A * η^2 * (2 * b^3) + B * η^2 * (2 / a) :=
      add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity))
        (mul_le_mul_of_nonneg_left hneg (by positivity))
    _ = _ := by ring

/-- A common power gain for the mid-speed density term, valid on both ranges. -/
theorem farImpulse_mid_scale {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) * etaScale β N ^ 3 * (lScale N ^ (-(rangeOf β).eSlow)) ^ 3 ≤
      lScale N ^ (-(0.015 : ℝ)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL := one_lt_lScale hN
  have hL0 : 0 < lScale N := by linarith
  have hcast : lScale N ^ (42 : ℝ) = N := by
    unfold lScale
    rw [← Real.rpow_mul hn.le, show (1 / 42 : ℝ) * 42 = 1 by norm_num, Real.rpow_one]
  rw [etaScale_eq β (show 0 < N by omega), ← Real.rpow_mul_natCast hL0.le,
    ← Real.rpow_mul_natCast hL0.le, ← hcast, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
  refine Real.rpow_le_rpow_of_exponent_le hL.le ?_
  by_cases hstd : β ≤ 67 / 120
  · have hq : 9.275 ≤ QExp β := by unfold QExp; linarith
    have he := low_mid_exponent_std hq
    simp only [rangeOf, ite_eq_left hstd, Nat.cast_ofNat]
    linarith
  · have hq : 9.24 ≤ QExp β := by unfold QExp; linarith [hβ.2]
    have he := low_mid_exponent_ext hq
    simp only [rangeOf, ite_eq_right hstd, Nat.cast_ofNat]
    linarith

/-- The ascending dyadic budget at the actual scales of the mid-speed count. -/
theorem farImpulse_mid_bound_scaled {β Cm : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hCm : 0 ≤ Cm) {N : ℕ} (hN : 2 ≤ N) (n : ℕ)
    (htop : (lScale N ^ deltaPath * etaScale β N) * (2 : ℝ)^n ≤
      2 * (Cm * lScale N ^ (-(rangeOf β).eSlow))) :
    let η := etaScale β N
    let W (k : ℕ) := (lScale N ^ deltaPath * η) * (2 : ℝ)^k
    (∑ k ∈ Finset.range n, (η^2 / W k) * ((N : ℝ) * η^2 * W k^4 + Real.log N)) ≤
      2 * η * (Cm^3 * lScale N ^ (-(0.015 : ℝ)) + lScale N ^ (-deltaPath) * Real.log N) := by
  dsimp only
  let L := lScale N
  let η := etaScale β N
  let b := L ^ (-(rangeOf β).eSlow)
  have hL : 0 < L := by linarith [one_lt_lScale hN]
  have hη : 0 < η := by
    change 0 < etaScale β N
    rw [etaScale_eq β (show 0 < N by omega)]
    exact Real.rpow_pos_of_pos hL _
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have had : 0 < L ^ deltaPath := Real.rpow_pos_of_pos hL _
  have hb : 0 ≤ b := Real.rpow_nonneg hL.le _
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hn
  have hh := farImpulse_mid_dyadic_budget (η := η) (A := (N : ℝ) * η^2) (B := Real.log N)
    (by positivity) hlog (mul_pos had hη) (mul_nonneg hCm hb) n htop
  refine hh.trans ?_
  change 2 * ((N : ℝ) * η^2) * η^2 * (Cm * b)^3 + 2 * Real.log N * η^2 / (L ^ deltaPath * η)
      ≤ 2 * η * (Cm^3 * L ^ (-(0.015 : ℝ)) + L ^ (-deltaPath) * Real.log N)
  have hd : 2 * Real.log N * η^2 / (L ^ deltaPath * η) =
      2 * η * (L ^ (-deltaPath) * Real.log N) := by
    rw [Real.rpow_neg hL.le]
    field_simp [hη.ne', had.ne'] <;> ring
  rw [hd, mul_add, mul_pow]
  refine add_le_add ?_ le_rfl
  calc
    _ = (2 * η * Cm^3) * ((N : ℝ) * η^3 * b^3) := by ring
    _ ≤ (2 * η * Cm^3) * L ^ (-(0.015 : ℝ)) :=
      mul_le_mul_of_nonneg_left (farImpulse_mid_scale hβ hN) (by positivity)
    _ = _ := by ring

/-- A finite family of dyadic lower endpoints covers the entire initial-distance band;
its largest lower endpoint still satisfies the original counting cutoff. -/
theorem farImpulse_mid_grid {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ n : ℕ, a * (2 : ℝ)^n ≤ 2 * b ∧
      (∀ k < n, a * (2 : ℝ)^k ≤ b) ∧
      ∀ d ∈ Set.Icc a b, ∃ k < n, d ∈ Set.Icc (a * (2 : ℝ)^k) (2 * (a * (2 : ℝ)^k)) := by
  let t (d : ℝ) := Real.logb 2 (d / a)
  have ht (d : ℝ) (hd : a ≤ d) : 0 ≤ t d := by
    exact Real.logb_nonneg (by norm_num) (by rwa [le_div_iff₀ ha, one_mul])
  have hp (d : ℝ) (hd : a ≤ d) : (2 : ℝ) ^ t d = d / a :=
    Real.rpow_logb (by norm_num) (by norm_num) (div_pos (ha.trans_le hd) ha)
  have hleft (d : ℝ) (hd : a ≤ d) : a * (2 : ℝ)^⌊t d⌋₊ ≤ d := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (Nat.floor_le (ht d hd))
    rw [hp d hd, Real.rpow_natCast, le_div_iff₀ ha, mul_comm] at hh
    exact hh
  have hright (d : ℝ) (hd : a ≤ d) : d ≤ 2 * (a * (2 : ℝ)^⌊t d⌋₊) := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (Nat.lt_floor_add_one (t d)).le
    rw [hp d hd, Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast, div_le_iff₀ ha] at hh
    linarith only [hh]
  refine ⟨⌊t b⌋₊ + 1, ?_, ?_, ?_⟩
  · rw [pow_succ, ← mul_assoc, mul_comm _ (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (hleft b hab) (by norm_num)
  · intro k hk
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_of_lt_succ hk)) ha.le).trans (hleft b hab)
  · intro d hd
    have htmon : t d ≤ t b := by
      exact Real.logb_le_logb_of_le (by norm_num) (div_pos (ha.trans_le hd.1) ha)
        (div_le_div_of_nonneg_right hd.2 ha.le)
    exact ⟨⌊t d⌋₊, Nat.lt_succ_of_le (Nat.floor_mono htmon), hleft d hd.1, hright d hd.1⟩

end CoulombCutoff
