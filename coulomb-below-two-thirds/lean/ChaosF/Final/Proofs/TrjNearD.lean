module

public import ChaosF.Final.Proofs.TrjDefs
public import ChaosF.Final.Proofs.TrjBnd
public import ChaosF.Final.Proofs.TrjNum

/-! # Part F, `trj_near` N4 (prefix `trn_`): the numerics of the sum over the inner steps -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset
open ChaosF

/-- N4: with `n ≤ 2T/h + 1` steps, `K₀ ≤ Kc L^M p₊` list sizes, the step sums `P ≤ Csm N² r_c²`
(`r_c = N^{-31/50}`) and step lengths `H ≤ h`, the total is `≤ C N D`, `D = N^{-1/3}`. -/
theorem trn_rpow_nat (x : ℝ) (hx : 0 < x) (a : ℝ) (k : ℕ) : (x ^ a) ^ k = x ^ (a * k) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]

theorem trn_numerics (T Kc Csm Cf : ℝ) (M m : ℕ) (hT : 0 ≤ T) (hKc : 0 ≤ Kc) (hCf : 0 ≤ Cf) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ β : ℝ, 7 / 10 ≤ β → β ≤ 739 / 1000 → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (n K₀ : ℕ) (P H : ℝ), (n : ℝ) ≤ 2 * T / scH N + 1 →
        (K₀ : ℝ) ≤ Kc * logScale N ^ M * pPlus (scH N) N →
        0 ≤ P → P ≤ Csm * (N : ℝ) ^ 2 * ((N : ℝ) ^ (-(31 / 50 : ℝ))) ^ 2 → 0 ≤ H → H ≤ scH N →
        (n : ℝ) * ((K₀ : ℝ) ^ 3 * Real.sqrt (charge N / coreRadius β N)) +
          (n : ℝ) * ((K₀ : ℝ) ^ 2 * Cf * H) +
          ((m : ℝ) ^ 3 * Real.sqrt (charge N / coreRadius β N) + (m : ℝ) ^ 2 * Cf * H) * P ≤
        C * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (trj_log_pow M)
  have hKc6 : 0 ≤ 6 * Kc := by linarith
  have h1T : 0 ≤ 2 * T + 1 := by linarith
  have hC0 : 0 ≤ (2 * T + 1) * (6 * Kc) ^ 3 + (2 * T + 1) * (6 * Kc) ^ 2 * Cf +
      (m : ℝ) ^ 3 * |Csm| + (m : ℝ) ^ 2 * Cf * |Csm| := by
    have h2 := mul_nonneg h1T (pow_nonneg hKc6 3)
    have h3 := mul_nonneg (mul_nonneg h1T (pow_nonneg hKc6 2)) hCf
    have h4 := mul_nonneg (pow_nonneg (Nat.cast_nonneg m) 3) (abs_nonneg Csm)
    have h5 := mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg m) 2) hCf) (abs_nonneg Csm)
    linarith
  refine ⟨(2 * T + 1) * (6 * Kc) ^ 3 + (2 * T + 1) * (6 * Kc) ^ 2 * Cf +
      (m : ℝ) ^ 3 * |Csm| + (m : ℝ) ^ 2 * Cf * |Csm| + 1, by linarith, max N₁ 2,
    fun β hβ1 hβ2 N hN hN2 n K₀ P H hn hK hP0 hPle hH0 hHle => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hx0 : (0 : ℝ) < N := by linarith
  have hh : scH N = (N : ℝ) ^ (-(13044 / 50000 : ℝ)) := by
    rw [trj_scH_eq]; congr 1; norm_num [ChaosF.eta]
  have hshpos : 0 < scH N := by rw [hh]; exact Real.rpow_pos_of_pos hx0 _
  -- the number of steps
  have hn' : (n : ℝ) ≤ (2 * T + 1) * (N : ℝ) ^ (13044 / 50000 : ℝ) := by
    have h1 : 2 * T / scH N = 2 * T * (N : ℝ) ^ (13044 / 50000 : ℝ) := by
      rw [hh, Real.rpow_neg hx0.le, div_inv_eq_mul]
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ (13044 / 50000 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    rw [h1] at hn
    linarith
  -- the square root of the charge over the core radius
  have hρ : Real.sqrt (charge N / coreRadius β N) ≤ (N : ℝ) ^ (-(261 / 2000 : ℝ)) := by
    have hq : charge N / coreRadius β N = (N : ℝ) ^ (β - 1) := by
      show (N : ℝ)⁻¹ / (N : ℝ) ^ (-β) = (N : ℝ) ^ (β - 1)
      rw [Real.rpow_sub hx0, Real.rpow_neg hx0.le, Real.rpow_one, div_inv_eq_mul]
      ring
    have hsq : Real.sqrt ((N : ℝ) ^ (β - 1)) = (N : ℝ) ^ ((β - 1) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
      congr 1
      ring
    rw [hq, hsq]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  -- the list size
  have hpr := trj_pplus_ratio N hN2
  have hp0 : 0 ≤ pPlus (scH N) N := by
    have := mul_nonneg hpr.1 hshpos.le
    rwa [div_mul_cancel₀ _ hshpos.ne'] at this
  have hp1 : pPlus (scH N) N ≤ 3 * (N : ℝ) ^ (2 / 5 - 13044 / 50000 : ℝ) := by
    have h1 := (div_le_iff₀ hshpos).1 hpr.2
    have h2 : (N : ℝ) ^ (2 / 5 : ℝ) * scH N = (N : ℝ) ^ (2 / 5 - 13044 / 50000 : ℝ) := by
      rw [hh, sub_eq_add_neg, Real.rpow_add hx0]
    calc pPlus (scH N) N ≤ 3 * (N : ℝ) ^ (2 / 5 : ℝ) * scH N := h1
      _ = 3 * ((N : ℝ) ^ (2 / 5 : ℝ) * scH N) := by ring
      _ = 3 * (N : ℝ) ^ (2 / 5 - 13044 / 50000 : ℝ) := by rw [h2]
  have hLM : logScale N ^ M ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 100) :=
    hN₁ N (le_trans (le_max_left _ _) hN)
  have hK6 : (K₀ : ℝ) ≤ 6 * Kc * (N : ℝ) ^ (14912 / 100000 : ℝ) := by
    have e1 : (N : ℝ) ^ (2 / 5 - 13044 / 50000 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 100) =
        (N : ℝ) ^ (14912 / 100000 : ℝ) := by
      rw [← Real.rpow_add hx0]; norm_num
    calc (K₀ : ℝ) ≤ Kc * logScale N ^ M * pPlus (scH N) N := hK
      _ ≤ Kc * (2 * (N : ℝ) ^ ((1 : ℝ) / 100)) * (3 * (N : ℝ) ^ (2 / 5 - 13044 / 50000 : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hLM hKc) hp1 hp0
          (mul_nonneg hKc (by positivity))
      _ = 6 * Kc * (N : ℝ) ^ (14912 / 100000 : ℝ) := by rw [← e1]; ring
  -- the pair sum
  have hPe : (N : ℝ) ^ 2 * ((N : ℝ) ^ (-(31 / 50 : ℝ))) ^ 2 = (N : ℝ) ^ (19 / 25 : ℝ) := by
    rw [trn_rpow_nat _ hx0 _ 2, ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hx0]
    norm_num
  have hP1 : P ≤ |Csm| * (N : ℝ) ^ (19 / 25 : ℝ) := by
    have h1 : P ≤ Csm * (N : ℝ) ^ (19 / 25 : ℝ) := by
      have := hPle
      rw [mul_assoc, hPe] at this
      exact this
    exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self Csm) (Real.rpow_nonneg hx0.le _))
  have hH1 : H ≤ (N : ℝ) ^ (-(13044 / 50000 : ℝ)) := by rw [← hh]; exact hHle
  -- exponent identities
  have r1 : (N : ℝ) ^ (13044 / 50000 : ℝ) * ((N : ℝ) ^ (14912 / 100000 : ℝ)) ^ 3 *
      (N : ℝ) ^ (-(261 / 2000 : ℝ)) = (N : ℝ) ^ (57774 / 100000 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    norm_num
  have r2 : (N : ℝ) ^ (13044 / 50000 : ℝ) * ((N : ℝ) ^ (14912 / 100000 : ℝ)) ^ 2 *
      (N : ℝ) ^ (-(13044 / 50000 : ℝ)) = (N : ℝ) ^ (29824 / 100000 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    norm_num
  have r3 : (N : ℝ) ^ (-(261 / 2000 : ℝ)) * (N : ℝ) ^ (19 / 25 : ℝ) = (N : ℝ) ^ (6295 / 10000 : ℝ) := by
    rw [← Real.rpow_add hx0]; norm_num
  have r4 : (N : ℝ) ^ (-(13044 / 50000 : ℝ)) * (N : ℝ) ^ (19 / 25 : ℝ) = (N : ℝ) ^ (49912 / 100000 : ℝ) := by
    rw [← Real.rpow_add hx0]; norm_num
  -- the four terms
  have hρ0 : 0 ≤ Real.sqrt (charge N / coreRadius β N) := Real.sqrt_nonneg _
  have hK0 : (0 : ℝ) ≤ (K₀ : ℝ) := Nat.cast_nonneg _
  have hNe : ∀ e : ℝ, 0 ≤ (N : ℝ) ^ e := fun e => Real.rpow_nonneg hx0.le e
  have A1 : (n : ℝ) * ((K₀ : ℝ) ^ 3 * Real.sqrt (charge N / coreRadius β N)) ≤
      ((2 * T + 1) * (N : ℝ) ^ (13044 / 50000 : ℝ)) *
        ((6 * Kc * (N : ℝ) ^ (14912 / 100000 : ℝ)) ^ 3 * (N : ℝ) ^ (-(261 / 2000 : ℝ))) :=
    mul_le_mul hn' (mul_le_mul (by gcongr) hρ hρ0
      (pow_nonneg (mul_nonneg hKc6 (hNe _)) 3)) (mul_nonneg (pow_nonneg hK0 3) hρ0)
      (mul_nonneg h1T (hNe _))
  have A2 : (n : ℝ) * ((K₀ : ℝ) ^ 2 * Cf * H) ≤
      ((2 * T + 1) * (N : ℝ) ^ (13044 / 50000 : ℝ)) *
        ((6 * Kc * (N : ℝ) ^ (14912 / 100000 : ℝ)) ^ 2 * Cf * (N : ℝ) ^ (-(13044 / 50000 : ℝ))) :=
    mul_le_mul hn' (mul_le_mul (mul_le_mul_of_nonneg_right (by gcongr) hCf)
      hH1 hH0 (mul_nonneg (pow_nonneg (mul_nonneg hKc6 (hNe _)) 2) hCf))
      (mul_nonneg (mul_nonneg (pow_nonneg hK0 2) hCf) hH0) (mul_nonneg h1T (hNe _))
  have A3 : ((m : ℝ) ^ 3 * Real.sqrt (charge N / coreRadius β N) + (m : ℝ) ^ 2 * Cf * H) * P ≤
      ((m : ℝ) ^ 3 * (N : ℝ) ^ (-(261 / 2000 : ℝ)) + (m : ℝ) ^ 2 * Cf * (N : ℝ) ^ (-(13044 / 50000 : ℝ))) *
        (|Csm| * (N : ℝ) ^ (19 / 25 : ℝ)) :=
    mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hρ (pow_nonneg (Nat.cast_nonneg m) 3))
      (mul_le_mul_of_nonneg_left hH1 (mul_nonneg (pow_nonneg (Nat.cast_nonneg m) 2) hCf)))
      hP1 hP0 (add_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg m) 3) (hNe _))
        (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg m) 2) hCf) (hNe _)))
  have E1 : ((2 * T + 1) * (N : ℝ) ^ (13044 / 50000 : ℝ)) *
      ((6 * Kc * (N : ℝ) ^ (14912 / 100000 : ℝ)) ^ 3 * (N : ℝ) ^ (-(261 / 2000 : ℝ))) =
      ((2 * T + 1) * (6 * Kc) ^ 3) * (N : ℝ) ^ (57774 / 100000 : ℝ) := by
    linear_combination ((2 * T + 1) * (6 * Kc) ^ 3) * r1
  have E2 : ((2 * T + 1) * (N : ℝ) ^ (13044 / 50000 : ℝ)) *
      ((6 * Kc * (N : ℝ) ^ (14912 / 100000 : ℝ)) ^ 2 * Cf * (N : ℝ) ^ (-(13044 / 50000 : ℝ))) =
      ((2 * T + 1) * (6 * Kc) ^ 2 * Cf) * (N : ℝ) ^ (29824 / 100000 : ℝ) := by
    linear_combination ((2 * T + 1) * (6 * Kc) ^ 2 * Cf) * r2
  have E3 : ((m : ℝ) ^ 3 * (N : ℝ) ^ (-(261 / 2000 : ℝ)) + (m : ℝ) ^ 2 * Cf * (N : ℝ) ^ (-(13044 / 50000 : ℝ))) *
      (|Csm| * (N : ℝ) ^ (19 / 25 : ℝ)) =
      ((m : ℝ) ^ 3 * |Csm|) * (N : ℝ) ^ (6295 / 10000 : ℝ) +
        ((m : ℝ) ^ 2 * Cf * |Csm|) * (N : ℝ) ^ (49912 / 100000 : ℝ) := by
    linear_combination ((m : ℝ) ^ 3 * |Csm|) * r3 + ((m : ℝ) ^ 2 * Cf * |Csm|) * r4
  -- all exponents are at most 2/3
  have hb : ∀ e : ℝ, e ≤ 2 / 3 → (N : ℝ) ^ e ≤ (N : ℝ) ^ (2 / 3 : ℝ) :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hx1 he
  have f1 := mul_le_mul_of_nonneg_left (hb (57774 / 100000) (by norm_num))
    (mul_nonneg h1T (pow_nonneg hKc6 3))
  have f2 := mul_le_mul_of_nonneg_left (hb (29824 / 100000) (by norm_num))
    (mul_nonneg (mul_nonneg h1T (pow_nonneg hKc6 2)) hCf)
  have f3 := mul_le_mul_of_nonneg_left (hb (6295 / 10000) (by norm_num))
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg m) 3) (abs_nonneg Csm))
  have f4 := mul_le_mul_of_nonneg_left (hb (49912 / 100000) (by norm_num))
    (mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg m) 2) hCf) (abs_nonneg Csm))
  have hN23 : (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) = (N : ℝ) ^ (2 / 3 : ℝ) := by
    rw [show (2 / 3 : ℝ) = 1 + -(1 / 3) by norm_num, Real.rpow_add hx0, Real.rpow_one]
  have hN23' : 0 ≤ (N : ℝ) ^ (2 / 3 : ℝ) := hNe _
  have hR : ∀ C : ℝ, C * (N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) = C * (N : ℝ) ^ (2 / 3 : ℝ) :=
    fun C => by rw [mul_assoc, hN23]
  rw [hR]
  have key := add_le_add (add_le_add A1 A2) A3
  linarith [key, E1, E2, E3, f1, f2, f3, f4, hN23']

end ChaosF.Proofs
