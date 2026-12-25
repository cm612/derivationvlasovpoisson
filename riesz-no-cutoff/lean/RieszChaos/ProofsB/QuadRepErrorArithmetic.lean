module

public import RieszChaos.ProofsB.QuadraticReplacementTransfer
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Arithmetic for the Gaussian replacement error

Explicit polynomial bounds on the one-particle moments and the operator norm
of the covariance matrix imply that `quadRepError` tends to zero, with the
honest `N = n + 1` normalisation `empiricalScale n = N^{-1/2}`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators

namespace RieszChaos.PathLossMixture

noncomputable section

lemma quadRep_nat_add_one_pos (n : ℕ) : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by
  positivity

lemma empiricalScale_eq_rpow (n : ℕ) :
    empiricalScale n = (((n + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) := by
  unfold empiricalScale
  have hN : 0 < ((n + 1 : ℕ) : ℝ) := quadRep_nat_add_one_pos n
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hN.le]

lemma empiricalScale_le_one (n : ℕ) : empiricalScale n ≤ 1 := by
  unfold empiricalScale
  have hN : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    have h1 : (1 : ℕ) ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    exact_mod_cast h1
  have hsqrt : (1 : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hN
  have hpos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hsqrt
  rw [inv_le_comm₀ hpos zero_lt_one]
  simp only [inv_one]
  exact hsqrt

/-- The `N = n + 1` factor is consumed exactly by `s^3`, where `s = N^{-1/2}`. -/
lemma nat_add_one_mul_empiricalScale_cube (n : ℕ) :
    (((n + 1 : ℕ) : ℝ)) * (empiricalScale n) ^ 3 = empiricalScale n := by
  have hs2 : (empiricalScale n) ^ 2 = (((n + 1 : ℕ) : ℝ))⁻¹ := empiricalScale_sq n
  have hN : (((n + 1 : ℕ) : ℝ)) ≠ 0 := (quadRep_nat_add_one_pos n).ne'
  calc (((n + 1 : ℕ) : ℝ)) * (empiricalScale n) ^ 3
      = (((n + 1 : ℕ) : ℝ) * (empiricalScale n) ^ 2) * empiricalScale n := by ring
    _ = 1 * empiricalScale n := by rw [hs2]; field_simp
    _ = empiricalScale n := one_mul _

lemma pow36_rpow_three_quarters {x : ℝ} (hx : 0 ≤ x) :
    (x ^ 36 : ℝ) ^ (3 / 4 : ℝ) = x ^ 27 := by
  rw [← Real.rpow_natCast x 36, ← Real.rpow_mul hx]
  norm_num

lemma pow36_rpow_one_quarter {x : ℝ} (hx : 0 ≤ x) :
    (x ^ 36 : ℝ) ^ (1 / 4 : ℝ) = x ^ 9 := by
  rw [← Real.rpow_natCast x 36, ← Real.rpow_mul hx]
  norm_num

/-- Bound of `s * m^54` under the polynomial scale `m ≤ 2 N^(1/500)`. -/
lemma empiricalScale_mul_pow54_le (n : ℕ) {m : ℝ} (hm0 : 0 ≤ m)
    (hmN : m ≤ 2 * (((n + 1 : ℕ) : ℝ)) ^ (1 / 500 : ℝ)) :
    empiricalScale n * m ^ 54 ≤
      2 ^ 54 * (((n + 1 : ℕ) : ℝ)) ^ (-(49 / 125 : ℝ)) := by
  have hN : 0 < ((n + 1 : ℕ) : ℝ) := quadRep_nat_add_one_pos n
  have hpow : m ^ 54 ≤ (2 * (((n + 1 : ℕ) : ℝ)) ^ (1 / 500 : ℝ)) ^ 54 :=
    pow_le_pow_left₀ hm0 hmN 54
  have hpow' : (2 * (((n + 1 : ℕ) : ℝ)) ^ (1 / 500 : ℝ)) ^ 54 =
      2 ^ 54 * (((n + 1 : ℕ) : ℝ)) ^ (54 * (1 / 500 : ℝ)) := by
    rw [mul_pow]
    congr 1
    rw [← Real.rpow_natCast ((((n + 1 : ℕ) : ℝ)) ^ (1 / 500 : ℝ)) 54]
    rw [← Real.rpow_mul hN.le]
    ring_nf
  have hs : empiricalScale n = (((n + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) :=
    empiricalScale_eq_rpow n
  have hstep : empiricalScale n * m ^ 54 ≤
      (((n + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) *
        (2 ^ 54 * (((n + 1 : ℕ) : ℝ)) ^ (54 * (1 / 500 : ℝ))) := by
    rw [hs]
    exact mul_le_mul_of_nonneg_left (hpow.trans_eq hpow') (Real.rpow_nonneg hN.le _)
  refine hstep.trans_eq ?_
  calc (((n + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) *
        (2 ^ 54 * (((n + 1 : ℕ) : ℝ)) ^ (54 * (1 / 500 : ℝ)))
      = 2 ^ 54 * ((((n + 1 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) *
          (((n + 1 : ℕ) : ℝ)) ^ (54 * (1 / 500 : ℝ))) := by ring
    _ = 2 ^ 54 * (((n + 1 : ℕ) : ℝ)) ^ (-(49 / 125 : ℝ)) := by
        congr 1
        rw [← Real.rpow_add hN]
        congr 1
        norm_num

/-- Pointwise bound of `quadRepError` by `C₀ * s * m^54`, with a constant
`C₀` depending only on the polynomial moment constant `A`, the lower bound
`d₀` on the normalisation, the upper bound `C` on the operator norm, and `t`. -/
lemma quadRepError_le_of_bounds
    {A d0 C t : ℝ} (hA : 0 ≤ A) (hd0 : 0 < d0) (hC : 0 ≤ C) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧
      ∀ (n : ℕ) (d CB M2 M4 M6 m : ℝ),
        0 ≤ m → 1 ≤ m → d0 ≤ d → 0 ≤ CB → CB ≤ C →
        0 ≤ M2 → 0 ≤ M4 → 0 ≤ M6 →
        M2 ≤ A * m ^ 18 → M4 ≤ A * m ^ 36 → M6 ≤ A * m ^ 54 →
        quadRepError n (empiricalScale n) d CB M2 M4 M6 t ≤
          C0 * (empiricalScale n * m ^ 54) := by
  let K : ℝ := A + 3 * A ^ 2
  have hK : 0 ≤ K := by positivity
  let P1 : ℝ := K ^ (3 / 4 : ℝ) * A ^ (3 / 4 : ℝ)
  let P3 : ℝ := K ^ (1 / 4 : ℝ) * A ^ (3 / 4 : ℝ)
  have hP1 : 0 ≤ P1 := by positivity
  have hP3 : 0 ≤ P3 := by positivity
  let c1 : ℝ := 8 * |t| ^ 3 * C ^ 3 / d0 ^ 3
  let c2 : ℝ := 12 * t ^ 2 * C ^ 2 / d0 ^ 2
  have hc1 : 0 ≤ c1 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  let C0 : ℝ := 2 * (c1 * (4 * (P1 + A)) + c2 * (P3 + A))
  have hC0 : 0 ≤ C0 := by positivity
  refine ⟨C0, hC0, ?_⟩
  intro n d CB M2 M4 M6 m hm0 hm1 hd hCB0 hCBC hM2nn hM4nn hM6nn hM2 hM4 hM6
  set s : ℝ := empiricalScale n with hsdef
  have hs0 : 0 ≤ s := empiricalScale_nonneg n
  have hs1 : s ≤ 1 := empiricalScale_le_one n
  have hN : 0 < ((n + 1 : ℕ) : ℝ) := quadRep_nat_add_one_pos n
  have hNs3 : (((n + 1 : ℕ) : ℝ)) * s ^ 3 = s := by
    simpa [s] using nat_add_one_mul_empiricalScale_cube n
  have hdpos : 0 < d := lt_of_lt_of_le hd0 hd
  -- bounds on the moment factors
  have hM4_34 : M4 ^ (3 / 4 : ℝ) ≤ A ^ (3 / 4 : ℝ) * m ^ 27 := by
    have hm36 : 0 ≤ m ^ 36 := pow_nonneg hm0 36
    calc M4 ^ (3 / 4 : ℝ)
        ≤ (A * m ^ 36) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow hM4nn hM4 (by norm_num)
      _ = A ^ (3 / 4 : ℝ) * (m ^ 36) ^ (3 / 4 : ℝ) := Real.mul_rpow hA hm36
      _ = A ^ (3 / 4 : ℝ) * m ^ 27 := by rw [pow36_rpow_three_quarters hm0]
  have hsum : M4 + 3 * M2 ^ 2 ≤ K * m ^ 36 := by
    have hsq : M2 ^ 2 ≤ (A * m ^ 18) ^ 2 := pow_le_pow_left₀ hM2nn hM2 2
    have hsq' : (A * m ^ 18) ^ 2 = A ^ 2 * m ^ 36 := by
      rw [mul_pow, ← pow_mul]
    have hsq'' : M2 ^ 2 ≤ A ^ 2 * m ^ 36 := hsq.trans_eq hsq'
    calc M4 + 3 * M2 ^ 2 ≤ A * m ^ 36 + 3 * (A ^ 2 * m ^ 36) := by nlinarith
      _ = (A + 3 * A ^ 2) * m ^ 36 := by ring
      _ = K * m ^ 36 := by rfl
  have hsum0 : 0 ≤ M4 + 3 * M2 ^ 2 := by positivity
  have hsum_34 : (M4 + 3 * M2 ^ 2) ^ (3 / 4 : ℝ) ≤ K ^ (3 / 4 : ℝ) * m ^ 27 := by
    have hm36 : 0 ≤ m ^ 36 := pow_nonneg hm0 36
    calc (M4 + 3 * M2 ^ 2) ^ (3 / 4 : ℝ)
        ≤ (K * m ^ 36) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow hsum0 hsum (by norm_num)
      _ = K ^ (3 / 4 : ℝ) * (m ^ 36) ^ (3 / 4 : ℝ) := Real.mul_rpow hK hm36
      _ = K ^ (3 / 4 : ℝ) * m ^ 27 := by rw [pow36_rpow_three_quarters hm0]
  have hsum_14 : (M4 + 3 * M2 ^ 2) ^ (1 / 4 : ℝ) ≤ K ^ (1 / 4 : ℝ) * m ^ 9 := by
    have hm36 : 0 ≤ m ^ 36 := pow_nonneg hm0 36
    calc (M4 + 3 * M2 ^ 2) ^ (1 / 4 : ℝ)
        ≤ (K * m ^ 36) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hsum0 hsum (by norm_num)
      _ = K ^ (1 / 4 : ℝ) * (m ^ 36) ^ (1 / 4 : ℝ) := Real.mul_rpow hK hm36
      _ = K ^ (1 / 4 : ℝ) * m ^ 9 := by rw [pow36_rpow_one_quarter hm0]
  have hm_pow : m ^ 36 ≤ m ^ 54 := pow_le_pow_right₀ hm1 (by norm_num)
  have hM4_54 : M4 ≤ A * m ^ 54 :=
    hM4.trans (mul_le_mul_of_nonneg_left hm_pow hA)
  have hM6_54 : M6 ≤ A * m ^ 54 := hM6
  have hs4 : s ^ 4 ≤ s ^ 3 := by
    have hs3 : 0 ≤ s ^ 3 := pow_nonneg hs0 3
    calc s ^ 4 = s ^ 3 * s := by ring
      _ ≤ s ^ 3 * 1 := mul_le_mul_of_nonneg_left hs1 hs3
      _ = s ^ 3 := mul_one _
  have hs6 : s ^ 6 ≤ s ^ 3 := by
    have hs3 : 0 ≤ s ^ 3 := pow_nonneg hs0 3
    have hs3le : s ^ 3 ≤ 1 := pow_le_one₀ hs0 hs1
    calc s ^ 6 = s ^ 3 * s ^ 3 := by ring
      _ ≤ s ^ 3 * 1 := mul_le_mul_of_nonneg_left hs3le hs3
      _ = s ^ 3 := mul_one _
  -- bounds on the two Taylor coefficients
  have hcoef1 : 8 * |t| ^ 3 * CB ^ 3 / d ^ 3 ≤ c1 := by
    have hCB3 : CB ^ 3 ≤ C ^ 3 := pow_le_pow_left₀ hCB0 hCBC 3
    have hd3 : d0 ^ 3 ≤ d ^ 3 := pow_le_pow_left₀ hd0.le hd 3
    have hnum0 : 0 ≤ 8 * |t| ^ 3 * CB ^ 3 := by positivity
    have hnum : 8 * |t| ^ 3 * CB ^ 3 ≤ 8 * |t| ^ 3 * C ^ 3 := by
      refine mul_le_mul_of_nonneg_left hCB3 (by positivity)
    exact div_le_div₀ (by positivity) hnum (by positivity) hd3
  have hcoef2 : 12 * t ^ 2 * CB ^ 2 / d ^ 2 ≤ c2 := by
    have hCB2 : CB ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ hCB0 hCBC 2
    have hd2 : d0 ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hd0.le hd 2
    have hnum : 12 * t ^ 2 * CB ^ 2 ≤ 12 * t ^ 2 * C ^ 2 := by
      refine mul_le_mul_of_nonneg_left hCB2 (by positivity)
    exact div_le_div₀ (by positivity) hnum (by positivity) hd2
  -- bounds on the four products of moments and `s`-powers
  have hprodA : (M4 + 3 * M2 ^ 2) ^ (3 / 4 : ℝ) * (M4 ^ (3 / 4 : ℝ) * s ^ 3) ≤
      P1 * (m ^ 54 * s ^ 3) := by
    have h1 : M4 ^ (3 / 4 : ℝ) * s ^ 3 ≤
        (A ^ (3 / 4 : ℝ) * m ^ 27) * s ^ 3 :=
      mul_le_mul_of_nonneg_right hM4_34 (pow_nonneg hs0 3)
    have h2 : (M4 + 3 * M2 ^ 2) ^ (3 / 4 : ℝ) *
          (M4 ^ (3 / 4 : ℝ) * s ^ 3) ≤
        (K ^ (3 / 4 : ℝ) * m ^ 27) * ((A ^ (3 / 4 : ℝ) * m ^ 27) * s ^ 3) :=
      mul_le_mul hsum_34 h1 (by positivity) (by positivity)
    calc (M4 + 3 * M2 ^ 2) ^ (3 / 4 : ℝ) * (M4 ^ (3 / 4 : ℝ) * s ^ 3)
        ≤ (K ^ (3 / 4 : ℝ) * m ^ 27) * ((A ^ (3 / 4 : ℝ) * m ^ 27) * s ^ 3) := h2
      _ = P1 * (m ^ 54 * s ^ 3) := by simp only [P1]; ring
  have hprodB : M6 * s ^ 6 ≤ A * (m ^ 54 * s ^ 3) := by
    have h1 : M6 * s ^ 6 ≤ (A * m ^ 54) * s ^ 3 :=
      mul_le_mul hM6_54 hs6 (pow_nonneg hs0 6) (by positivity)
    calc M6 * s ^ 6 ≤ (A * m ^ 54) * s ^ 3 := h1
      _ = A * (m ^ 54 * s ^ 3) := by ring
  have hprodC : (M4 + 3 * M2 ^ 2) ^ (1 / 4 : ℝ) * (M4 ^ (3 / 4 : ℝ) * s ^ 3) ≤
      P3 * (m ^ 54 * s ^ 3) := by
    have h1 : M4 ^ (3 / 4 : ℝ) * s ^ 3 ≤
        (A ^ (3 / 4 : ℝ) * m ^ 27) * s ^ 3 :=
      mul_le_mul_of_nonneg_right hM4_34 (pow_nonneg hs0 3)
    have h2 : (M4 + 3 * M2 ^ 2) ^ (1 / 4 : ℝ) *
          (M4 ^ (3 / 4 : ℝ) * s ^ 3) ≤
        (K ^ (1 / 4 : ℝ) * m ^ 9) * ((A ^ (3 / 4 : ℝ) * m ^ 27) * s ^ 3) :=
      mul_le_mul hsum_14 h1 (by positivity) (by positivity)
    have h3 : (K ^ (1 / 4 : ℝ) * m ^ 9) * ((A ^ (3 / 4 : ℝ) * m ^ 27) * s ^ 3) =
        P3 * (m ^ 36 * s ^ 3) := by simp only [P3]; ring
    refine h2.trans ?_
    rw [h3]
    have hpow : m ^ 36 * s ^ 3 ≤ m ^ 54 * s ^ 3 :=
      mul_le_mul_of_nonneg_right hm_pow (pow_nonneg hs0 3)
    exact mul_le_mul_of_nonneg_left hpow hP3
  have hprodD : M4 * s ^ 4 ≤ A * (m ^ 54 * s ^ 3) := by
    have h1 : M4 * s ^ 4 ≤ (A * m ^ 54) * s ^ 3 :=
      mul_le_mul hM4_54 hs4 (pow_nonneg hs0 4) (by positivity)
    calc M4 * s ^ 4 ≤ (A * m ^ 54) * s ^ 3 := h1
      _ = A * (m ^ 54 * s ^ 3) := by ring
  -- combine the bracket
  have hbr : 2 * ((8 * |t| ^ 3 * CB ^ 3 / d ^ 3) *
        (4 * ((M4 + 3 * M2 ^ 2) ^ (3 / 4 : ℝ) * (M4 ^ (3 / 4 : ℝ) * s ^ 3)) +
          4 * (M6 * s ^ 6)) +
      (12 * t ^ 2 * CB ^ 2 / d ^ 2) *
        ((M4 + 3 * M2 ^ 2) ^ (1 / 4 : ℝ) * (M4 ^ (3 / 4 : ℝ) * s ^ 3) +
          M4 * s ^ 4))
      ≤ 2 * (c1 * (4 * (P1 * (m ^ 54 * s ^ 3)) + 4 * (A * (m ^ 54 * s ^ 3))) +
        c2 * (P3 * (m ^ 54 * s ^ 3) + A * (m ^ 54 * s ^ 3))) := by
    have hcoef1nonneg : 0 ≤ 8 * |t| ^ 3 * CB ^ 3 / d ^ 3 :=
      div_nonneg (by positivity) (pow_pos hdpos 3).le
    have hcoef2nonneg : 0 ≤ 12 * t ^ 2 * CB ^ 2 / d ^ 2 :=
      div_nonneg (by positivity) (pow_pos hdpos 2).le
    have hinner1 : 4 * ((M4 + 3 * M2 ^ 2) ^ (3 / 4 : ℝ) *
          (M4 ^ (3 / 4 : ℝ) * s ^ 3)) + 4 * (M6 * s ^ 6) ≤
        4 * (P1 * (m ^ 54 * s ^ 3)) + 4 * (A * (m ^ 54 * s ^ 3)) := by
      gcongr
    have hinner2 : (M4 + 3 * M2 ^ 2) ^ (1 / 4 : ℝ) *
          (M4 ^ (3 / 4 : ℝ) * s ^ 3) + M4 * s ^ 4 ≤
        P3 * (m ^ 54 * s ^ 3) + A * (m ^ 54 * s ^ 3) := by
      gcongr
    have hpart1 : (8 * |t| ^ 3 * CB ^ 3 / d ^ 3) *
        (4 * ((M4 + 3 * M2 ^ 2) ^ (3 / 4 : ℝ) * (M4 ^ (3 / 4 : ℝ) * s ^ 3)) +
          4 * (M6 * s ^ 6)) ≤
        c1 * (4 * (P1 * (m ^ 54 * s ^ 3)) + 4 * (A * (m ^ 54 * s ^ 3))) :=
      mul_le_mul hcoef1 hinner1 (by positivity) hc1
    have hpart2 : (12 * t ^ 2 * CB ^ 2 / d ^ 2) *
        ((M4 + 3 * M2 ^ 2) ^ (1 / 4 : ℝ) * (M4 ^ (3 / 4 : ℝ) * s ^ 3) +
          M4 * s ^ 4) ≤
        c2 * (P3 * (m ^ 54 * s ^ 3) + A * (m ^ 54 * s ^ 3)) :=
      mul_le_mul hcoef2 hinner2 (by positivity) hc2
    have := add_le_add hpart1 hpart2
    nlinarith
  -- multiply by `N` and use `N s^3 = s`
  have hNcast : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [quadRepError, hNcast]
  have hbr' : 2 * (c1 * (4 * (P1 * (m ^ 54 * s ^ 3)) + 4 * (A * (m ^ 54 * s ^ 3))) +
        c2 * (P3 * (m ^ 54 * s ^ 3) + A * (m ^ 54 * s ^ 3))) =
      C0 * (m ^ 54 * s ^ 3) := by
    simp only [C0]
    ring
  have hmain : (((n + 1 : ℕ) : ℝ)) *
      (2 * (c1 * (4 * (P1 * (m ^ 54 * s ^ 3)) + 4 * (A * (m ^ 54 * s ^ 3))) +
        c2 * (P3 * (m ^ 54 * s ^ 3) + A * (m ^ 54 * s ^ 3)))) =
      C0 * (s * m ^ 54) := by
    rw [hbr']
    calc (((n + 1 : ℕ) : ℝ)) * (C0 * (m ^ 54 * s ^ 3))
        = C0 * (m ^ 54 * ((((n + 1 : ℕ) : ℝ)) * s ^ 3)) := by ring
      _ = C0 * (s * m ^ 54) := by rw [hNs3]; ring
  calc (((n + 1 : ℕ) : ℝ)) *
        (2 * ((8 * |t| ^ 3 * CB ^ 3 / d ^ 3) *
          (4 * ((M4 + 3 * M2 ^ 2) ^ (3 / 4 : ℝ) * (M4 ^ (3 / 4 : ℝ) * s ^ 3)) +
            4 * (M6 * s ^ 6)) +
        (12 * t ^ 2 * CB ^ 2 / d ^ 2) *
          ((M4 + 3 * M2 ^ 2) ^ (1 / 4 : ℝ) * (M4 ^ (3 / 4 : ℝ) * s ^ 3) +
            M4 * s ^ 4)))
      ≤ (((n + 1 : ℕ) : ℝ)) *
        (2 * (c1 * (4 * (P1 * (m ^ 54 * s ^ 3)) + 4 * (A * (m ^ 54 * s ^ 3))) +
          c2 * (P3 * (m ^ 54 * s ^ 3) + A * (m ^ 54 * s ^ 3)))) :=
        mul_le_mul_of_nonneg_left hbr hN.le
    _ = C0 * (s * m ^ 54) := hmain
    _ = C0 * (empiricalScale n * m ^ 54) := by rfl

lemma quadRepError_nonneg (n : ℕ) {d s CB M2 M4 M6 t : ℝ}
    (hs : 0 ≤ s) (hd : 0 < d) (hCB : 0 ≤ CB)
    (_hM2 : 0 ≤ M2) (hM4 : 0 ≤ M4) (hM6 : 0 ≤ M6) :
    0 ≤ quadRepError n s d CB M2 M4 M6 t := by
  unfold quadRepError
  have hN : 0 ≤ ((n : ℝ) + 1) := by positivity
  have hb1 : 0 ≤ M4 + 3 * M2 ^ 2 := by positivity
  positivity

/-- Sequence form: polynomial moment bounds of degree `18, 36, 54`, a positive
lower bound on `d` and a uniform upper bound on `CB` imply
`quadRepError → 0`. -/
theorem quadRepError_tendsto_zero
    (m : ℕ → ℕ) (d CB M2 M4 M6 : ℕ → ℝ) (t : ℝ)
    (hd : ∃ d0 : ℝ, 0 < d0 ∧ ∀ᶠ n : ℕ in atTop, d0 ≤ d n)
    (hCB : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, 0 ≤ CB n ∧ CB n ≤ C)
    (hMnn : ∀ᶠ n : ℕ in atTop, 0 ≤ M2 n ∧ 0 ≤ M4 n ∧ 0 ≤ M6 n)
    (hm : ∀ᶠ n : ℕ in atTop,
      (1 : ℝ) ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ 2 * (((n + 1 : ℕ) : ℝ)) ^ (1 / 500 : ℝ))
    (hMpoly : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
      M2 n ≤ A * (m n : ℝ) ^ 18 ∧
      M4 n ≤ A * (m n : ℝ) ^ 36 ∧
      M6 n ≤ A * (m n : ℝ) ^ 54) :
    Tendsto (fun n : ℕ =>
      quadRepError n (empiricalScale n) (d n) (CB n) (M2 n) (M4 n) (M6 n) t)
      atTop (𝓝 0) := by
  obtain ⟨d0, hd0pos, hde⟩ := hd
  obtain ⟨C, hCnonneg, hCBe⟩ := hCB
  obtain ⟨A, hA0, hAe⟩ := hMpoly
  obtain ⟨C0, hC0nn, hC0⟩ := quadRepError_le_of_bounds (A := A) (d0 := d0) (C := C) (t := t)
    hA0 hd0pos hCnonneg
  have hev : ∀ᶠ n : ℕ in atTop,
      quadRepError n (empiricalScale n) (d n) (CB n) (M2 n) (M4 n) (M6 n) t ≤
        C0 * (2 ^ 54 * (((n + 1 : ℕ) : ℝ)) ^ (-(49 / 125 : ℝ))) := by
    filter_upwards [hde, hCBe, hMnn, hm, hAe] with n hdn hCBn hMn hmn hA
    obtain ⟨hm1, hmN⟩ := hmn
    obtain ⟨hM2nn, hM4nn, hM6nn⟩ := hMn
    obtain ⟨hM2p, hM4p, hM6p⟩ := hA
    have hm0 : (0 : ℝ) ≤ (m n : ℝ) := le_trans zero_le_one hm1
    have hbound := hC0 n (d n) (CB n) (M2 n) (M4 n) (M6 n) (m n : ℝ)
      hm0 hm1 hdn hCBn.1 hCBn.2 hM2nn hM4nn hM6nn hM2p hM4p hM6p
    have hscale := empiricalScale_mul_pow54_le n (m := (m n : ℝ)) hm0 hmN
    calc quadRepError n (empiricalScale n) (d n) (CB n) (M2 n) (M4 n) (M6 n) t
        ≤ C0 * (empiricalScale n * (m n : ℝ) ^ 54) := hbound
      _ ≤ C0 * (2 ^ 54 * (((n + 1 : ℕ) : ℝ)) ^ (-(49 / 125 : ℝ))) := by
          exact mul_le_mul_of_nonneg_left hscale hC0nn
  have hnonneg : ∀ᶠ n : ℕ in atTop,
      0 ≤ quadRepError n (empiricalScale n) (d n) (CB n) (M2 n) (M4 n) (M6 n) t := by
    filter_upwards [hde, hCBe, hMnn] with n hdn hCBn hMn
    exact quadRepError_nonneg n (empiricalScale_nonneg n) (lt_of_lt_of_le hd0pos hdn)
      hCBn.1 hMn.1 hMn.2.1 hMn.2.2
  have hpow_tend : Tendsto
      (fun n : ℕ => (((n + 1 : ℕ) : ℝ)) ^ (-(49 / 125 : ℝ))) atTop (𝓝 0) := by
    have hbase : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 49 / 125)).comp hbase
  have hlim : Tendsto (fun n : ℕ =>
      C0 * (2 ^ 54 * (((n + 1 : ℕ) : ℝ)) ^ (-(49 / 125 : ℝ)))) atTop (𝓝 0) := by
    have := hpow_tend.const_mul (C0 * 2 ^ 54)
    simpa [mul_assoc] using this
  exact squeeze_zero' hnonneg hev hlim

end

end RieszChaos.PathLossMixture
