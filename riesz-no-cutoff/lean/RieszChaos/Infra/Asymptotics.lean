module

public import Mathlib.Analysis.Asymptotics.Basic
public import Mathlib.Analysis.Asymptotics.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Explicit asymptotics and exact scale data

This module fixes the conventions used throughout the formalisation for
estimates as the particle number `N → atTop`, following
`Coulomb-subcritical-rev1.tex` TeX 358–364 and 947–955.

* `LessSim A B` is the paper's `A ≲ B` at fixed parameters (TeX 358–364):
  an explicit nonnegative constant `C` with `‖A N‖ ≤ C ‖B N‖` eventually.
  The constant may depend on the fixed parameters of the ambient statement
  (power, time interval, profile bounds, smooth cut-offs) but not on `N`;
  subscripted dependencies in the paper are represented by quantifying the
  subscript parameter first.  The powers in the quantitative estimates are
  always printed explicitly as arguments of `lengthScale` or `StarBound`.
* `IsLittlePower A B` is the paper's `A ≪ B` (TeX 949): there is a fixed
  `c > 0` with `A N / B N = O(N^{-c})`.
* `StarBound A B` is the paper's `A ≲_* B` or `A = O_*(B)` (TeX 949–951):
  for every fixed `η > 0` there are an explicit `C_η ≥ 0` and an eventual
  bound `‖A N‖ ≤ C_η N^η ‖B N‖`.
* `lengthScale p N = N^{-p}` is the length scale whose exponent is `p`
  (TeX 951–953).

The second part records without decimal approximation the exact rational
constants of the paper (`coulombOmega = 19/400`, `maxSubcriticalAlpha =
1927/1000`, `subcriticalD = 73/1000`), the irrational threshold
`shortProofThreshold = 9 - √51`, and exact rational rows of `eq:scales`
(TeX 956–962) and `eq:midtable` (TeX 975–982).  In particular
`scalesRowCoulomb.h = 2 * coulombOmega` (TeX 953–960) and the associated
`H = h^{-1/2} = N^ω` identity are proved.

Main declarations: `lengthScale`, `LessSim`, `IsLittlePower`, `StarBound`,
`coulombOmega`, `maxSubcriticalAlpha`, `shortProofThreshold`,
`subcriticalD`, `ScalesRow`, `MidtableRow`.
-/

@[expose] public section

open Filter Asymptotics

namespace RieszChaos

/-! ## Length scales and asymptotic relations -/

/-- The length `N^{-p}` whose exponent is `p` (TeX 951–953: entries are
exponents `p` of lengths `N^{-p}`; `h = N^{-x}` and `R_* = N^{-z_*}`). -/
noncomputable def lengthScale (p : ℝ) (N : ℕ) : ℝ := (N : ℝ) ^ (-p)

/-- `LessSim A B` is the paper's `A ≲ B` at fixed parameters (TeX 358–364):
there is an explicit constant `C ≥ 0` with `‖A N‖ ≤ C ‖B N‖` eventually.
The constant is allowed to depend on the fixed parameters of the ambient
statement (the power, time interval, profile bounds and smooth cut-offs)
but not on `N`; dependencies indicated by subscripts in the paper are
represented by quantifying the subscript parameter before `LessSim`. -/
def LessSim (A B : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, ‖A N‖ ≤ C * ‖B N‖

/-- `IsLittlePower A B` is the paper's `A ≪ B` (TeX 949): there exists a
fixed exponent `c > 0` such that `A N / B N = O(N^{-c})` as `N → ∞`; here
`N^{-c}` is `lengthScale c N = (N : ℝ) ^ (-c)`. -/
def IsLittlePower (A B : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ (A / B) =O[atTop] lengthScale c

/-- `StarBound A B` is the paper's `A ≲_* B` or `A = O_*(B)` (TeX 949–951):
for every fixed `η > 0`, there are an explicit constant `C_η ≥ 0` and an
eventual bound `‖A N‖ ≤ C_η N^η ‖B N‖`. -/
def StarBound (A B : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ N : ℕ in atTop, ‖A N‖ ≤ C * (N : ℝ) ^ η * ‖B N‖

/-- Unfolding of `IsLittlePower`: `A / B = O(N^{-c})` for some `c > 0`
(TeX 949). -/
theorem isLittlePower_iff_bigO (A B : ℕ → ℝ) :
    IsLittlePower A B ↔ ∃ c : ℝ, 0 < c ∧
      (A / B) =O[atTop] fun N : ℕ => (N : ℝ) ^ (-c) := Iff.rfl

/-- `lengthScale p N` is positive for `N ≥ 1` (TeX 951–953). -/
theorem lengthScale_pos (p : ℝ) {N : ℕ} (hN : 1 ≤ N) : 0 < lengthScale p N := by
  unfold lengthScale
  exact Real.rpow_pos_of_pos (by exact_mod_cast hN) (-p)

/-- `lengthScale p N` is nonnegative for `N ≥ 1` (TeX 951–953). -/
theorem lengthScale_nonneg (p : ℝ) {N : ℕ} (hN : 1 ≤ N) : 0 ≤ lengthScale p N :=
  (lengthScale_pos p hN).le

/-- Multiplication of length scales: `N^{-p} N^{-q} = N^{-(p+q)}` for
`N ≥ 1` (TeX 951–953). -/
theorem lengthScale_mul (p q : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    lengthScale p N * lengthScale q N = lengthScale (p + q) N := by
  unfold lengthScale
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← Real.rpow_add hN0]
  congr 1
  ring

/-- Division of length scales: `N^{-p} / N^{-q} = N^{-(p-q)}` for `N ≥ 1`
(TeX 951–953). -/
theorem lengthScale_div (p q : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    lengthScale p N / lengthScale q N = lengthScale (p - q) N := by
  unfold lengthScale
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← Real.rpow_sub hN0 (-p) (-q)]
  congr 1
  ring

/-- `LessSim` is `IsBigO` with an explicit nonnegative constant
(TeX 358–364). -/
theorem lessSim_iff_isBigO (A B : ℕ → ℝ) : LessSim A B ↔ A =O[atTop] B := by
  constructor
  · rintro ⟨C, _, hC⟩
    exact IsBigO.of_bound C hC
  · intro h
    rcases isBigO_iff.1 h with ⟨C, hC⟩
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    filter_upwards [hC] with N hN
    exact hN.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))

/-- `LessSim` is reflexive (TeX 358–364). -/
theorem LessSim.refl (A : ℕ → ℝ) : LessSim A A := by
  refine ⟨1, zero_le_one, ?_⟩
  filter_upwards with N
  simp

/-- `LessSim` is transitive (TeX 358–364). -/
theorem LessSim.trans {A B C : ℕ → ℝ} (hAB : LessSim A B) (hBC : LessSim B C) :
    LessSim A C := by
  rcases hAB with ⟨C₁, hC₁, h₁⟩
  rcases hBC with ⟨C₂, hC₂, h₂⟩
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, ?_⟩
  filter_upwards [h₁, h₂] with N h1 h2
  calc
    ‖A N‖ ≤ C₁ * ‖B N‖ := h1
    _ ≤ C₁ * (C₂ * ‖C N‖) := mul_le_mul_of_nonneg_left h2 hC₁
    _ = C₁ * C₂ * ‖C N‖ := by ring

/-- `LessSim` is preserved by multiplication by a fixed constant
(TeX 358–364). -/
theorem LessSim.const_mul {A B : ℕ → ℝ} (h : LessSim A B) (k : ℝ) :
    LessSim (fun N => k * A N) B := by
  rcases h with ⟨C, hC, hBC⟩
  refine ⟨|k| * C, mul_nonneg (abs_nonneg k) hC, ?_⟩
  filter_upwards [hBC] with N hN
  calc
    ‖k * A N‖ = ‖k‖ * ‖A N‖ := norm_mul _ _
    _ = |k| * ‖A N‖ := by rw [Real.norm_eq_abs]
    _ ≤ |k| * (C * ‖B N‖) := mul_le_mul_of_nonneg_left hN (abs_nonneg k)
    _ = |k| * C * ‖B N‖ := by ring

/-- `LessSim` implies `StarBound` (TeX 949–951): a fixed-constant bound is
an `O_*` bound. -/
theorem LessSim.starBound {A B : ℕ → ℝ} (h : LessSim A B) : StarBound A B := by
  rcases h with ⟨C, hC, hBC⟩
  intro η hη
  refine ⟨C, hC, ?_⟩
  filter_upwards [hBC, eventually_ge_atTop 1] with N hN hN1
  have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hpow : 1 ≤ (N : ℝ) ^ η := Real.one_le_rpow hNge1 hη.le
  calc
    ‖A N‖ ≤ C * ‖B N‖ := hN
    _ = C * 1 * ‖B N‖ := by ring
    _ ≤ C * (N : ℝ) ^ η * ‖B N‖ := by
      have hCpow : C * 1 ≤ C * (N : ℝ) ^ η := mul_le_mul_of_nonneg_left hpow hC
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hCpow (norm_nonneg (B N))

/-- The zero sequence is `≪ B` (TeX 949; the ratio is identically zero). -/
theorem isLittlePower_zero (B : ℕ → ℝ) : IsLittlePower (fun _ => 0) B := by
  refine ⟨1, zero_lt_one, ?_⟩
  refine IsBigO.of_bound 0 ?_
  filter_upwards with N
  simp

/-- A sequence that is eventually zero is `≪ B` (TeX 949). -/
theorem isLittlePower_of_eventually_zero {A B : ℕ → ℝ}
    (hA : ∀ᶠ N in atTop, A N = 0) : IsLittlePower A B := by
  refine ⟨1, zero_lt_one, ?_⟩
  refine IsBigO.of_bound 0 ?_
  filter_upwards [hA] with N hN
  simp [hN]

/-- Monotonicity of `IsLittlePower` in the numerator (TeX 949). -/
theorem IsLittlePower.mono {A A' B : ℕ → ℝ} (h : IsLittlePower A B)
    (hA : ∀ᶠ N in atTop, ‖A' N‖ ≤ ‖A N‖) : IsLittlePower A' B := by
  rcases h with ⟨c, hc, hO⟩
  rcases isBigO_iff.1 hO with ⟨C, hC⟩
  refine ⟨c, hc, ?_⟩
  refine IsBigO.of_bound (max C 0) ?_
  filter_upwards [hC, hA] with N hN hAN
  have hdiv : ‖A' N / B N‖ ≤ ‖A N / B N‖ := by
    by_cases hB : B N = 0
    · simp [hB]
    · rw [norm_div, norm_div]
      exact div_le_div_of_nonneg_right hAN (norm_nonneg _)
  calc
    ‖A' N / B N‖ ≤ ‖A N / B N‖ := hdiv
    _ ≤ C * ‖lengthScale c N‖ := hN
    _ ≤ max C 0 * ‖lengthScale c N‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)

/-- Replacement of the numerator by an eventually equal sequence preserves
`IsLittlePower` (TeX 949). -/
theorem IsLittlePower.congr {A A' B : ℕ → ℝ} (h : IsLittlePower A B)
    (hAA' : A =ᶠ[atTop] A') : IsLittlePower A' B := by
  refine h.mono ?_
  filter_upwards [hAA'] with N hN
  rw [hN]

/-- Multiplication by a fixed constant preserves `IsLittlePower`
(TeX 949). -/
theorem IsLittlePower.const_mul {A B : ℕ → ℝ} (h : IsLittlePower A B) (k : ℝ) :
    IsLittlePower (fun N => k * A N) B := by
  rcases h with ⟨c, hc, hO⟩
  refine ⟨c, hc, ?_⟩
  have hEq : ((fun N => k * A N) / B) =ᶠ[atTop] fun N => k * ((A / B) N) := by
    filter_upwards with N
    change (k * A N) / B N = k * (A N / B N)
    rw [mul_div_assoc]
  exact hEq.trans_isBigO (hO.const_mul_left k)

/-- Transitivity of `IsLittlePower` (TeX 949), with eventual nonzero
denominators (needed because Lean's division is total). -/
theorem IsLittlePower.trans {A B C : ℕ → ℝ} (hAB : IsLittlePower A B)
    (hBC : IsLittlePower B C) (hB : ∀ᶠ N in atTop, B N ≠ 0)
    (hC : ∀ᶠ N in atTop, C N ≠ 0) : IsLittlePower A C := by
  rcases hAB with ⟨c₁, hc₁, hO₁⟩
  rcases hBC with ⟨c₂, hc₂, hO₂⟩
  refine ⟨c₁ + c₂, add_pos hc₁ hc₂, ?_⟩
  have hEq : (A / C) =ᶠ[atTop] (A / B) * (B / C) := by
    filter_upwards [hB, hC] with N hBN hCN
    change A N / C N = (A N / B N) * (B N / C N)
    field_simp [hBN, hCN]
  have hPowEq : (fun N : ℕ => lengthScale c₁ N * lengthScale c₂ N) =ᶠ[atTop]
      lengthScale (c₁ + c₂) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact lengthScale_mul c₁ c₂ hN
  have hProd : ((A / B) * (B / C)) =O[atTop] lengthScale (c₁ + c₂) :=
    (IsBigO.mul hO₁ hO₂).trans_eventuallyEq hPowEq
  exact hEq.trans_isBigO hProd

/-- If `q < p` then `N^{-p} ≪ N^{-q}` (TeX 949–953). -/
theorem isLittlePower_lengthScale {p q : ℝ} (h : q < p) :
    IsLittlePower (lengthScale p) (lengthScale q) := by
  refine ⟨p - q, sub_pos.2 h, ?_⟩
  have hEq : (lengthScale p / lengthScale q) =ᶠ[atTop] lengthScale (p - q) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact lengthScale_div p q hN
  exact hEq.trans_isBigO (isBigO_refl _ _)

/-- `IsLittlePower` implies `StarBound`: `A ≪ B` gives `A ≲_* B`
(TeX 949–951), provided the denominator is eventually nonzero. -/
theorem IsLittlePower.starBound {A B : ℕ → ℝ} (h : IsLittlePower A B)
    (hB : ∀ᶠ N in atTop, B N ≠ 0) : StarBound A B := by
  rcases h with ⟨c, hc, hO⟩
  intro η hη
  rcases isBigO_iff.1 hO with ⟨C, hC⟩
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [hC, hB, eventually_ge_atTop 1] with N hN hBN hN1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hpow_nonneg : 0 ≤ (N : ℝ) ^ (-c) := Real.rpow_nonneg hN0.le _
  have hpow_le : (N : ℝ) ^ (-c) ≤ (N : ℝ) ^ η :=
    Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)
  have habs : |A N| ≤ C * (N : ℝ) ^ (-c) * |B N| := by
    have hBabs_pos : 0 < |B N| := abs_pos.2 hBN
    have hnorm1 : |A N| / |B N| ≤ C * (N : ℝ) ^ (-c) := by
      have h1 : |A N| / |B N| ≤ C * |lengthScale c N| := by
        simpa [Real.norm_eq_abs, abs_div] using hN
      have h2 : |lengthScale c N| = (N : ℝ) ^ (-c) := by
        rw [lengthScale, abs_of_nonneg hpow_nonneg]
      rwa [h2] at h1
    calc
      |A N| = (|A N| / |B N|) * |B N| := by
        field_simp [ne_of_gt hBabs_pos]
      _ ≤ (C * (N : ℝ) ^ (-c)) * |B N| :=
        mul_le_mul_of_nonneg_right hnorm1 (abs_nonneg _)
      _ = C * (N : ℝ) ^ (-c) * |B N| := by ring
  calc
    ‖A N‖ = |A N| := Real.norm_eq_abs _
    _ ≤ C * (N : ℝ) ^ (-c) * |B N| := habs
    _ ≤ (max C 0) * (N : ℝ) ^ η * |B N| := by
      have hCpow : C * (N : ℝ) ^ (-c) ≤ (max C 0) * (N : ℝ) ^ η := by
        calc
          C * (N : ℝ) ^ (-c) ≤ (max C 0) * (N : ℝ) ^ (-c) :=
            mul_le_mul_of_nonneg_right (le_max_left C 0) hpow_nonneg
          _ ≤ (max C 0) * (N : ℝ) ^ η :=
            mul_le_mul_of_nonneg_left hpow_le (le_max_right C 0)
      exact mul_le_mul_of_nonneg_right hCpow (abs_nonneg _)
    _ = (max C 0) * (N : ℝ) ^ η * ‖B N‖ := by rw [Real.norm_eq_abs]

/-- For nonnegative sequences with an eventually positive denominator,
`LessSim A B` is equivalent to an explicit eventual bound `A N ≤ C B N`
(TeX 358–364; no hidden constants). -/
theorem lessSim_iff_eventually_le {A B : ℕ → ℝ}
    (hA : ∀ᶠ N in atTop, 0 ≤ A N) (hB : ∀ᶠ N in atTop, 0 ≤ B N) :
    LessSim A B ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop, A N ≤ C * B N := by
  constructor
  · rintro ⟨C, hC, hBC⟩
    refine ⟨C, hC, ?_⟩
    filter_upwards [hBC, hA, hB] with N hN hAN hBN
    rw [Real.norm_eq_abs, abs_of_nonneg hAN, Real.norm_eq_abs, abs_of_nonneg hBN] at hN
    exact hN
  · rintro ⟨C, hC, hBC⟩
    refine ⟨C, hC, ?_⟩
    filter_upwards [hBC, hA, hB] with N hN hAN hBN
    rw [Real.norm_eq_abs, abs_of_nonneg hAN, Real.norm_eq_abs, abs_of_nonneg hBN]
    exact hN

/-- `LessSim` is closed under addition of numerators with a common
denominator (TeX 358–364). -/
theorem LessSim.add {A B C : ℕ → ℝ} (hA : LessSim A C) (hB : LessSim B C) :
    LessSim (fun N => A N + B N) C := by
  rcases hA with ⟨C₁, hC₁, h₁⟩
  rcases hB with ⟨C₂, hC₂, h₂⟩
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
  filter_upwards [h₁, h₂] with N hN₁ hN₂
  calc
    ‖A N + B N‖ ≤ ‖A N‖ + ‖B N‖ := norm_add_le _ _
    _ ≤ C₁ * ‖C N‖ + C₂ * ‖C N‖ := add_le_add hN₁ hN₂
    _ = (C₁ + C₂) * ‖C N‖ := by ring

/-- For nonnegative sequences with an eventually positive denominator,
`IsLittlePower A B` is equivalent to an explicit eventual bound
`A N ≤ C N^{-c} B N` with `c > 0` (TeX 949; no hidden constants). -/
theorem isLittlePower_iff_eventually_le {A B : ℕ → ℝ}
    (hA : ∀ᶠ N in atTop, 0 ≤ A N) (hB : ∀ᶠ N in atTop, 0 < B N) :
    IsLittlePower A B ↔
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ N : ℕ in atTop, A N ≤ C * (N : ℝ) ^ (-c) * B N := by
  constructor
  · intro h
    rcases h with ⟨c, hc, hO⟩
    rcases isBigO_iff.1 hO with ⟨C, hC⟩
    refine ⟨c, hc, max C 0, le_max_right _ _, ?_⟩
    filter_upwards [hC, hA, hB, eventually_ge_atTop 1] with N hN hAN hBN hN1
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    have hpow_nonneg : 0 ≤ (N : ℝ) ^ (-c) := Real.rpow_nonneg hN0.le _
    have h1 : |A N / B N| ≤ max C 0 * (N : ℝ) ^ (-c) := by
      have hnorm : |A N / B N| ≤ C * (N : ℝ) ^ (-c) := by
        have h' : |A N| / |B N| ≤ C * |lengthScale c N| := by
          simpa [Real.norm_eq_abs, abs_div] using hN
        have hscale : |lengthScale c N| = (N : ℝ) ^ (-c) := by
          rw [lengthScale, abs_of_nonneg hpow_nonneg]
        rw [hscale] at h'
        rwa [abs_div]
      exact hnorm.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hpow_nonneg)
    have hdiv : |A N / B N| = A N / B N :=
      abs_of_nonneg (div_nonneg hAN hBN.le)
    rw [hdiv] at h1
    calc
      A N = (A N / B N) * B N := by
        rw [div_mul_cancel₀ _ (ne_of_gt hBN)]
      _ ≤ (max C 0 * (N : ℝ) ^ (-c)) * B N :=
        mul_le_mul_of_nonneg_right h1 hBN.le
      _ = max C 0 * (N : ℝ) ^ (-c) * B N := by ring
  · rintro ⟨c, hc, C, hC, hBound⟩
    refine ⟨c, hc, IsBigO.of_bound C ?_⟩
    filter_upwards [hBound, hA, hB, eventually_ge_atTop 1] with N hN hAN hBN hN1
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    have hdiv_nonneg : 0 ≤ A N / B N := div_nonneg hAN hBN.le
    have hle : A N / B N ≤ C * (N : ℝ) ^ (-c) := by
      rw [div_le_iff₀ hBN]
      exact hN
    have hnorm : ‖A N / B N‖ = A N / B N := by
      rw [Real.norm_eq_abs, abs_of_nonneg hdiv_nonneg]
    have hnormScale : ‖lengthScale c N‖ = (N : ℝ) ^ (-c) := by
      rw [lengthScale, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hN0.le _)]
    change ‖A N / B N‖ ≤ C * ‖lengthScale c N‖
    rw [hnorm, hnormScale]
    exact hle

/-- For nonnegative sequences, `StarBound A B` is equivalent to the paper's
pointwise eventual form `A N ≤ C_η N^η B N` (TeX 949–951). -/
theorem starBound_iff_eventually_le {A B : ℕ → ℝ}
    (hA : ∀ᶠ N in atTop, 0 ≤ A N) (hB : ∀ᶠ N in atTop, 0 ≤ B N) :
    StarBound A B ↔ ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ N : ℕ in atTop, A N ≤ C * (N : ℝ) ^ η * B N := by
  constructor
  · intro h η hη
    rcases h η hη with ⟨C, hC, hBC⟩
    refine ⟨C, hC, ?_⟩
    filter_upwards [hBC, hA, hB] with N hN hAN hBN
    rw [Real.norm_eq_abs, abs_of_nonneg hAN, Real.norm_eq_abs, abs_of_nonneg hBN] at hN
    exact hN
  · intro h η hη
    rcases h η hη with ⟨C, hC, hBC⟩
    refine ⟨C, hC, ?_⟩
    filter_upwards [hBC, hA, hB] with N hN hAN hBN
    rw [Real.norm_eq_abs, abs_of_nonneg hAN, Real.norm_eq_abs, abs_of_nonneg hBN]
    exact hN

/-- `StarBound` is reflexive (TeX 949–951). -/
theorem StarBound.refl (A : ℕ → ℝ) : StarBound A A := by
  intro η hη
  refine ⟨1, zero_le_one, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN1
  have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hpow : 1 ≤ (N : ℝ) ^ η := Real.one_le_rpow hNge1 hη.le
  calc
    ‖A N‖ = 1 * ‖A N‖ := by ring
    _ ≤ (N : ℝ) ^ η * ‖A N‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ = 1 * (N : ℝ) ^ η * ‖A N‖ := by ring

/-- Monotonicity of `StarBound` in the left sequence (TeX 949–951). -/
theorem StarBound.mono {A A' B : ℕ → ℝ} (h : StarBound A B)
    (hA : ∀ᶠ N in atTop, ‖A' N‖ ≤ ‖A N‖) : StarBound A' B := by
  intro η hη
  rcases h η hη with ⟨C, hC, hBC⟩
  refine ⟨C, hC, ?_⟩
  filter_upwards [hBC, hA] with N hN hAN
  exact hAN.trans hN

/-- Transitivity of `StarBound` (TeX 949–951), with exponents `η/2 + η/2`. -/
theorem StarBound.trans {A B C : ℕ → ℝ} (hAB : StarBound A B)
    (hBC : StarBound B C) : StarBound A C := by
  intro η hη
  have hη2 : 0 < η / 2 := half_pos hη
  rcases hAB (η / 2) hη2 with ⟨C₁, hC₁, h₁⟩
  rcases hBC (η / 2) hη2 with ⟨C₂, hC₂, h₂⟩
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, ?_⟩
  filter_upwards [h₁, h₂, eventually_ge_atTop 1] with N hN₁ hN₂ hN1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hpow_nonneg : 0 ≤ (N : ℝ) ^ (η / 2) := Real.rpow_nonneg hN0.le _
  have hpow_mul : (N : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2) = (N : ℝ) ^ η := by
    rw [← Real.rpow_add hN0]
    congr 1
    ring
  calc
    ‖A N‖ ≤ C₁ * (N : ℝ) ^ (η / 2) * ‖B N‖ := hN₁
    _ ≤ C₁ * (N : ℝ) ^ (η / 2) * (C₂ * (N : ℝ) ^ (η / 2) * ‖C N‖) :=
      mul_le_mul_of_nonneg_left hN₂ (mul_nonneg hC₁ hpow_nonneg)
    _ = C₁ * C₂ * ((N : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2)) * ‖C N‖ := by ring
    _ = C₁ * C₂ * (N : ℝ) ^ η * ‖C N‖ := by rw [hpow_mul]

/-- `StarBound` is closed under addition of numerators with a common
denominator (TeX 949–951). -/
theorem StarBound.add {A B C : ℕ → ℝ} (hA : StarBound A C) (hB : StarBound B C) :
    StarBound (fun N => A N + B N) C := by
  intro η hη
  rcases hA η hη with ⟨C₁, hC₁, h₁⟩
  rcases hB η hη with ⟨C₂, hC₂, h₂⟩
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
  filter_upwards [h₁, h₂] with N hN₁ hN₂
  calc
    ‖A N + B N‖ ≤ ‖A N‖ + ‖B N‖ := norm_add_le _ _
    _ ≤ C₁ * (N : ℝ) ^ η * ‖C N‖ + C₂ * (N : ℝ) ^ η * ‖C N‖ := add_le_add hN₁ hN₂
    _ = (C₁ + C₂) * (N : ℝ) ^ η * ‖C N‖ := by ring

/-- Multiplication by a fixed constant preserves `StarBound`
(TeX 949–951). -/
theorem StarBound.const_mul {A B : ℕ → ℝ} (h : StarBound A B) (k : ℝ) :
    StarBound (fun N => k * A N) B := by
  intro η hη
  rcases h η hη with ⟨C, hC, hBC⟩
  refine ⟨|k| * C, mul_nonneg (abs_nonneg k) hC, ?_⟩
  filter_upwards [hBC] with N hN
  have hk : ‖k‖ = |k| := Real.norm_eq_abs k
  calc
    ‖k * A N‖ = ‖k‖ * ‖A N‖ := norm_mul _ _
    _ = |k| * ‖A N‖ := by rw [hk]
    _ ≤ |k| * (C * (N : ℝ) ^ η * ‖B N‖) :=
      mul_le_mul_of_nonneg_left hN (abs_nonneg k)
    _ = |k| * C * (N : ℝ) ^ η * ‖B N‖ := by ring

/-- Product of `StarBound` bounds (TeX 949–951). -/
theorem StarBound.mul {A A' B B' : ℕ → ℝ}
    (hA : StarBound A A') (hB : StarBound B B') :
    StarBound (fun N => A N * B N) (fun N => A' N * B' N) := by
  intro η hη
  have hη2 : 0 < η / 2 := half_pos hη
  rcases hA (η / 2) hη2 with ⟨C₁, hC₁, h₁⟩
  rcases hB (η / 2) hη2 with ⟨C₂, hC₂, h₂⟩
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, ?_⟩
  filter_upwards [h₁, h₂, eventually_ge_atTop 1] with N hN₁ hN₂ hN1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hpow_mul : (N : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2) = (N : ℝ) ^ η := by
    rw [← Real.rpow_add hN0]
    congr 1
    ring
  have hA'nonneg : 0 ≤ C₁ * (N : ℝ) ^ (η / 2) * ‖A' N‖ :=
    mul_nonneg (mul_nonneg hC₁ (Real.rpow_nonneg hN0.le _)) (norm_nonneg _)
  calc
    ‖A N * B N‖ = ‖A N‖ * ‖B N‖ := norm_mul _ _
    _ ≤ (C₁ * (N : ℝ) ^ (η / 2) * ‖A' N‖) * ‖B N‖ :=
      mul_le_mul_of_nonneg_right hN₁ (norm_nonneg _)
    _ ≤ (C₁ * (N : ℝ) ^ (η / 2) * ‖A' N‖) *
          (C₂ * (N : ℝ) ^ (η / 2) * ‖B' N‖) :=
      mul_le_mul_of_nonneg_left hN₂ hA'nonneg
    _ = C₁ * C₂ * ((N : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2)) * (‖A' N‖ * ‖B' N‖) := by ring
    _ = C₁ * C₂ * (N : ℝ) ^ η * ‖A' N * B' N‖ := by
      rw [hpow_mul, norm_mul]

/-- Sum of two `≪` relations with the same denominator is `≪` (TeX 949). -/
theorem IsLittlePower.add {A B C : ℕ → ℝ} (hA : IsLittlePower A C)
    (hB : IsLittlePower B C) (hC : ∀ᶠ N in atTop, C N ≠ 0) :
    IsLittlePower (fun N => A N + B N) C := by
  rcases hA with ⟨c₁, hc₁, hO₁⟩
  rcases hB with ⟨c₂, hc₂, hO₂⟩
  let c : ℝ := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  refine ⟨c, hc, ?_⟩
  have hEq : ((fun N => A N + B N) / C) =ᶠ[atTop] fun N => (A / C) N + (B / C) N := by
    filter_upwards [hC] with N hCN
    change (A N + B N) / C N = A N / C N + B N / C N
    field_simp [hCN]
  have hscale₁ : lengthScale c₁ =O[atTop] lengthScale c := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hle : lengthScale c₁ N ≤ lengthScale c N := by
      unfold lengthScale
      exact Real.rpow_le_rpow_of_exponent_le hNge1 (neg_le_neg (min_le_left c₁ c₂))
    have h1 : ‖lengthScale c₁ N‖ = lengthScale c₁ N := by
      rw [Real.norm_eq_abs, lengthScale, abs_of_nonneg (Real.rpow_nonneg hN0.le _)]
    have h2 : ‖lengthScale c N‖ = lengthScale c N := by
      rw [Real.norm_eq_abs, lengthScale, abs_of_nonneg (Real.rpow_nonneg hN0.le _)]
    rw [h1, h2]
    simpa using hle
  have hscale₂ : lengthScale c₂ =O[atTop] lengthScale c := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with N hN1
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hle : lengthScale c₂ N ≤ lengthScale c N := by
      unfold lengthScale
      exact Real.rpow_le_rpow_of_exponent_le hNge1 (neg_le_neg (min_le_right c₁ c₂))
    have h1 : ‖lengthScale c₂ N‖ = lengthScale c₂ N := by
      rw [Real.norm_eq_abs, lengthScale, abs_of_nonneg (Real.rpow_nonneg hN0.le _)]
    have h2 : ‖lengthScale c N‖ = lengthScale c N := by
      rw [Real.norm_eq_abs, lengthScale, abs_of_nonneg (Real.rpow_nonneg hN0.le _)]
    rw [h1, h2]
    simpa using hle
  exact hEq.trans_isBigO (IsBigO.add (hO₁.trans hscale₁) (hO₂.trans hscale₂))

/-! ## Exact constants -/

/-- The Coulomb exponent `ω = 19/400` of `theo:overlap` (TeX 227; also
TeX 953–955). -/
noncomputable def coulombOmega : ℝ := 19 / 400

/-- The maximal subcritical power `α = 1927/1000` of `theo:main`
(TeX 141, 2053). -/
noncomputable def maxSubcriticalAlpha : ℝ := 1927 / 1000

/-- The subcritical exponent `d = 73/1000` (TeX 948). -/
noncomputable def subcriticalD : ℝ := 73 / 1000

/-- The short-proof threshold `9 - √51` (TeX 142, 896, 915). -/
noncomputable def shortProofThreshold : ℝ := 9 - Real.sqrt 51

/-- `coulombOmega` is exactly the rational number `19/400` (TeX 227). -/
theorem coulombOmega_eq_rat : coulombOmega = ((19 : ℚ) / 400 : ℝ) := by
  norm_num [coulombOmega]

/-- `coulombOmega` as a real fraction `19/400` (TeX 227). -/
theorem coulombOmega_eq : coulombOmega = (19 : ℝ) / 400 := by
  norm_num [coulombOmega]

/-- `0 < coulombOmega` (TeX 227). -/
theorem coulombOmega_pos : 0 < coulombOmega := by
  rw [coulombOmega_eq]
  norm_num

/-- `maxSubcriticalAlpha` is `1927/1000` (TeX 141). -/
theorem maxSubcriticalAlpha_eq : maxSubcriticalAlpha = (1927 : ℝ) / 1000 := by
  norm_num [maxSubcriticalAlpha]

/-- `subcriticalD` is `73/1000` (TeX 948). -/
theorem subcriticalD_eq : subcriticalD = (73 : ℝ) / 1000 := by
  norm_num [subcriticalD]

/-- `maxSubcriticalAlpha` is exactly the rational `1927/1000` (TeX 141). -/
theorem maxSubcriticalAlpha_eq_rat :
    maxSubcriticalAlpha = ((1927 : ℚ) / 1000 : ℝ) := by
  norm_num [maxSubcriticalAlpha]

/-- `subcriticalD` is exactly the rational `73/1000` (TeX 948). -/
theorem subcriticalD_eq_rat : subcriticalD = ((73 : ℚ) / 1000 : ℝ) := by
  norm_num [subcriticalD]

/-- `maxSubcriticalAlpha = 2 - subcriticalD`, i.e. `1927/1000 = 2 - 73/1000`
(TeX 141, 948). -/
theorem maxSubcriticalAlpha_eq_two_sub_subcriticalD :
    maxSubcriticalAlpha = 2 - subcriticalD := by
  norm_num [maxSubcriticalAlpha, subcriticalD]

/-- `subcriticalD < 1/2` (TeX 831, 948). -/
theorem subcriticalD_lt_one_half : subcriticalD < 1 / 2 := by
  norm_num [subcriticalD]

/-- `shortProofThreshold` is `9 - √51` (TeX 142, 896). -/
theorem shortProofThreshold_eq : shortProofThreshold = 9 - Real.sqrt 51 := rfl

/-- The short-proof condition `2 - α > √51 - 7` (TeX 915–916) is
equivalent to `α < 9 - √51 = shortProofThreshold`. -/
theorem two_sub_alpha_gt_sqrt51_sub_seven_iff (α : ℝ) :
    2 - α > Real.sqrt 51 - 7 ↔ α < shortProofThreshold := by
  unfold shortProofThreshold
  constructor <;> intro h <;> linarith

/-! ## Exact tables `eq:scales` and `eq:midtable` -/

/-- A row of `eq:scales` (TeX 956–962).  Each field is the exact rational
exponent `p` of the length `N^{-p}` in the corresponding column. -/
structure ScalesRow where
  /-- Exponent `d` (TeX 948, 958). -/
  d : ℚ
  /-- Exponent `x` of `h = N^{-x}` (TeX 952–953, 958). -/
  h : ℚ
  /-- Exponent `z_*` of `R_* = N^{-z_*}` (TeX 952–953, 958). -/
  Rstar : ℚ
  /-- Exponent of the length `b` (TeX 958). -/
  b : ℚ
  /-- Exponent of the length `b'` (TeX 958). -/
  bPrime : ℚ
  /-- Exponent of the length `m` (TeX 958). -/
  m : ℚ
  /-- Exponent of the length `a` (TeX 958). -/
  a : ℚ
  /-- Exponent of the length `w` (TeX 958). -/
  w : ℚ

/-- First row of `eq:scales`, `d = 73/1000` (TeX 959). -/
def scalesRowSubcritical : ScalesRow where
  d := 73 / 1000
  h := 812 / 10000
  Rstar := 5612 / 10000
  b := 5270 / 10000
  bPrime := 5919 / 10000
  m := 2164 / 10000
  a := 94 / 100
  w := 112 / 1000

/-- The subcritical row of `eq:scales` has `d = 73/1000 = subcriticalD`
(TeX 948, 959). -/
theorem scalesRowSubcritical_d_eq_subcriticalD :
    (scalesRowSubcritical.d : ℝ) = subcriticalD := by
  norm_num [scalesRowSubcritical, subcriticalD]

/-- Second (Coulomb) row of `eq:scales`, `d = 0` (TeX 960). -/
def scalesRowCoulomb : ScalesRow where
  d := 0
  h := 950 / 10000
  Rstar := 5457 / 10000
  b := 5206 / 10000
  bPrime := 5734 / 10000
  m := 2303 / 10000
  a := 961 / 1000
  w := 112 / 1000

/-- The `d` exponent in the Coulomb row of `eq:scales` is `d = 0`
(TeX 948, 960). -/
theorem scalesRowCoulomb_d_eq_zero : scalesRowCoulomb.d = 0 := rfl

/-- The `h` exponent in the Coulomb row of `eq:scales` is the exact
rational `2 * (19/400) = 19/200` (TeX 227, 953–960). -/
theorem scalesRowCoulomb_h_eq_two_coulombOmegaRat :
    scalesRowCoulomb.h = 2 * ((19 : ℚ) / 400) := by
  norm_num [scalesRowCoulomb]

/-- The `h` exponent in the Coulomb row of `eq:scales` equals
`2 * coulombOmega` as a real identity (TeX 227, 953–960). -/
theorem scalesRowCoulomb_h_eq_two_coulombOmega :
    (scalesRowCoulomb.h : ℝ) = 2 * coulombOmega := by
  norm_num [scalesRowCoulomb, coulombOmega]

/-- In the Coulomb row `h = N^{-x}` with `x = 2ω`, so
`H := h^{-1/2} = N^ω` for `N ≥ 1` (TeX 952–954). -/
theorem coulomb_H_exponent (N : ℕ) (hN : 1 ≤ N) :
    (lengthScale (2 * coulombOmega) N) ^ (-(1 / 2 : ℝ)) = (N : ℝ) ^ coulombOmega := by
  unfold lengthScale
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← Real.rpow_mul hN0.le]
  congr 1
  rw [coulombOmega_eq]
  ring

/-- The same identity read from the Coulomb row of `eq:scales`:
`H := h^{-1/2} = N^ω` (TeX 953–954, 960). -/
theorem coulomb_H_exponent_of_table (N : ℕ) (hN : 1 ≤ N) :
    (lengthScale (scalesRowCoulomb.h : ℝ) N) ^ (-(1 / 2 : ℝ)) =
      (N : ℝ) ^ coulombOmega := by
  rw [scalesRowCoulomb_h_eq_two_coulombOmega]
  exact coulomb_H_exponent N hN

/-- The `z` entry of a row of `eq:midtable` (TeX 975–982): either a point
value or a closed interval, as printed. -/
inductive MidtableZ where
  /-- A point value `z` (TeX 978–979). -/
  | point (z : ℚ)
  /-- A closed interval `[lo, hi]` (TeX 980). -/
  | interval (lo hi : ℚ)

/-- A row of `eq:midtable` (TeX 975–982), with exact rational entries. -/
structure MidtableRow where
  /-- Exponent `d` (TeX 977–980). -/
  d : ℚ
  /-- Entry in the `z` column (TeX 977–980). -/
  z : MidtableZ
  /-- Entry `c` (TeX 977–980). -/
  c : ℚ
  /-- Entry `B` (TeX 977–980). -/
  B : ℚ
  /-- Entry `L` (TeX 977–980). -/
  L : ℚ
  /-- Entry `e` (TeX 977–980). -/
  e : ℚ
  /-- Entry `ν` (TeX 977–980). -/
  nu : ℚ

/-- First row of `eq:midtable`: `d = 73/1000`, `z = 17/100` (TeX 978). -/
def midtableRowSubcriticalLow : MidtableRow where
  d := 73 / 1000
  z := MidtableZ.point (17 / 100)
  c := 88 / 100
  B := 75 / 100
  L := 65 / 100
  e := 605 / 1000
  nu := 16 / 100

/-- The first subcritical row of `eq:midtable` also has
`d = 73/1000 = subcriticalD` (TeX 948, 978). -/
theorem midtableRowSubcriticalLow_d_eq_subcriticalD :
    (midtableRowSubcriticalLow.d : ℝ) = subcriticalD := by
  norm_num [midtableRowSubcriticalLow, subcriticalD]

/-- Second row of `eq:midtable`: `d = 73/1000`, `z = 5612/10000` (TeX 979). -/
def midtableRowSubcriticalRstar : MidtableRow where
  d := 73 / 1000
  z := MidtableZ.point (5612 / 10000)
  c := 7432 / 10000
  B := 2361 / 10000
  L := 2353 / 10000
  e := 5988 / 10000
  nu := 1814 / 10000

/-- The second subcritical row of `eq:midtable` also has
`d = 73/1000 = subcriticalD` (TeX 948, 979). -/
theorem midtableRowSubcriticalRstar_d_eq_subcriticalD :
    (midtableRowSubcriticalRstar.d : ℝ) = subcriticalD := by
  norm_num [midtableRowSubcriticalRstar, subcriticalD]

/-- Third (Coulomb) row of `eq:midtable`: `d = 0`, `z ∈ [95/1000, 5457/10000]`
(TeX 980). -/
def midtableRowCoulomb : MidtableRow where
  d := 0
  z := MidtableZ.interval (95 / 1000) (5457 / 10000)
  c := 7635 / 10000
  B := 2868 / 10000
  L := 2858 / 10000
  e := 5712 / 10000
  nu := 159 / 1000


/-- The Coulomb row of `eq:midtable` has `d = 0` (TeX 948, 980). -/
theorem midtableRowCoulomb_d_eq_zero : midtableRowCoulomb.d = 0 := rfl

end RieszChaos
