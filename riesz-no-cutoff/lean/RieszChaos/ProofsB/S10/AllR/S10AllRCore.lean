module

public import RieszChaos.ProofsB.S10.AllR.S10AllRCoreCore

public import RieszChaos.ProofsB.S10.S10Rows
public import RieszChaos.ProofsB.S9.MicJDefs
public import RieszChaos.ProofsB.S9.MicJExpect
public import RieszChaos.ProofsB.S3.GoodAux
public import RieszChaos.ProofsB.S4.S4Scales
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# S10: core definitions and deterministic estimates for `all_r_mean`

Definitions of the mean rows used by `all_r_mean_field`, the explicit
exponent bounds for the deterministic row sums, the row-sum bounds from
`J^l ≤ 65 H^l`, monotonicity and pointwise estimates of the mean rows, and
the scalar smallness predicate `allRScalarSmall` with its eventual
validity.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.S10

open RieszChaos

lemma allRPowMean_le_bad {α T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ) (row : ScalesRow)
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N} {r n : ℕ}
    {Z : Config N} {K : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n) (hr2 : 2 ≤ r) (hrn : r ≤ n - 2)
    (hK : 0 ≤ K)
    (hrow0 : ∀ k ∈ predictionIndexSet i j,
      predictionRowSum (predictionJMatrix row N (signB row N) flow.Φ s Z)
        (predictionIndexSet i j) k ≤
        K * (signH row N) ^ 2 * (1 + (signB row N) ^ (-3 + (row.d : ℝ))))
    (hrow1 : ∀ k ∈ predictionIndexSet i j,
      predictionRowSum (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
        (predictionIndexSet i j) k ≤
        K * (signH row N) ^ 2 * (1 + (signBPrime row N) ^ (-3 + (row.d : ℝ)))) :
    allRPowMean α χ row N flow s i j r Z ≤
      ((1 + 4 * K) ^ (n - 1) * (N : ℝ) ^ (allRBadExp row * ((n - 1 : ℕ) : ℝ))) *
        allRWbMean α χ row N flow s i j Z := by
  let I := predictionIndexSet i j
  let J0 : Fin N → Fin N → ℝ := predictionJMatrix row N (signB row N) flow.Φ s Z
  let J1 : Fin N → Fin N → ℝ := predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  let Wb : Fin N → ℝ := fun p => predictionWNoJ α χ row N (signB row N) i j p Z
  let rho0d : ℝ := K * (signH row N) ^ 2 * (1 + (signB row N) ^ (-3 + (row.d : ℝ)))
  let rho1d : ℝ := K * (signH row N) ^ 2 * (1 + (signBPrime row N) ^ (-3 + (row.d : ℝ)))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hE0 : 0 ≤ allRBadExp row := allRBadExp_nonneg row
  have hrho0 : 0 ≤ rho0d := by
    unfold rho0d
    have := Real.rpow_nonneg (signB_pos' row hN).le (-3 + (row.d : ℝ))
    positivity
  have hrho1 : 0 ≤ rho1d := by
    unfold rho1d
    have := Real.rpow_nonneg (signBPrime_pos' row hN).le (-3 + (row.d : ℝ))
    positivity
  have hrow0' : ∀ k ∈ I, predictionRowSum J0 I k ≤ rho0d := by
    simpa [I, J0, rho0d] using hrow0
  have hrow1' : ∀ k ∈ I, predictionRowSum J1 I k ≤ rho1d := by
    simpa [I, J1, rho1d] using hrow1
  have hJ0nn : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J0 k p := by
    intro k p _ _
    exact predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s k p Z
  have hJ0sym : ∀ k p, k ∈ I → p ∈ I → J0 k p = J0 p k := by
    intro k p _ _
    exact predictionJ_comm row N (signB row N) flow.Φ s k p Z
  have hJ1nn : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J1 k p := by
    intro k p _ _
    exact predictionJ_nonneg hrow hN (Or.inr rfl) flow.Φ s k p Z
  have hJ1sym : ∀ k p, k ∈ I → p ∈ I → J1 k p = J1 p k := by
    intro k p _ _
    exact predictionJ_comm row N (signBPrime row N) flow.Φ s k p Z
  have hWb : ∀ p ∈ I, 0 ≤ Wb p := fun p _ => predictionWNoJ_nonneg χ row _ i j p Z
  have hbound := predictionBStar_B1_B0pow_row_bound hJ0nn hJ0sym hJ1nn hJ1sym
    hrho0 hrho1 hrow0' hrow1' hWb (by omega : 1 ≤ r)
  have hB0sum := predictionBStar_row_bound hJ0nn hJ0sym hrho0 hrow0' hWb
  have hsum_le : ∑ k ∈ I, predictionBStar J1 I (predictionBStarPow J0 I r Wb) k ≤
      (2 * rho0d) ^ r * (2 * rho1d) * ∑ k ∈ I, Wb k := by
    have hc0 : 0 ≤ 2 * rho1d * (2 * rho0d) ^ (r - 1) := by positivity
    have hstep := mul_le_mul_of_nonneg_left hB0sum hc0
    have hEq : 2 * rho1d * (2 * rho0d) ^ (r - 1) * (2 * rho0d * ∑ k ∈ I, Wb k) =
        (2 * rho0d) ^ r * (2 * rho1d) * ∑ k ∈ I, Wb k := by
      have hr' : r = (r - 1) + 1 := by omega
      have hpow : (2 * rho0d) ^ r = (2 * rho0d) ^ (r - 1) * (2 * rho0d) := by
        conv_lhs => rw [hr']
        rw [pow_succ]
      rw [hpow]
      ring
    calc ∑ k ∈ I, predictionBStar J1 I (predictionBStarPow J0 I r Wb) k
        ≤ 2 * rho1d * (2 * rho0d) ^ (r - 1) * ∑ k ∈ I, predictionBStar J0 I Wb k := hbound
      _ ≤ 2 * rho1d * (2 * rho0d) ^ (r - 1) * (2 * rho0d * ∑ k ∈ I, Wb k) := hstep
      _ = (2 * rho0d) ^ r * (2 * rho1d) * ∑ k ∈ I, Wb k := hEq
  have hmean := predictionRowMean_le_mul I
    (c := (2 * rho0d) ^ r * (2 * rho1d)) (by positivity) hsum_le
  have hrho0_le : 2 * rho0d ≤ 4 * K * (N : ℝ) ^ (allRBadExp row) := by
    have h := signH_sq_mul_le_rpow row hrow hN
    have hmul := mul_le_mul_of_nonneg_left h hK
    unfold rho0d
    linarith
  have hrho1_le : 2 * rho1d ≤ 4 * K * (N : ℝ) ^ (allRBadExp row) := by
    have h := signH_sq_mul_le_rpow_prime row hrow hN
    have hmul := mul_le_mul_of_nonneg_left h hK
    unfold rho1d
    linarith
  let x : ℝ := 1 + 4 * K * (N : ℝ) ^ (allRBadExp row)
  have hx1 : 1 ≤ x := by
    have h0 : 0 ≤ 4 * K * (N : ℝ) ^ (allRBadExp row) := by
      have := Real.rpow_nonneg hNpos.le (allRBadExp row)
      positivity
    dsimp [x]; linarith
  have h2rho0_ge : 0 ≤ 2 * rho0d := by positivity
  have h2rho1_ge : 0 ≤ 2 * rho1d := by positivity
  have hx_le : 2 * rho0d ≤ x := by
    have h0 : 0 ≤ 4 * K * (N : ℝ) ^ (allRBadExp row) := by
      have := Real.rpow_nonneg hNpos.le (allRBadExp row)
      positivity
    dsimp [x]; linarith
  have hx_le1 : 2 * rho1d ≤ x := by
    have h0 : 0 ≤ 4 * K * (N : ℝ) ^ (allRBadExp row) := by
      have := Real.rpow_nonneg hNpos.le (allRBadExp row)
      positivity
    dsimp [x]; linarith
  have hpow_r : (2 * rho0d) ^ r ≤ x ^ (n - 2) := by
    refine le_trans (pow_le_pow_left₀ h2rho0_ge hx_le r) ?_
    exact pow_le_pow_right₀ hx1 hrn
  have hcoef : (2 * rho0d) ^ r * (2 * rho1d) ≤ x ^ (n - 1) := by
    have hx0 : 0 ≤ x := by linarith
    have h1 := mul_le_mul hpow_r hx_le1 h2rho1_ge (pow_nonneg hx0 (n - 2))
    calc (2 * rho0d) ^ r * (2 * rho1d) ≤ x ^ (n - 2) * x := h1
      _ = x ^ (n - 1) := by
        have hn1 : 1 ≤ n := by omega
        have hcast : (n - 1 : ℕ) = (n - 2) + 1 := by omega
        rw [hcast, pow_succ]
  have hx_bound : x ≤ (1 + 4 * K) * (N : ℝ) ^ (allRBadExp row) := by
    have hNpow : 1 ≤ (N : ℝ) ^ (allRBadExp row) := Real.one_le_rpow hN1 hE0
    have h4K : 0 ≤ 4 * K := by positivity
    dsimp [x]
    have : 1 + 4 * K * (N : ℝ) ^ (allRBadExp row) ≤
        (N : ℝ) ^ (allRBadExp row) + 4 * K * (N : ℝ) ^ (allRBadExp row) := by
      nlinarith
    calc 1 + 4 * K * (N : ℝ) ^ (allRBadExp row)
        ≤ (N : ℝ) ^ (allRBadExp row) + 4 * K * (N : ℝ) ^ (allRBadExp row) := this
      _ = (1 + 4 * K) * (N : ℝ) ^ (allRBadExp row) := by ring
  have hxpow : x ^ (n - 1) ≤
      (1 + 4 * K) ^ (n - 1) * (N : ℝ) ^ (allRBadExp row * ((n - 1 : ℕ) : ℝ)) := by
    have hx0 : 0 ≤ x := by linarith
    have hbase : 1 + 4 * K ≥ 0 := by positivity
    have hNpow_nn : 0 ≤ (N : ℝ) ^ (allRBadExp row) := Real.rpow_nonneg hNpos.le _
    calc x ^ (n - 1)
        ≤ ((1 + 4 * K) * (N : ℝ) ^ (allRBadExp row)) ^ (n - 1) :=
          pow_le_pow_left₀ hx0 hx_bound _
      _ = (1 + 4 * K) ^ (n - 1) * ((N : ℝ) ^ (allRBadExp row)) ^ (n - 1) := by
          rw [mul_pow]
      _ = (1 + 4 * K) ^ (n - 1) *
            (N : ℝ) ^ (allRBadExp row * ((n - 1 : ℕ) : ℝ)) := by
          congr 1
          rw [← Real.rpow_natCast ((N : ℝ) ^ (allRBadExp row)) (n - 1),
            Real.rpow_mul hNpos.le]
  have hWbmean_nn : 0 ≤ allRWbMean α χ row N flow s i j Z :=
    allRWbMean_nonneg χ row flow s i j Z
  calc allRPowMean α χ row N flow s i j r Z
      ≤ ((2 * rho0d) ^ r * (2 * rho1d)) * allRWbMean α χ row N flow s i j Z := by
        simpa [allRPowMean, allRWbMean, I, J0, J1, Wb] using hmean
    _ ≤ (x ^ (n - 1)) * allRWbMean α χ row N flow s i j Z :=
        mul_le_mul_of_nonneg_right hcoef hWbmean_nn
    _ ≤ ((1 + 4 * K) ^ (n - 1) *
          (N : ℝ) ^ (allRBadExp row * ((n - 1 : ℕ) : ℝ))) *
        allRWbMean α χ row N flow s i j Z :=
        mul_le_mul_of_nonneg_right hxpow hWbmean_nn

/-! ## Bridge to the S9 deterministic comparison `J^l ≤ 65 H^l` -/

lemma predictionJKernel_eq_bracket_integral (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z z' : Phase) :
    predictionJKernel row N lval Φ s z z' =
      ∫ u in (0 : ℝ)..(signH row N), predictionJBracket row N lval Φ s z z' u := by
  unfold predictionJKernel predictionJBracket
  rfl

lemma predictionJ_eq_s9 (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i k : Fin N) (Z : Config N) :
    predictionJ row N lval Φ s i k Z =
      RieszChaos.predictionJ 1 row N lval Φ s i k Z := by
  unfold predictionJ RieszChaos.predictionJ RieszChaos.predictionJAt
  by_cases h : i = k
  · simp [h]
  · simp only [ite_eq_right h]
    rw [predictionJKernel_eq_bracket_integral row N lval Φ s (Z i) (Z k)]

lemma predictionJ_le_predictionH_65 {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {Z : Config N}
    (hframe : IsVlasovFrame α T f flow.Φ) (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    (hs : s ∈ Set.Icc (0 : ℝ) T) {lval : ℝ} (hlval : IsS2Radius row N lval)
    (k p : Fin N) :
    predictionJ row N lval flow.Φ s k p Z ≤
      65 * predictionH row N lval flow.Φ s k p Z := by
  rw [predictionJ_eq_s9]
  simpa using predictionJ_le_predictionH flow hframe hrow hN
    (C := 1) (by norm_num) hlval s hs k p Z

/-- The three explicit scalar smallness conditions at a fixed `N`: the
good-event coarse/fine contraction factors are at most `1`, and the
`L^p` bad-event contribution is at most `N^(η-2)`. -/
def allRScalarSmall (row : ScalesRow) (N n : ℕ) (Cg η Cm p : ℝ) : Prop :=
  2 * (65 * (Cg * predictionTarget row N 0)) ≤ 1 ∧
  4 * (65 * (Cg * predictionTarget row N 1)) *
      (65 * (Cg * predictionTarget row N 0)) ≤ 1 ∧
  (1 + 4 * 65) ^ (n - 1) * Cm ^ (1 / p) * (N : ℝ) ^ (-|η| - 3) ≤
    (N : ℝ) ^ (η - 2)

lemma allRScalarSmall_eventually (row : ScalesRow) (hrow : IsSignScaleRow row)
    {n : ℕ} (_hn : 2 ≤ n) {Cg η Cm p : ℝ}
    (hCg0 : 0 ≤ Cg) (hCm0 : 0 ≤ Cm) (hp1 : 1 < p) :
    ∀ᶠ N : ℕ in atTop, allRScalarSmall row N n Cg η Cm p := by
  have hE0 : -predictionA0 row + predictionKappa < 0 := by
    have := predictionKappa_lt_A0 row hrow
    linarith
  have hE1 : predictionA1 row - predictionA0 row + 2 * predictionKappa < 0 := by
    have := predictionA1_add_two_kappa_lt_A0 row hrow
    linarith
  have hE2 : -|η| - 3 < η - 2 := by
    have h := neg_abs_le η
    linarith
  have hp_pos : 0 < p := by linarith
  have hCp : 0 ≤ Cm ^ (1 / p) := Real.rpow_nonneg hCm0 _
  have hC3 : 0 ≤ (1 + 4 * 65 : ℝ) ^ (n - 1) * Cm ^ (1 / p) := by positivity
  filter_upwards
    [eventually_const_mul_rpow_le_rpow (C := 2 * (65 * Cg))
        (E := -predictionA0 row + predictionKappa) (F := 0) (by positivity) hE0,
     eventually_const_mul_rpow_le_rpow (C := 4 * (65 * Cg) ^ 2)
        (E := predictionA1 row - predictionA0 row + 2 * predictionKappa) (F := 0)
        (by positivity) hE1,
     eventually_const_mul_rpow_le_rpow (C := (1 + 4 * 65 : ℝ) ^ (n - 1) * Cm ^ (1 / p))
        (E := -|η| - 3) (F := η - 2) hC3 hE2,
     eventually_ge_atTop (1 : ℕ)] with N h1 h2 h3 hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  refine ⟨?_, ?_, ?_⟩
  · have h1' : 2 * (65 * Cg) * (N : ℝ) ^ (-predictionA0 row + predictionKappa) ≤
        (N : ℝ) ^ (0 : ℝ) := h1
    rw [Real.rpow_zero] at h1'
    simpa [predictionTarget, mul_assoc, mul_left_comm, mul_comm] using h1'
  · have h2' : 4 * (65 * Cg) ^ 2 *
        (N : ℝ) ^ (predictionA1 row - predictionA0 row + 2 * predictionKappa) ≤
        (N : ℝ) ^ (0 : ℝ) := h2
    rw [Real.rpow_zero] at h2'
    have hsplit : (N : ℝ) ^ (predictionA1 row + predictionKappa) *
        (N : ℝ) ^ (-predictionA0 row + predictionKappa) =
        (N : ℝ) ^ (predictionA1 row - predictionA0 row + 2 * predictionKappa) := by
      rw [← Real.rpow_add hNpos]
      congr 1
      ring
    have hleft : 4 * (65 * (Cg * predictionTarget row N 1)) *
        (65 * (Cg * predictionTarget row N 0)) =
        4 * (65 * Cg) ^ 2 *
          ((N : ℝ) ^ (predictionA1 row + predictionKappa) *
            (N : ℝ) ^ (-predictionA0 row + predictionKappa)) := by
      simp [predictionTarget]
      ring
    rw [hleft, hsplit]
    exact h2'
  · simpa [allRScalarSmall, mul_assoc] using h3


end RieszChaos.ProofsB.S10
