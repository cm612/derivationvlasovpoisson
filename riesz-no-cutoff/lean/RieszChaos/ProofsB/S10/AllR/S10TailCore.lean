module

public import RieszChaos.ProofsB.S10.AllR.S10AllRMeas

/-!
# S10: the `N^{-100}` tail estimate `tail_mean`

Definitions and pointwise bounds for the propagated tail mean row
`allRTailMean` and the discrepancy mean row `allRTailDeltaMean`, the
scalar smallness predicate `allRTailScalarSmall` with its eventual
validity, the exact `tail_mean_field` theorem, and the integrability
corollary from the discrepancy moment input.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.S10

open RieszChaos

noncomputable def allRTailDeltaMean (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (s : ℝ)
    (N : ℕ) (i j : Fin N) (Z : Config N) : ℝ :=
  let _ := T
  predictionRowMean (predictionIndexSet i j)
    (fun k => ‖predictionDelta α f s N Z k‖)

/-- The mean row of the coarse/fine propagated tail
`B_1^*(B_0^*)^{n-1}|Δ|`. -/
noncomputable def allRTailMean (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (flow : IndependentVlasovFlow α T f) (s : ℝ)
    (i j : Fin N) (n : ℕ) (Z : Config N) : ℝ :=
  let _ := χ
  predictionRowMean (predictionIndexSet i j)
    (fun k => predictionBStar (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
      (predictionIndexSet i j)
      (predictionBStarPow (predictionJMatrix row N (signB row N) flow.Φ s Z)
        (predictionIndexSet i j) (n - 1)
        (fun p => ‖predictionDelta α f s N Z p‖)) k)

lemma allRTailDeltaMean_nonneg (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (s : ℝ)
    (N : ℕ) (i j : Fin N) (Z : Config N) :
    0 ≤ allRTailDeltaMean (T := T) (f := f) α s N i j Z := by
  unfold allRTailDeltaMean
  refine predictionRowMean_nonneg _ (fun k _ => norm_nonneg _)

lemma allRTailMean_nonneg {α T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ) (row : ScalesRow)
    {N : ℕ} (flow : IndependentVlasovFlow α T f) (s : ℝ) (i j : Fin N) (n : ℕ)
    (Z : Config N) (hrow : IsSignScaleRow row) (hN : 1 ≤ N) :
    0 ≤ allRTailMean α χ row N flow s i j n Z := by
  unfold allRTailMean
  refine predictionRowMean_nonneg _ (fun k hk => ?_)
  refine predictionBStar_nonneg ?_ (fun p hp => ?_) k hk
  · intro k' p' _ _
    exact predictionJ_nonneg hrow hN (Or.inr rfl) flow.Φ s k' p' Z
  · refine predictionBStarPow_nonneg ?_ (fun p _ => norm_nonneg _) (n - 1) p hp
    intro k' p' _ _
    exact predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s k' p' Z

/-- Pointwise good-event bound on the tail: under the good-event row bounds
and the `N^{-100}` factor bound, the tail mean row is at most
`N^{-100} × (mean |Δ|)`. -/
lemma allRTailMean_le_good {α T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ) (row : ScalesRow)
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N} {n : ℕ}
    {Z : Config N} {rho0 rho1 : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hrho0 : 0 ≤ rho0) (hrho1 : 0 ≤ rho1)
    (hrow0 : ∀ k ∈ predictionIndexSet i j,
      predictionRowSum (predictionJMatrix row N (signB row N) flow.Φ s Z)
        (predictionIndexSet i j) k ≤ rho0)
    (hrow1 : ∀ k ∈ predictionIndexSet i j,
      predictionRowSum (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
        (predictionIndexSet i j) k ≤ rho1)
    (hfactor : 2 * rho1 * (2 * rho0) ^ (n - 1) ≤ (N : ℝ) ^ (-100 : ℝ)) :
    allRTailMean α χ row N flow s i j n Z ≤
      (N : ℝ) ^ (-100 : ℝ) * allRTailDeltaMean (T := T) (f := f) α s N i j Z := by
  let I := predictionIndexSet i j
  let J0 : Fin N → Fin N → ℝ := predictionJMatrix row N (signB row N) flow.Φ s Z
  let J1 : Fin N → Fin N → ℝ := predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  let Dv : Fin N → ℝ := fun p => ‖predictionDelta α f s N Z p‖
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
  have hD : ∀ p ∈ I, 0 ≤ Dv p := fun p _ => norm_nonneg _
  have hbound := predictionBStar_B1_B0pow_row_bound hJ0nn hJ0sym hJ1nn hJ1sym
    hrho0 hrho1 hrow0 hrow1 hD (by omega : 1 ≤ n - 1)
  have hB0sum := predictionBStar_row_bound hJ0nn hJ0sym hrho0 hrow0 hD
  have hsum_le : ∑ k ∈ I, predictionBStar J1 I
        (predictionBStarPow J0 I (n - 1) Dv) k ≤
      2 * rho1 * (2 * rho0) ^ (n - 1) * ∑ k ∈ I, Dv k := by
    have hc0 : 0 ≤ 2 * rho1 * (2 * rho0) ^ (n - 2) := by positivity
    have hstep := mul_le_mul_of_nonneg_left hB0sum hc0
    have hEq : 2 * rho1 * (2 * rho0) ^ (n - 2) * (2 * rho0 * ∑ k ∈ I, Dv k) =
        2 * rho1 * (2 * rho0) ^ (n - 1) * ∑ k ∈ I, Dv k := by
      have hn1 : n - 1 = (n - 2) + 1 := by omega
      have hpow : (2 * rho0) ^ (n - 1) = (2 * rho0) ^ (n - 2) * (2 * rho0) := by
        conv_lhs => rw [hn1]
        rw [pow_succ]
      rw [hpow]
      ring
    calc ∑ k ∈ I, predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Dv) k
        ≤ 2 * rho1 * (2 * rho0) ^ (n - 2) * ∑ k ∈ I, predictionBStar J0 I Dv k := hbound
      _ ≤ 2 * rho1 * (2 * rho0) ^ (n - 2) * (2 * rho0 * ∑ k ∈ I, Dv k) := hstep
      _ = 2 * rho1 * (2 * rho0) ^ (n - 1) * ∑ k ∈ I, Dv k := hEq
  have hmean := predictionRowMean_le_mul I (c := 2 * rho1 * (2 * rho0) ^ (n - 1))
    (by positivity) hsum_le
  have hDmean_nn := allRTailDeltaMean_nonneg (T := T) (f := f) α s N i j Z
  calc allRTailMean α χ row N flow s i j n Z
      ≤ (2 * rho1 * (2 * rho0) ^ (n - 1)) * allRTailDeltaMean (T := T) (f := f) α s N i j Z := by
        simpa [allRTailMean, allRTailDeltaMean, I, J0, J1, Dv] using hmean
    _ ≤ (N : ℝ) ^ (-100 : ℝ) * allRTailDeltaMean (T := T) (f := f) α s N i j Z :=
        mul_le_mul_of_nonneg_right hfactor hDmean_nn

/-- Global deterministic bound on the tail mean row from the global row
sums of `J^l`. -/
lemma allRTailMean_le_bad {α T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ) (row : ScalesRow)
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N} {n : ℕ}
    {Z : Config N} {K : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n) (hK : 0 ≤ K)
    (hrow0 : ∀ k ∈ predictionIndexSet i j,
      predictionRowSum (predictionJMatrix row N (signB row N) flow.Φ s Z)
        (predictionIndexSet i j) k ≤
        K * (signH row N) ^ 2 * (1 + (signB row N) ^ (-3 + (row.d : ℝ))))
    (hrow1 : ∀ k ∈ predictionIndexSet i j,
      predictionRowSum (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
        (predictionIndexSet i j) k ≤
        K * (signH row N) ^ 2 * (1 + (signBPrime row N) ^ (-3 + (row.d : ℝ)))) :
    allRTailMean α χ row N flow s i j n Z ≤
      ((1 + 4 * K) ^ n * (N : ℝ) ^ (allRBadExp row * (n : ℝ))) *
        allRTailDeltaMean (T := T) (f := f) α s N i j Z := by
  let I := predictionIndexSet i j
  let J0 : Fin N → Fin N → ℝ := predictionJMatrix row N (signB row N) flow.Φ s Z
  let J1 : Fin N → Fin N → ℝ := predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  let Dv : Fin N → ℝ := fun p => ‖predictionDelta α f s N Z p‖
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
  have hD : ∀ p ∈ I, 0 ≤ Dv p := fun p _ => norm_nonneg _
  have hbound := predictionBStar_B1_B0pow_row_bound hJ0nn hJ0sym hJ1nn hJ1sym
    hrho0 hrho1 hrow0' hrow1' hD (by omega : 1 ≤ n - 1)
  have hB0sum := predictionBStar_row_bound hJ0nn hJ0sym hrho0 hrow0' hD
  have hsum_le : ∑ k ∈ I, predictionBStar J1 I
        (predictionBStarPow J0 I (n - 1) Dv) k ≤
      (2 * rho0d) ^ (n - 1) * (2 * rho1d) * ∑ k ∈ I, Dv k := by
    have hc0 : 0 ≤ 2 * rho1d * (2 * rho0d) ^ (n - 2) := by positivity
    have hstep := mul_le_mul_of_nonneg_left hB0sum hc0
    have hEq : 2 * rho1d * (2 * rho0d) ^ (n - 2) * (2 * rho0d * ∑ k ∈ I, Dv k) =
        (2 * rho0d) ^ (n - 1) * (2 * rho1d) * ∑ k ∈ I, Dv k := by
      have hn1 : n - 1 = (n - 2) + 1 := by omega
      have hpow : (2 * rho0d) ^ (n - 1) = (2 * rho0d) ^ (n - 2) * (2 * rho0d) := by
        conv_lhs => rw [hn1]
        rw [pow_succ]
      rw [hpow]
      ring
    calc ∑ k ∈ I, predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Dv) k
        ≤ 2 * rho1d * (2 * rho0d) ^ (n - 2) * ∑ k ∈ I, predictionBStar J0 I Dv k := hbound
      _ ≤ 2 * rho1d * (2 * rho0d) ^ (n - 2) * (2 * rho0d * ∑ k ∈ I, Dv k) := hstep
      _ = (2 * rho0d) ^ (n - 1) * (2 * rho1d) * ∑ k ∈ I, Dv k := hEq
  have hmean := predictionRowMean_le_mul I
    (c := (2 * rho0d) ^ (n - 1) * (2 * rho1d)) (by positivity) hsum_le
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
  have hx_le0 : 2 * rho0d ≤ x := by
    have h0 : 0 ≤ 4 * K * (N : ℝ) ^ (allRBadExp row) := by
      have := Real.rpow_nonneg hNpos.le (allRBadExp row)
      positivity
    dsimp [x]; linarith
  have hx_le1 : 2 * rho1d ≤ x := by
    have h0 : 0 ≤ 4 * K * (N : ℝ) ^ (allRBadExp row) := by
      have := Real.rpow_nonneg hNpos.le (allRBadExp row)
      positivity
    dsimp [x]; linarith
  have hpow_le : (2 * rho0d) ^ (n - 1) ≤ x ^ (n - 1) :=
    pow_le_pow_left₀ h2rho0_ge hx_le0 _
  have hcoef : (2 * rho0d) ^ (n - 1) * (2 * rho1d) ≤ x ^ n := by
    have hx0 : 0 ≤ x := by linarith
    have h1 := mul_le_mul hpow_le hx_le1 h2rho1_ge (pow_nonneg hx0 (n - 1))
    calc (2 * rho0d) ^ (n - 1) * (2 * rho1d) ≤ x ^ (n - 1) * x := h1
      _ = x ^ n := by
        have hn1 : n = (n - 1) + 1 := by omega
        conv_rhs => rw [hn1]
        rw [pow_succ]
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
  have hxpow : x ^ n ≤
      (1 + 4 * K) ^ n * (N : ℝ) ^ (allRBadExp row * (n : ℝ)) := by
    have hx0 : 0 ≤ x := by linarith
    calc x ^ n ≤ ((1 + 4 * K) * (N : ℝ) ^ (allRBadExp row)) ^ n :=
          pow_le_pow_left₀ hx0 hx_bound _
      _ = (1 + 4 * K) ^ n * ((N : ℝ) ^ (allRBadExp row)) ^ n := by rw [mul_pow]
      _ = (1 + 4 * K) ^ n * (N : ℝ) ^ (allRBadExp row * (n : ℝ)) := by
          congr 1
          rw [← Real.rpow_natCast ((N : ℝ) ^ (allRBadExp row)) n, Real.rpow_mul hNpos.le]
  have hDmean_nn := allRTailDeltaMean_nonneg (T := T) (f := f) α s N i j Z
  calc allRTailMean α χ row N flow s i j n Z
      ≤ ((2 * rho0d) ^ (n - 1) * (2 * rho1d)) * allRTailDeltaMean (T := T) (f := f) α s N i j Z := by
        simpa [allRTailMean, allRTailDeltaMean, I, J0, J1, Dv] using hmean
    _ ≤ x ^ n * allRTailDeltaMean (T := T) (f := f) α s N i j Z :=
        mul_le_mul_of_nonneg_right hcoef hDmean_nn
    _ ≤ ((1 + 4 * K) ^ n * (N : ℝ) ^ (allRBadExp row * (n : ℝ))) *
        allRTailDeltaMean (T := T) (f := f) α s N i j Z :=
        mul_le_mul_of_nonneg_right hxpow hDmean_nn

/-- The explicit scalar smallness conditions for the `N^{-100}` tail:
the good-event geometric factor is at most `N^{-100}`, the bad-event
`L^p` contribution is at most `N^(η-2)`, and the good-event contribution
`N^{-100} CΔ N^{KΔ}` is at most `N^η N^{-1}`. -/
def allRTailScalarSmall (row : ScalesRow) (N n : ℕ) (Cg η Cm p CΔ KΔ : ℝ) : Prop :=
  2 * (65 * (Cg * predictionTarget row N 1)) *
      (2 * (65 * (Cg * predictionTarget row N 0))) ^ (n - 1) ≤ (N : ℝ) ^ (-100 : ℝ) ∧
  (1 + 4 * 65 : ℝ) ^ n * Cm ^ (1 / p) * (N : ℝ) ^ (-|η| - 3) ≤ (N : ℝ) ^ (η - 2) ∧
  (N : ℝ) ^ (-100 : ℝ) * (CΔ * (N : ℝ) ^ KΔ) ≤ (N : ℝ) ^ η * (N : ℝ)⁻¹

lemma allRTailScalarSmall_eventually (row : ScalesRow) (_hrow : IsSignScaleRow row)
    {n : ℕ} (hn : 2 ≤ n) {Cg η Cm p CΔ KΔ : ℝ}
    (hCg0 : 0 ≤ Cg) (hCm0 : 0 ≤ Cm) (hp1 : 1 < p) (hCΔ0 : 0 ≤ CΔ)
    (hexp : predictionA1 row + predictionKappa +
      (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100)
    (hKΔη : KΔ - 100 < η - 1) :
    ∀ᶠ N : ℕ in atTop, allRTailScalarSmall row N n Cg η Cm p CΔ KΔ := by
  have hp_pos : 0 < p := by linarith
  have hCp : 0 ≤ Cm ^ (1 / p) := Real.rpow_nonneg hCm0 _
  have hC2 : 0 ≤ (1 + 4 * 65 : ℝ) ^ n * Cm ^ (1 / p) := by positivity
  have hC1 : 0 ≤ 2 * (65 * Cg) * (2 * (65 * Cg)) ^ (n - 1) := by positivity
  have hE1 : predictionA1 row + predictionKappa +
      (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1) < -100 := hexp
  have hE2 : -|η| - 3 < η - 2 := by
    have h := neg_abs_le η
    linarith
  filter_upwards
    [eventually_const_mul_rpow_le_rpow (C := 2 * (65 * Cg) * (2 * (65 * Cg)) ^ (n - 1))
        (E := predictionA1 row + predictionKappa +
          (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1)) (F := -100) hC1 hE1,
     eventually_const_mul_rpow_le_rpow (C := (1 + 4 * 65 : ℝ) ^ n * Cm ^ (1 / p))
        (E := -|η| - 3) (F := η - 2) hC2 hE2,
     eventually_const_mul_rpow_le_rpow (C := CΔ) (E := KΔ - 100) (F := η - 1) hCΔ0 hKΔη,
     eventually_ge_atTop (1 : ℕ)] with N h1 h2 h3 hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  refine ⟨?_, ?_, ?_⟩
  · -- first condition: geometric N^{-100} tail
    have hsplit : (N : ℝ) ^ (predictionA1 row + predictionKappa +
          (-predictionA0 row + predictionKappa) * ((n : ℝ) - 1)) =
        (N : ℝ) ^ (predictionA1 row + predictionKappa) *
          ((N : ℝ) ^ (-predictionA0 row + predictionKappa)) ^ (n - 1) := by
      have hpow : ((N : ℝ) ^ (-predictionA0 row + predictionKappa)) ^ (n - 1) =
          (N : ℝ) ^ ((-predictionA0 row + predictionKappa) * ((n - 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ (-predictionA0 row + predictionKappa)) (n - 1),
          Real.rpow_mul hNpos.le]
      rw [hpow, ← Real.rpow_add hNpos]
      congr 1
      have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]
        simp
      rw [hn1]
    have htarget1 : predictionTarget row N 1 =
        (N : ℝ) ^ (predictionA1 row + predictionKappa) := by
      simp [predictionTarget]
    have htarget0 : predictionTarget row N 0 =
        (N : ℝ) ^ (-predictionA0 row + predictionKappa) := by
      simp [predictionTarget]
    have hleft : 2 * (65 * (Cg * predictionTarget row N 1)) *
        (2 * (65 * (Cg * predictionTarget row N 0))) ^ (n - 1) =
        2 * (65 * Cg) * (2 * (65 * Cg)) ^ (n - 1) *
          ((N : ℝ) ^ (predictionA1 row + predictionKappa) *
            ((N : ℝ) ^ (-predictionA0 row + predictionKappa)) ^ (n - 1)) := by
      rw [htarget1, htarget0]
      rw [show 2 * (65 * (Cg * (N : ℝ) ^ (predictionA1 row + predictionKappa))) =
          (2 * (65 * Cg)) * (N : ℝ) ^ (predictionA1 row + predictionKappa) by ring]
      rw [show 2 * (65 * (Cg * (N : ℝ) ^ (-predictionA0 row + predictionKappa))) =
          (2 * (65 * Cg)) * (N : ℝ) ^ (-predictionA0 row + predictionKappa) by ring]
      rw [mul_pow]
      ring
    rw [hleft, ← hsplit]
    exact h1
  · have h2' := h2
    simpa [allRTailScalarSmall] using h2'
  · -- third condition
    have h3' : CΔ * (N : ℝ) ^ (KΔ - 100) ≤ (N : ℝ) ^ (η - 1) := h3
    have hleft : (N : ℝ) ^ (-100 : ℝ) * (CΔ * (N : ℝ) ^ KΔ) =
        CΔ * (N : ℝ) ^ (KΔ - 100) := by
      calc (N : ℝ) ^ (-100 : ℝ) * (CΔ * (N : ℝ) ^ KΔ)
          = CΔ * ((N : ℝ) ^ (-100 : ℝ) * (N : ℝ) ^ KΔ) := by ring
        _ = CΔ * (N : ℝ) ^ ((-100 : ℝ) + KΔ) := by
              rw [← Real.rpow_add hNpos (-100 : ℝ) KΔ]
        _ = CΔ * (N : ℝ) ^ (KΔ - 100) := by
              congr 2
              ring
    have hright : (N : ℝ) ^ η * (N : ℝ)⁻¹ = (N : ℝ) ^ (η - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hNpos η (-1 : ℝ)]
      rw [show η + (-1 : ℝ) = η - 1 by ring]
    rw [hleft, hright]
    exact h3'



end RieszChaos.ProofsB.S10
