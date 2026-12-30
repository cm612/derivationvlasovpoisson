module

public import RieszChaos.ProofsB.S10.S10Defs
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# S10: the commuting-variation recurrence and geometric-series estimates

This module proves the algebraic content of TeX 1612--1637:

* linearity and monotonicity of `B_l^*`;
* the exact unrolling of the background recurrence
  `δ_{t+1} ≤ W^b + B_0^* δ_t`, `δ_n ≤ W^{b'} + B_1^* δ_{n-1}`,
  giving precisely `V^{err}` of TeX 1622;
* the geometric-series bound on the tested row giving `eq:trpred`;
* norm, row-sum and `N^{-100}` tail estimates for `B_1^*(B_0^*)^r`
  under good-row sum bounds.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB.S10

open RieszChaos

/-! ## Linearity and monotonicity of `B^*` -/

lemma predictionBStar_add {N : ℕ} (J : Fin N → Fin N → ℝ) (I : Finset (Fin N))
    (u v : Fin N → ℝ) :
    predictionBStar J I (fun k => u k + v k) =
      fun k => predictionBStar J I u k + predictionBStar J I v k := by
  funext k
  unfold predictionBStar
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

lemma predictionBStar_smul {N : ℕ} (J : Fin N → Fin N → ℝ) (I : Finset (Fin N))
    (c : ℝ) (v : Fin N → ℝ) :
    predictionBStar J I (fun k => c * v k) = fun k => c * predictionBStar J I v k := by
  funext k
  unfold predictionBStar
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

lemma predictionBStar_sum {N : ℕ} (J : Fin N → Fin N → ℝ) (I : Finset (Fin N))
    {ι : Type*} (s : Finset ι) (f : ι → Fin N → ℝ) :
    predictionBStar J I (fun k => ∑ r ∈ s, f r k) =
      fun k => ∑ r ∈ s, predictionBStar J I (f r) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      funext k
      simp [predictionBStar]
  | insert a s ha ih =>
      have hfun : (fun k => ∑ r ∈ insert a s, f r k) =
          fun k => f a k + (fun k => ∑ r ∈ s, f r k) k := by
        funext k; rw [Finset.sum_insert ha]
      rw [hfun, predictionBStar_add, ih]
      funext k
      rw [Finset.sum_insert ha]

lemma predictionBStar_mono {N : ℕ} {J : Fin N → Fin N → ℝ} {I : Finset (Fin N)}
    (hJ : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J k p) {u v : Fin N → ℝ}
    (huv : ∀ p ∈ I, u p ≤ v p) (k : Fin N) (hk : k ∈ I) :
    predictionBStar J I u k ≤ predictionBStar J I v k := by
  unfold predictionBStar
  refine Finset.sum_le_sum fun p hp => ?_
  exact mul_le_mul_of_nonneg_left (by linarith [huv k hk, huv p hp]) (hJ k p hk hp)

lemma predictionBStar_nonneg {N : ℕ} {J : Fin N → Fin N → ℝ} {I : Finset (Fin N)}
    (hJ : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J k p) {v : Fin N → ℝ}
    (hv : ∀ p ∈ I, 0 ≤ v p) (k : Fin N) (hk : k ∈ I) :
    0 ≤ predictionBStar J I v k := by
  unfold predictionBStar
  exact Finset.sum_nonneg fun p hp =>
    mul_nonneg (hJ k p hk hp) (add_nonneg (hv k hk) (hv p hp))

/-! ## Unrolling the background recurrence -/

/-- Iterating the coarse background step from time `0` to time `t`. -/
theorem background_recurrence_iterate
    {N : ℕ} (J : Fin N → Fin N → ℝ) (I : Finset (Fin N))
    (hJ : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J k p)
    (Wb Δ : Fin N → ℝ) (D0 : ℝ) (seq : ℕ → Fin N → ℝ) (m : ℕ)
    (hzero : ∀ k ∈ I, seq 0 k ≤ D0 * Δ k)
    (hstep : ∀ t < m, ∀ k ∈ I,
      seq (t + 1) k ≤ Wb k + predictionBStar J I (seq t) k)
    (t : ℕ) (ht : t ≤ m) :
    ∀ k ∈ I, seq t k ≤
      (∑ r ∈ Finset.range t, predictionBStarPow J I r Wb k) +
        D0 * predictionBStarPow J I t Δ k := by
  induction t with
  | zero =>
      intro k hk
      simpa [predictionBStarPow] using hzero k hk
  | succ t ih =>
      have ht' : t ≤ m := le_of_lt (Nat.lt_of_succ_le ht)
      have hstep' := hstep t (Nat.lt_of_succ_le ht)
      intro k hk
      have hmono : predictionBStar J I (seq t) k ≤
          predictionBStar J I
            (fun p => (∑ r ∈ Finset.range t, predictionBStarPow J I r Wb p) +
              D0 * predictionBStarPow J I t Δ p) k :=
        predictionBStar_mono hJ (fun p hp => ih ht' p hp) k hk
      have hsplit : predictionBStar J I
            (fun p => (∑ r ∈ Finset.range t, predictionBStarPow J I r Wb p) +
              D0 * predictionBStarPow J I t Δ p) k =
          predictionBStar J I
              (fun p => ∑ r ∈ Finset.range t, predictionBStarPow J I r Wb p) k +
            predictionBStar J I
              (fun p => D0 * predictionBStarPow J I t Δ p) k := by
        simpa using congrFun (predictionBStar_add J I
          (fun p => ∑ r ∈ Finset.range t, predictionBStarPow J I r Wb p)
          (fun p => D0 * predictionBStarPow J I t Δ p)) k
      have hsum : predictionBStar J I
            (fun p => ∑ r ∈ Finset.range t, predictionBStarPow J I r Wb p) k =
          ∑ r ∈ Finset.range t, predictionBStarPow J I (r + 1) Wb k := by
        exact congrFun (predictionBStar_sum J I (Finset.range t)
          (fun r => predictionBStarPow J I r Wb)) k
      have hsmul : predictionBStar J I
            (fun p => D0 * predictionBStarPow J I t Δ p) k =
          D0 * predictionBStarPow J I (t + 1) Δ k := by
        exact congrFun (predictionBStar_smul J I D0
          (predictionBStarPow J I t Δ)) k
      have hreindex : (∑ r ∈ Finset.range (t + 1),
            predictionBStarPow J I r Wb k) =
          Wb k + ∑ r ∈ Finset.range t,
            predictionBStarPow J I (r + 1) Wb k := by
        rw [Finset.sum_range_succ']
        simp [predictionBStarPow]
        ring
      calc seq (t + 1) k
          ≤ Wb k + predictionBStar J I (seq t) k := hstep' k hk
        _ ≤ Wb k + predictionBStar J I
              (fun p => (∑ r ∈ Finset.range t, predictionBStarPow J I r Wb p) +
                D0 * predictionBStarPow J I t Δ p) k := by
            linarith [hmono]
        _ = Wb k + (predictionBStar J I
              (fun p => ∑ r ∈ Finset.range t, predictionBStarPow J I r Wb p) k +
            predictionBStar J I
              (fun p => D0 * predictionBStarPow J I t Δ p) k) := by
            rw [hsplit]
        _ = Wb k + ((∑ r ∈ Finset.range t, predictionBStarPow J I (r + 1) Wb k) +
              D0 * predictionBStarPow J I (t + 1) Δ k) := by
            rw [hsum, hsmul]
        _ = (Wb k + ∑ r ∈ Finset.range t,
              predictionBStarPow J I (r + 1) Wb k) +
              D0 * predictionBStarPow J I (t + 1) Δ k := by ring
        _ = (∑ r ∈ Finset.range (t + 1), predictionBStarPow J I r Wb k) +
              D0 * predictionBStarPow J I (t + 1) Δ k := by
            rw [hreindex]

/-! ## Row-sum and sup-norm bounds for `B^*` -/

lemma predictionBStarPow_nonneg {N : ℕ} {J : Fin N → Fin N → ℝ} {I : Finset (Fin N)}
    (hJ : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J k p) {v : Fin N → ℝ}
    (hv : ∀ p ∈ I, 0 ≤ v p) (r : ℕ) :
    ∀ k ∈ I, 0 ≤ predictionBStarPow J I r v k := by
  induction r with
  | zero => intro k hk; simpa [predictionBStarPow] using hv k hk
  | succ r ih =>
      intro k hk
      exact predictionBStar_nonneg hJ (fun p hp => ih p hp) k hk

lemma predictionBStar_row_bound {N : ℕ} {J : Fin N → Fin N → ℝ} {I : Finset (Fin N)}
    (_hJ : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J k p)
    (hsym : ∀ k p, k ∈ I → p ∈ I → J k p = J p k)
    {rho : ℝ} (_hrho : 0 ≤ rho)
    (hrow : ∀ k ∈ I, predictionRowSum J I k ≤ rho)
    {v : Fin N → ℝ} (hv : ∀ k ∈ I, 0 ≤ v k) :
    ∑ k ∈ I, predictionBStar J I v k ≤ 2 * rho * ∑ k ∈ I, v k := by
  classical
  have hexp : ∀ k ∈ I, predictionBStar J I v k =
      (∑ p ∈ I, J k p * v k) + (∑ p ∈ I, J k p * v p) := by
    intro k hk
    unfold predictionBStar
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have hA : ∑ k ∈ I, ∑ p ∈ I, J k p * v k =
      ∑ k ∈ I, predictionRowSum J I k * v k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [predictionRowSum, Finset.sum_mul]
  have hB : ∑ k ∈ I, ∑ p ∈ I, J k p * v p =
      ∑ k ∈ I, predictionRowSum J I k * v k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    exact hsym k p hk hp
  have hpair : ∑ k ∈ I, predictionBStar J I v k =
      2 * ∑ k ∈ I, predictionRowSum J I k * v k := by
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, hA, hB]
    ring
  have hle : ∑ k ∈ I, predictionRowSum J I k * v k ≤
      ∑ k ∈ I, rho * v k := by
    refine Finset.sum_le_sum fun k hk => ?_
    exact mul_le_mul_of_nonneg_right (hrow k hk) (hv k hk)
  rw [← Finset.mul_sum] at hle
  calc ∑ k ∈ I, predictionBStar J I v k
      = 2 * ∑ k ∈ I, predictionRowSum J I k * v k := hpair
    _ ≤ 2 * (rho * ∑ k ∈ I, v k) := by
        exact mul_le_mul_of_nonneg_left hle (by norm_num)
    _ = 2 * rho * ∑ k ∈ I, v k := by ring

lemma predictionBStarPow_row_bound {N : ℕ} {J : Fin N → Fin N → ℝ} {I : Finset (Fin N)}
    (hJ : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J k p)
    (hsym : ∀ k p, k ∈ I → p ∈ I → J k p = J p k)
    {rho : ℝ} (hrho : 0 ≤ rho)
    (hrow : ∀ k ∈ I, predictionRowSum J I k ≤ rho)
    {v : Fin N → ℝ} (hv : ∀ k ∈ I, 0 ≤ v k) (r : ℕ) :
    ∑ k ∈ I, predictionBStarPow J I r v k ≤
      (2 * rho) ^ r * ∑ k ∈ I, v k := by
  induction r with
  | zero => simp [predictionBStarPow]
  | succ r ih =>
      have hv' := predictionBStarPow_nonneg hJ hv r
      have hrowb := predictionBStar_row_bound hJ hsym hrho hrow hv'
      calc ∑ k ∈ I, predictionBStarPow J I (r + 1) v k
          = ∑ k ∈ I, predictionBStar J I (predictionBStarPow J I r v) k := rfl
        _ ≤ 2 * rho * ∑ k ∈ I, predictionBStarPow J I r v k := hrowb
        _ ≤ 2 * rho * ((2 * rho) ^ r * ∑ k ∈ I, v k) := by
            refine mul_le_mul_of_nonneg_left ih ?_
            have : 0 ≤ 2 * rho := by linarith
            exact this
        _ = (2 * rho) ^ (r + 1) * ∑ k ∈ I, v k := by ring

lemma predictionBStarPow_sup_bound {N : ℕ} {J : Fin N → Fin N → ℝ} {I : Finset (Fin N)}
    (hJ : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J k p)
    {rho M : ℝ} (hrho : 0 ≤ rho) (hM : 0 ≤ M)
    (hrow : ∀ k ∈ I, predictionRowSum J I k ≤ rho)
    {v : Fin N → ℝ} (hv0 : ∀ p ∈ I, 0 ≤ v p) (hvM : ∀ p ∈ I, v p ≤ M)
    (r : ℕ) :
    ∀ k ∈ I, predictionBStarPow J I r v k ≤ (2 * rho) ^ r * M := by
  induction r with
  | zero =>
      intro k hk
      simpa [predictionBStarPow] using hvM k hk
  | succ r ih =>
      intro k hk
      have hpow0 : 0 ≤ (2 * rho) ^ r * M := by
        apply mul_nonneg (pow_nonneg (by linarith) r) hM
      have hk0 : 0 ≤ predictionBStarPow J I r v k :=
        predictionBStarPow_nonneg hJ hv0 r k hk
      have hp0 : ∀ p ∈ I, 0 ≤ predictionBStarPow J I r v p :=
        predictionBStarPow_nonneg hJ hv0 r
      have hstep : predictionBStar J I (predictionBStarPow J I r v) k ≤
          2 * rho * ((2 * rho) ^ r * M) := by
        unfold predictionBStar
        calc ∑ p ∈ I, J k p *
              (predictionBStarPow J I r v k + predictionBStarPow J I r v p)
            ≤ ∑ p ∈ I, J k p * (2 * ((2 * rho) ^ r * M)) := by
              refine Finset.sum_le_sum fun p hp => ?_
              exact mul_le_mul_of_nonneg_left
                (by linarith [ih k hk, ih p hp]) (hJ k p hk hp)
          _ = (∑ p ∈ I, J k p) * (2 * ((2 * rho) ^ r * M)) := by
              rw [Finset.sum_mul]
          _ = predictionRowSum J I k * (2 * ((2 * rho) ^ r * M)) := rfl
          _ ≤ rho * (2 * ((2 * rho) ^ r * M)) :=
              mul_le_mul_of_nonneg_right (hrow k hk) (by positivity)
          _ = 2 * rho * ((2 * rho) ^ r * M) := by ring
      calc predictionBStarPow J I (r + 1) v k
          = predictionBStar J I (predictionBStarPow J I r v) k := rfl
        _ ≤ 2 * rho * ((2 * rho) ^ r * M) := hstep
        _ = (2 * rho) ^ (r + 1) * M := by ring

/-- The `n-1` coarse iterations of the background error, followed by the
final fine step, are bounded by `predictionVerr`. -/
theorem background_bound_of_iterate
    {N : ℕ} {J0 J1 : Fin N → Fin N → ℝ} {I : Finset (Fin N)}
    (hJ0 : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J0 k p)
    (hJ1 : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J1 k p)
    (Wb Wbp Δ : Fin N → ℝ) (D0 : ℝ) (seq : ℕ → Fin N → ℝ) (n : ℕ) (_hn : 2 ≤ n)
    (hzero : ∀ k ∈ I, seq 0 k ≤ D0 * Δ k)
    (hstep : ∀ t < n - 1, ∀ k ∈ I,
      seq (t + 1) k ≤ Wb k + predictionBStar J0 I (seq t) k)
    (hfinal : ∀ k ∈ I, seq n k ≤ Wbp k + predictionBStar J1 I (seq (n - 1)) k) :
    ∀ k ∈ I, seq n k ≤
      Wbp k + predictionBStar J1 I
        (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wb p) k
      + D0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Δ) k := by
  have hcoarse := background_recurrence_iterate J0 I hJ0 Wb Δ D0 seq (n - 1) hzero hstep
  intro k hk
  have hk' := hfinal k hk
  have hmono := predictionBStar_mono hJ1 (fun p hp => hcoarse (n - 1) le_rfl p hp) k hk
  have hsplit : predictionBStar J1 I
        (fun p => (∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wb p) +
          D0 * predictionBStarPow J0 I (n - 1) Δ p) k =
      predictionBStar J1 I
          (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wb p) k +
        D0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Δ) k := by
    have hab := congrFun (predictionBStar_add J1 I
      (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wb p)
      (fun p => D0 * predictionBStarPow J0 I (n - 1) Δ p)) k
    have hsm := congrFun (predictionBStar_smul J1 I D0
      (predictionBStarPow J0 I (n - 1) Δ)) k
    rw [hab, hsm]
  calc seq n k
      ≤ Wbp k + predictionBStar J1 I (seq (n - 1)) k := hk'
    _ ≤ Wbp k + predictionBStar J1 I
          (fun p => (∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wb p) +
            D0 * predictionBStarPow J0 I (n - 1) Δ p) k := by
        linarith [hmono]
    _ = Wbp k + (predictionBStar J1 I
          (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wb p) k +
          D0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Δ) k) := by
        rw [hsplit]
    _ = Wbp k + predictionBStar J1 I
          (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wb p) k
        + D0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) Δ) k := by ring

/-! ## Tested-row geometric series -/

lemma tested_recurrence_iterate (S tau0 rowJ : ℝ) (m : ℕ) (tau : ℕ → ℝ)
    (hrowJ : 0 ≤ rowJ) (hzero : tau 0 ≤ tau0)
    (hstep : ∀ t < m, tau (t + 1) ≤ S + rowJ * tau t) :
    ∀ t ≤ m, tau t ≤ (∑ r ∈ Finset.range t, rowJ ^ r) * S + rowJ ^ t * tau0 := by
  intro t
  induction t with
  | zero =>
      intro _
      simpa using hzero
  | succ t ih =>
      intro ht
      have ht' : t ≤ m := le_of_lt (Nat.lt_of_succ_le ht)
      have hs := hstep t (Nat.lt_of_succ_le ht)
      have hmul := mul_le_mul_of_nonneg_left (ih ht') hrowJ
      have hreindex : (∑ r ∈ Finset.range (t + 1), rowJ ^ r) =
          1 + ∑ r ∈ Finset.range t, rowJ ^ (r + 1) := by
        rw [Finset.sum_range_succ']
        simp
        ring
      calc tau (t + 1)
          ≤ S + rowJ * tau t := hs
        _ ≤ S + rowJ * ((∑ r ∈ Finset.range t, rowJ ^ r) * S + rowJ ^ t * tau0) := by
            linarith [hmul]
        _ = (1 + ∑ r ∈ Finset.range t, rowJ ^ (r + 1)) * S + rowJ ^ (t + 1) * tau0 := by
            have h1 : rowJ * ((∑ r ∈ Finset.range t, rowJ ^ r) * S) =
                (rowJ * ∑ r ∈ Finset.range t, rowJ ^ r) * S := by ring
            have h2 : rowJ * (rowJ ^ t * tau0) = rowJ ^ (t + 1) * tau0 := by
              rw [← mul_assoc, ← pow_succ']
            have hmulsum : rowJ * ∑ r ∈ Finset.range t, rowJ ^ r =
                ∑ r ∈ Finset.range t, rowJ ^ (r + 1) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [pow_succ']
            rw [mul_add, h1, h2, hmulsum]
            ring
        _ = (∑ r ∈ Finset.range (t + 1), rowJ ^ r) * S + rowJ ^ (t + 1) * tau0 := by
            rw [hreindex]

lemma geom_sum_le_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) (n : ℕ) :
    ∑ r ∈ Finset.range n, x ^ r ≤ 2 := by
  have hhalf : ∀ r : ℕ, x ^ r ≤ (1 / 2 : ℝ) ^ r := fun r =>
    pow_le_pow_left₀ hx0 hx1 r
  calc ∑ r ∈ Finset.range n, x ^ r
      ≤ ∑ r ∈ Finset.range n, (1 / 2 : ℝ) ^ r :=
        Finset.sum_le_sum fun r _ => hhalf r
    _ ≤ 2 := sum_geometric_two_le n

/-- Addition of exponents for iterates of `B^*`. -/
lemma predictionBStarPow_add {N : ℕ} (J : Fin N → Fin N → ℝ) (I : Finset (Fin N))
    (r t : ℕ) (v : Fin N → ℝ) :
    predictionBStarPow J I (r + t) v =
      predictionBStarPow J I r (predictionBStarPow J I t v) := by
  induction r with
  | zero => simp [predictionBStarPow]
  | succ r ih =>
      have h1 : r + 1 + t = r + t + 1 := by omega
      rw [h1]
      change predictionBStar J I (predictionBStarPow J I (r + t) v) =
        predictionBStar J I (predictionBStarPow J I r (predictionBStarPow J I t v))
      rw [ih]

/-- The deterministic `r ≥ 2` row calculation of TeX 1654--1658:
the `r`-th power of `B_0^*` costs `(2 ρ_0)^(r-1)` relative to the
`r = 0` source `B_0^* W`, and the fine matrix `B_1^*` costs `2 ρ_1`. -/
theorem predictionBStar_B1_B0pow_row_bound
    {N : ℕ} {J0 J1 : Fin N → Fin N → ℝ} {I : Finset (Fin N)}
    (hJ0 : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J0 k p)
    (hJ0sym : ∀ k p, k ∈ I → p ∈ I → J0 k p = J0 p k)
    (hJ1 : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J1 k p)
    (hJ1sym : ∀ k p, k ∈ I → p ∈ I → J1 k p = J1 p k)
    {rho0 rho1 : ℝ} (hrho0 : 0 ≤ rho0) (hrho1 : 0 ≤ rho1)
    (hrow0 : ∀ k ∈ I, predictionRowSum J0 I k ≤ rho0)
    (hrow1 : ∀ k ∈ I, predictionRowSum J1 I k ≤ rho1)
    {W : Fin N → ℝ} (hW : ∀ k ∈ I, 0 ≤ W k) {r : ℕ} (hr : 1 ≤ r) :
    ∑ k ∈ I, predictionBStar J1 I (predictionBStarPow J0 I r W) k ≤
      2 * rho1 * (2 * rho0) ^ (r - 1) *
        ∑ k ∈ I, predictionBStar J0 I W k := by
  have hpow : predictionBStarPow J0 I r W =
      predictionBStarPow J0 I (r - 1) (predictionBStar J0 I W) := by
    have hr' : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hr']
    rw [predictionBStarPow_add]
    rfl
  have hW0 : ∀ k ∈ I, 0 ≤ predictionBStar J0 I W k :=
    predictionBStar_nonneg hJ0 hW
  have h0 := predictionBStarPow_row_bound hJ0 hJ0sym hrho0 hrow0 hW0 (r - 1)
  have h1 : ∀ k ∈ I, 0 ≤ predictionBStarPow J0 I (r - 1)
      (predictionBStar J0 I W) k :=
    predictionBStarPow_nonneg hJ0 hW0 (r - 1)
  have hrow := predictionBStar_row_bound hJ1 hJ1sym hrho1 hrow1 h1
  rw [hpow]
  calc ∑ k ∈ I, predictionBStar J1 I
        (predictionBStarPow J0 I (r - 1) (predictionBStar J0 I W)) k
      ≤ 2 * rho1 * ∑ k ∈ I,
          predictionBStarPow J0 I (r - 1) (predictionBStar J0 I W) k := hrow
    _ ≤ 2 * rho1 * ((2 * rho0) ^ (r - 1) *
          ∑ k ∈ I, predictionBStar J0 I W k) := by
        refine mul_le_mul_of_nonneg_left h0 ?_
        have : 0 ≤ 2 * rho1 := by linarith
        exact this
    _ = 2 * rho1 * (2 * rho0) ^ (r - 1) *
          ∑ k ∈ I, predictionBStar J0 I W k := by ring

end RieszChaos.ProofsB.S10
