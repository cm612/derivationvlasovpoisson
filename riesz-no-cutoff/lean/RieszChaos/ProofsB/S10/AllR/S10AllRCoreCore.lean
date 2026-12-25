module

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

noncomputable def allRWbMean (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (_flow : IndependentVlasovFlow α T f) (_s : ℝ)
    (i j : Fin N) (Z : Config N) : ℝ :=
  predictionRowMean (predictionIndexSet i j)
    (fun k => predictionWNoJ α χ row N (signB row N) i j k Z)

/-- The mean row of `B_0^* W^{b,-j}` (the `r = 0` source). -/
noncomputable def allRB0WMean (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (flow : IndependentVlasovFlow α T f) (s : ℝ)
    (i j : Fin N) (Z : Config N) : ℝ :=
  predictionRowMean (predictionIndexSet i j)
    (fun k => predictionBStar
      (predictionJMatrix row N (signB row N) flow.Φ s Z) (predictionIndexSet i j)
      (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)

/-- The mean row of `B_1^* (B_0^*)^r W^{b,-j}`. -/
noncomputable def allRPowMean (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (flow : IndependentVlasovFlow α T f) (s : ℝ)
    (i j : Fin N) (r : ℕ) (Z : Config N) : ℝ :=
  predictionRowMean (predictionIndexSet i j)
    (fun k => predictionBStar (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
      (predictionIndexSet i j)
      (predictionBStarPow (predictionJMatrix row N (signB row N) flow.Φ s Z)
        (predictionIndexSet i j) r
        (fun p => predictionWNoJ α χ row N (signB row N) i j p Z)) k)


/-! ## Arithmetic of the two scale rows -/

lemma predictionA1_add_two_kappa_lt_A0 (row : ScalesRow) (hrow : IsSignScaleRow row) :
    predictionA1 row + 2 * predictionKappa < predictionA0 row := by
  unfold predictionA0 predictionA1 predictionKappa
  rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]

lemma signH_sq_eq_rpow (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) :
    (signH row N) ^ 2 = (N : ℝ) ^ (-2 * (row.h : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  unfold signH lengthScale
  rw [pow_two, ← Real.rpow_add hNpos]
  congr 1
  ring

lemma signB_rpow_neg_three_add_d (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) :
    (signB row N) ^ (-3 + (row.d : ℝ)) =
      (N : ℝ) ^ ((row.b : ℝ) * (3 - (row.d : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  unfold signB lengthScale
  rw [← Real.rpow_mul hNpos.le]
  congr 1
  ring

lemma signBPrime_rpow_neg_three_add_d (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) :
    (signBPrime row N) ^ (-3 + (row.d : ℝ)) =
      (N : ℝ) ^ ((row.bPrime : ℝ) * (3 - (row.d : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  unfold signBPrime lengthScale
  rw [← Real.rpow_mul hNpos.le]
  congr 1
  ring

/-- The exponent `E` controlling the deterministic row sums on the whole
space: `max 0 (-2x + y(3-d)) (-2x + y'(3-d))`. -/
noncomputable def allRBadExp (row : ScalesRow) : ℝ :=
  max 0 (max (-2 * (row.h : ℝ) + (row.b : ℝ) * (3 - (row.d : ℝ)))
             (-2 * (row.h : ℝ) + (row.bPrime : ℝ) * (3 - (row.d : ℝ))))

lemma allRBadExp_nonneg (row : ScalesRow) : 0 ≤ allRBadExp row := by
  unfold allRBadExp
  exact le_max_left _ _

lemma signH_sq_mul_le_rpow (row : ScalesRow) (hrow : IsSignScaleRow row) {N : ℕ}
    (hN : 1 ≤ N) :
    (signH row N) ^ 2 *
        (1 + (signB row N) ^ (-3 + (row.d : ℝ))) ≤
      2 * (N : ℝ) ^ (allRBadExp row) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hd := predictionRow_d_lt_one row hrow
  have hbpos : 0 < (row.b : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hexp_b : 0 ≤ (row.b : ℝ) * (3 - (row.d : ℝ)) :=
    mul_nonneg hbpos.le (by linarith : (0 : ℝ) ≤ 3 - (row.d : ℝ))
  have hBge1 : 1 ≤ (N : ℝ) ^ ((row.b : ℝ) * (3 - (row.d : ℝ))) :=
    Real.one_le_rpow hN1 hexp_b
  have h1 : 1 + (N : ℝ) ^ ((row.b : ℝ) * (3 - (row.d : ℝ))) ≤
      2 * (N : ℝ) ^ ((row.b : ℝ) * (3 - (row.d : ℝ))) := by linarith
  have hE : -2 * (row.h : ℝ) + (row.b : ℝ) * (3 - (row.d : ℝ)) ≤ allRBadExp row := by
    unfold allRBadExp
    exact le_trans (le_max_left
      (-2 * (row.h : ℝ) + (row.b : ℝ) * (3 - (row.d : ℝ)))
      (-2 * (row.h : ℝ) + (row.bPrime : ℝ) * (3 - (row.d : ℝ))))
      (le_max_right (0 : ℝ) _)
  have h2 : (N : ℝ) ^ (-2 * (row.h : ℝ) + (row.b : ℝ) * (3 - (row.d : ℝ))) ≤
      (N : ℝ) ^ (allRBadExp row) := by
    have hE' : -2 * (row.h : ℝ) + (row.b : ℝ) * (3 - (row.d : ℝ)) ≤ allRBadExp row := by
      linarith
    exact Real.rpow_le_rpow_of_exponent_le hN1 hE'
  calc (signH row N) ^ 2 * (1 + (signB row N) ^ (-3 + (row.d : ℝ)))
      = (N : ℝ) ^ (-2 * (row.h : ℝ)) *
          (1 + (N : ℝ) ^ ((row.b : ℝ) * (3 - (row.d : ℝ)))) := by
        rw [signH_sq_eq_rpow row hN, signB_rpow_neg_three_add_d row hN]
    _ ≤ (N : ℝ) ^ (-2 * (row.h : ℝ)) *
          (2 * (N : ℝ) ^ ((row.b : ℝ) * (3 - (row.d : ℝ)))) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hNpos.le _)
    _ = 2 * ((N : ℝ) ^ (-2 * (row.h : ℝ)) *
          (N : ℝ) ^ ((row.b : ℝ) * (3 - (row.d : ℝ)))) := by ring
    _ = 2 * (N : ℝ) ^ (-2 * (row.h : ℝ) + (row.b : ℝ) * (3 - (row.d : ℝ))) := by
        rw [← Real.rpow_add hNpos]
    _ ≤ 2 * (N : ℝ) ^ (allRBadExp row) := by
        gcongr

lemma signH_sq_mul_le_rpow_prime (row : ScalesRow) (hrow : IsSignScaleRow row) {N : ℕ}
    (hN : 1 ≤ N) :
    (signH row N) ^ 2 *
        (1 + (signBPrime row N) ^ (-3 + (row.d : ℝ))) ≤
      2 * (N : ℝ) ^ (allRBadExp row) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hd := predictionRow_d_lt_one row hrow
  have hbpos : 0 < (row.bPrime : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hexp_b : 0 ≤ (row.bPrime : ℝ) * (3 - (row.d : ℝ)) :=
    mul_nonneg hbpos.le (by linarith : (0 : ℝ) ≤ 3 - (row.d : ℝ))
  have hBge1 : 1 ≤ (N : ℝ) ^ ((row.bPrime : ℝ) * (3 - (row.d : ℝ))) :=
    Real.one_le_rpow hN1 hexp_b
  have h1 : 1 + (N : ℝ) ^ ((row.bPrime : ℝ) * (3 - (row.d : ℝ))) ≤
      2 * (N : ℝ) ^ ((row.bPrime : ℝ) * (3 - (row.d : ℝ))) := by linarith
  have hE : -2 * (row.h : ℝ) + (row.bPrime : ℝ) * (3 - (row.d : ℝ)) ≤ allRBadExp row := by
    unfold allRBadExp
    have hA : -2 * (row.h : ℝ) + (row.bPrime : ℝ) * (3 - (row.d : ℝ)) ≤
        max (-2 * (row.h : ℝ) + (row.b : ℝ) * (3 - (row.d : ℝ)))
            (-2 * (row.h : ℝ) + (row.bPrime : ℝ) * (3 - (row.d : ℝ))) :=
      le_max_right _ _
    exact le_trans hA (le_max_right (0 : ℝ) _)
  have h2 : (N : ℝ) ^ (-2 * (row.h : ℝ) + (row.bPrime : ℝ) * (3 - (row.d : ℝ))) ≤
      (N : ℝ) ^ (allRBadExp row) :=
    Real.rpow_le_rpow_of_exponent_le hN1 hE
  calc (signH row N) ^ 2 * (1 + (signBPrime row N) ^ (-3 + (row.d : ℝ)))
      = (N : ℝ) ^ (-2 * (row.h : ℝ)) *
          (1 + (N : ℝ) ^ ((row.bPrime : ℝ) * (3 - (row.d : ℝ)))) := by
        rw [signH_sq_eq_rpow row hN, signBPrime_rpow_neg_three_add_d row hN]
    _ ≤ (N : ℝ) ^ (-2 * (row.h : ℝ)) *
          (2 * (N : ℝ) ^ ((row.bPrime : ℝ) * (3 - (row.d : ℝ)))) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hNpos.le _)
    _ = 2 * ((N : ℝ) ^ (-2 * (row.h : ℝ)) *
          (N : ℝ) ^ ((row.bPrime : ℝ) * (3 - (row.d : ℝ)))) := by ring
    _ = 2 * (N : ℝ) ^ (-2 * (row.h : ℝ) + (row.bPrime : ℝ) * (3 - (row.d : ℝ))) := by
        rw [← Real.rpow_add hNpos]
    _ ≤ 2 * (N : ℝ) ^ (allRBadExp row) := by
        gcongr

/-! ## Pair majorant bound -/

lemma predictionH_le_Mbar {α T : ℝ} {f : ℝ → Phase → ℝ} (row : ScalesRow)
    (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N) {lval : ℝ}
    (hl : 0 < lval) (hlh : lval ≤ signH row N)
    (flow : IndependentVlasovFlow α T f) (s : ℝ) (i k : Fin N) (Z : Config N) :
    predictionH row N lval flow.Φ s i k Z ≤
      (signH row N / (N : ℝ)) * (signH row N * (1 + lval ^ (-3 + (row.d : ℝ)))) := by
  rw [predictionH_eq_hpair row N lval flow s i k Z]
  exact predictionHPair_le_Mbar row hrow hN hl hlh flow.Φ s (Z i) (Z k)

/-! ## Row sum bounds from `J ≤ K H` -/


lemma predictionRowSum_J_le_det
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {Z : Config N}
    {lval K : ℝ} (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hK : 0 ≤ K)
    (hlpos : 0 < lval) (hlh : lval ≤ signH row N)
    (hKH : ∀ k p : Fin N,
      predictionJ row N lval flow.Φ s k p Z ≤ K * predictionH row N lval flow.Φ s k p Z)
    (I : Finset (Fin N)) :
    ∀ k, predictionRowSum (predictionJMatrix row N lval flow.Φ s Z) I k ≤
      K * (signH row N) ^ 2 * (1 + lval ^ (-3 + (row.d : ℝ))) := by
  intro k
  unfold predictionRowSum predictionJMatrix
  calc ∑ p ∈ I, predictionJ row N lval flow.Φ s k p Z
      ≤ ∑ p ∈ I, K * predictionH row N lval flow.Φ s k p Z :=
        Finset.sum_le_sum fun p _ => hKH k p
    _ = K * ∑ p ∈ I, predictionH row N lval flow.Φ s k p Z := by
        rw [Finset.mul_sum]
    _ ≤ K * ∑ _p ∈ I, (signH row N / (N : ℝ)) *
          (signH row N * (1 + lval ^ (-3 + (row.d : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ hK
        refine Finset.sum_le_sum fun p _ => ?_
        exact predictionH_le_Mbar row hrow hN hlpos hlh flow s k p Z
    _ = K * ((I.card : ℝ) * ((signH row N / (N : ℝ)) *
          (signH row N * (1 + lval ^ (-3 + (row.d : ℝ)))))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ K * ((N : ℝ) * ((signH row N / (N : ℝ)) *
          (signH row N * (1 + lval ^ (-3 + (row.d : ℝ)))))) := by
        have hc0 : 0 ≤ (signH row N / (N : ℝ)) *
            (signH row N * (1 + lval ^ (-3 + (row.d : ℝ)))) := by
          have h0 := (signH_pos'' row hN).le
          have hN0 : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.zero_le N)
          have hlpow : 0 ≤ lval ^ (-3 + (row.d : ℝ)) :=
            Real.rpow_nonneg hlpos.le _
          positivity
        have hcard : (I.card : ℝ) ≤ (N : ℝ) := by
          have := Finset.card_le_univ I
          simpa using (Nat.cast_le.mpr this : (I.card : ℝ) ≤ ((Finset.univ : Finset (Fin N)).card : ℝ))
        have hmul := mul_le_mul_of_nonneg_right hcard hc0
        exact mul_le_mul_of_nonneg_left hmul hK
    _ = K * (signH row N) ^ 2 * (1 + lval ^ (-3 + (row.d : ℝ))) := by
        have hNne : (N : ℝ) ≠ 0 := by
          have : 0 < N := Nat.zero_lt_of_lt hN
          positivity
        field_simp [hNne]

lemma predictionRowSum_J_le_good
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {Z : Config N}
    {Cg K : ℝ} (hCg : 0 ≤ Cg) (hK : 0 ≤ K)
    (hgood : PredictionGood Cg α T f χ flow s N Z)
    (hrow : IsSignScaleRow row) (_hN : 1 ≤ N)
    {r : Fin 2} (hr : row = signRowOf r) (jR : Fin 2)
    (hKH : ∀ k p : Fin N,
      predictionJ row N (predictionRadii row N jR) flow.Φ s k p Z ≤
        K * predictionH row N (predictionRadii row N jR) flow.Φ s k p Z)
    (i0 j0 : Fin N) :
    ∀ k ∈ predictionIndexSet i0 j0,
      predictionRowSum (predictionJMatrix row N (predictionRadii row N jR) flow.Φ s Z)
        (predictionIndexSet i0 j0) k ≤ K * (Cg * predictionTarget row N jR) := by
  intro k hk
  have hdiag : predictionJ row N (predictionRadii row N jR) flow.Φ s k k Z = 0 :=
    predictionJ_self_eq_zero row N (predictionRadii row N jR) flow.Φ s k Z
  have hsum_eq : predictionRowSum
      (predictionJMatrix row N (predictionRadii row N jR) flow.Φ s Z)
      (predictionIndexSet i0 j0) k =
      ∑ p ∈ (predictionIndexSet i0 j0).erase k,
        predictionJ row N (predictionRadii row N jR) flow.Φ s k p Z := by
    unfold predictionRowSum predictionJMatrix
    exact (Finset.sum_erase (s := predictionIndexSet i0 j0)
      (f := fun p => predictionJ row N (predictionRadii row N jR) flow.Φ s k p Z)
      hdiag).symm
  rw [hsum_eq]
  have hset : (predictionIndexSet i0 j0).erase k = predictionOmitIndex k i0 j0 := by
    ext l
    simp only [Finset.mem_erase, mem_predictionIndexSet, mem_predictionOmitIndex]
  have hstep : ∑ p ∈ (predictionIndexSet i0 j0).erase k,
        predictionJ row N (predictionRadii row N jR) flow.Φ s k p Z ≤
      K * predictionHSum row N (predictionRadii row N jR) flow.Φ s k i0 j0 Z := by
    rw [hset]
    unfold predictionHSum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    exact hKH k p
  refine le_trans hstep ?_
  have hrow_eq : row = signRowOf r := hr
  subst hrow_eq
  have hgood_row := prediction_good_row_bound hCg flow s N Z hgood r jR k i0 j0
  exact mul_le_mul_of_nonneg_left hgood_row hK

lemma predictionWNoJ_nonneg {α : ℝ} (χ : ℝ → ℝ) (row : ScalesRow) {N : ℕ}
    (lval : ℝ) (i j k : Fin N) (Z : Config N) :
    0 ≤ predictionWNoJ α χ row N lval i j k Z := by
  unfold predictionWNoJ
  refine mul_nonneg (by positivity) ?_
  refine add_nonneg (Finset.sum_nonneg fun p _ => norm_nonneg _) (norm_nonneg _)


/-! ## Monotonicity and pointwise comparison of the mean rows -/

lemma predictionRowMean_nonneg {N : ℕ} (I : Finset (Fin N)) {v : Fin N → ℝ}
    (hv : ∀ k ∈ I, 0 ≤ v k) : 0 ≤ predictionRowMean I v := by
  unfold predictionRowMean
  exact mul_nonneg (by positivity) (Finset.sum_nonneg hv)

lemma predictionRowMean_le_mul {N : ℕ} (I : Finset (Fin N)) {u v : Fin N → ℝ}
    {c : ℝ} (_hc : 0 ≤ c) (h : ∑ k ∈ I, u k ≤ c * ∑ k ∈ I, v k) :
    predictionRowMean I u ≤ c * predictionRowMean I v := by
  unfold predictionRowMean
  have hfac : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  calc (1 / (N : ℝ)) * ∑ k ∈ I, u k
      ≤ (1 / (N : ℝ)) * (c * ∑ k ∈ I, v k) :=
        mul_le_mul_of_nonneg_left h hfac
    _ = c * ((1 / (N : ℝ)) * ∑ k ∈ I, v k) := by ring

lemma allRWbMean_nonneg {α T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ) (row : ScalesRow)
    {N : ℕ} (flow : IndependentVlasovFlow α T f) (s : ℝ) (i j : Fin N) (Z : Config N) :
    0 ≤ allRWbMean α χ row N flow s i j Z := by
  unfold allRWbMean
  exact predictionRowMean_nonneg _ (fun k _ => predictionWNoJ_nonneg χ row _ i j k Z)

lemma allRB0WMean_nonneg {α T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ) (row : ScalesRow)
    {N : ℕ} (flow : IndependentVlasovFlow α T f) (s : ℝ) (i j : Fin N) (Z : Config N)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) :
    0 ≤ allRB0WMean α χ row N flow s i j Z := by
  unfold allRB0WMean
  refine predictionRowMean_nonneg _ (fun k hk => ?_)
  refine predictionBStar_nonneg ?_ (fun p _ => predictionWNoJ_nonneg χ row _ i j p Z) k hk
  intro k' p' _ _
  exact predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s k' p' Z

lemma allRPowMean_nonneg {α T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ) (row : ScalesRow)
    {N : ℕ} (flow : IndependentVlasovFlow α T f) (s : ℝ) (i j : Fin N) (r : ℕ)
    (Z : Config N) (hrow : IsSignScaleRow row) (hN : 1 ≤ N) :
    0 ≤ allRPowMean α χ row N flow s i j r Z := by
  unfold allRPowMean
  refine predictionRowMean_nonneg _ (fun k hk => ?_)
  refine predictionBStar_nonneg ?_ (fun p hp => ?_) k hk
  · intro k' p' _ _
    exact predictionJ_nonneg hrow hN (Or.inr rfl) flow.Φ s k' p' Z
  · refine predictionBStarPow_nonneg ?_ (fun p _ => predictionWNoJ_nonneg χ row _ i j p Z) r p hp
    intro k' p' _ _
    exact predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s k' p' Z

lemma allRB0WMean_le_det {α T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ) (row : ScalesRow)
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N} {Z : Config N}
    {K rho0 : ℝ} (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (_hK : 0 ≤ K)
    (hrho0 : 0 ≤ rho0)
    (hrow0 : ∀ k ∈ predictionIndexSet i j,
      predictionRowSum (predictionJMatrix row N (signB row N) flow.Φ s Z)
        (predictionIndexSet i j) k ≤ rho0) :
    allRB0WMean α χ row N flow s i j Z ≤ 2 * rho0 * allRWbMean α χ row N flow s i j Z := by
  let I := predictionIndexSet i j
  let J0 : Fin N → Fin N → ℝ := predictionJMatrix row N (signB row N) flow.Φ s Z
  let Wb : Fin N → ℝ := fun p => predictionWNoJ α χ row N (signB row N) i j p Z
  have hJ0nn : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J0 k p := by
    intro k p _ _
    exact predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s k p Z
  have hJ0sym : ∀ k p, k ∈ I → p ∈ I → J0 k p = J0 p k := by
    intro k p _ _
    exact predictionJ_comm row N (signB row N) flow.Φ s k p Z
  have hWb : ∀ p ∈ I, 0 ≤ Wb p := fun p _ => predictionWNoJ_nonneg χ row _ i j p Z
  have hsum := predictionBStar_row_bound hJ0nn hJ0sym hrho0 hrow0 hWb
  have hrowMean := predictionRowMean_le_mul I (c := 2 * rho0)
    (by positivity) (by simpa [I, J0, Wb] using hsum)
  simpa [allRB0WMean, allRWbMean, I, J0, Wb] using hrowMean


lemma pow_le_self_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    x ^ m ≤ x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, pow_one]
  have hk : x ^ k ≤ 1 := pow_le_one₀ hx0 hx1
  calc x * x ^ k ≤ x * 1 := mul_le_mul_of_nonneg_left hk hx0
    _ = x := mul_one x

lemma allRPowMean_le_good {α T : ℝ} {f : ℝ → Phase → ℝ} (χ : ℝ → ℝ) (row : ScalesRow)
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N} {r : ℕ}
    {Z : Config N} {rho0 rho1 : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hr2 : 2 ≤ r)
    (hrho0 : 0 ≤ rho0) (hrho1 : 0 ≤ rho1)
    (hrow0 : ∀ k ∈ predictionIndexSet i j,
      predictionRowSum (predictionJMatrix row N (signB row N) flow.Φ s Z)
        (predictionIndexSet i j) k ≤ rho0)
    (hrow1 : ∀ k ∈ predictionIndexSet i j,
      predictionRowSum (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
        (predictionIndexSet i j) k ≤ rho1)
    (h2rho0 : 2 * rho0 ≤ 1) (hprod : 4 * rho1 * rho0 ≤ 1) :
    allRPowMean α χ row N flow s i j r Z ≤ allRB0WMean α χ row N flow s i j Z := by
  let I := predictionIndexSet i j
  let J0 : Fin N → Fin N → ℝ := predictionJMatrix row N (signB row N) flow.Φ s Z
  let J1 : Fin N → Fin N → ℝ := predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  let Wb : Fin N → ℝ := fun p => predictionWNoJ α χ row N (signB row N) i j p Z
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
    hrho0 hrho1 hrow0 hrow1 hWb (by omega : 1 ≤ r)
  have hc0 : 0 ≤ 2 * rho1 * (2 * rho0) ^ (r - 1) := by
    have : 0 ≤ 2 * rho0 := by positivity
    positivity
  have hmean := predictionRowMean_le_mul I (c := 2 * rho1 * (2 * rho0) ^ (r - 1)) hc0
    (by simpa [I, J0, J1, Wb] using hbound)
  have h2rho0_nn : 0 ≤ 2 * rho0 := by positivity
  have hpow_le : (2 * rho0) ^ (r - 1) ≤ 2 * rho0 :=
    pow_le_self_of_mem_Icc h2rho0_nn h2rho0 (by omega : 1 ≤ r - 1)
  have hfactor_le : 2 * rho1 * (2 * rho0) ^ (r - 1) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hpow_le (by positivity : (0 : ℝ) ≤ 2 * rho1)
    have heq : 2 * rho1 * (2 * rho0) = 4 * rho1 * rho0 := by ring
    linarith
  have hB0nn : 0 ≤ allRB0WMean α χ row N flow s i j Z :=
    allRB0WMean_nonneg χ row flow s i j Z hrow hN
  calc allRPowMean α χ row N flow s i j r Z
      ≤ (2 * rho1 * (2 * rho0) ^ (r - 1)) * allRB0WMean α χ row N flow s i j Z := by
        simpa [allRPowMean, allRB0WMean, I, J0, J1, Wb] using hmean
    _ ≤ 1 * allRB0WMean α χ row N flow s i j Z :=
        mul_le_mul_of_nonneg_right hfactor_le hB0nn
    _ = allRB0WMean α χ row N flow s i j Z := one_mul _


end RieszChaos.ProofsB.S10
