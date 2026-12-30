module

public import RieszChaos.ProofsB.S5.SharpScale.SharpRemainderMoment
public import RieszChaos.ProofsB.S5.Additive.AdditiveAudit
public import RieszChaos.ProofsB.S10.AllR.S10AllRCore
public import RieszChaos.ProofsB.S3.GoodInputsS2
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Bad-event bounds for propagated additive remainders

This file supplies the analytic core which was previously only in the
scale ledger:

* an elementary `L²`-moment bad-event integral bound (Young inequality,
  avoiding any `MemLp` interface);
* deterministic global (`PredictionGood`-complement) propagation bounds
  for the additive remainder `B_1^* (B_0^*)^{n-1} R`;
* corresponding pointwise good-event bounds;
* measurability of the propagated remainder row mean;
* the unconditional bad-event integral estimate for the two sharp
  canonical remainder families
  `C2*signH*(1+|v_p|)` and `C2*(1+signH*|v_p|)`.

No fixed power of `N` is lost: the bad-event probability is used with an
arbitrary exponent `D` from `prediction_good_probability`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.S5Additive

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## A general bad-event integral bound from an `L²` moment -/

/-- If `f ≥ 0`, `∫ f² ≤ M` and `μ(B) ≤ δ`, then for every `A > 0`,
`∫_B f ≤ M/(2A) + A δ / 2`.  This is Young's inequality with parameters
`p = q = 2`; it avoids having to construct a `MemLp` witness. -/
lemma setIntegral_le_of_sq_moment
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Set Ω} (hB : MeasurableSet B) {f : Ω → ℝ}
    (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hint2 : Integrable (fun x => (f x) ^ 2) μ)
    {M δ A : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hA : 0 < A)
    (hmoment : (∫ x, (f x) ^ 2 ∂μ) ≤ M)
    (hprob : μ.real B ≤ δ) :
    (∫ x in B, f x ∂μ) ≤ M / (2 * A) + A * δ / 2 := by
  have hpoint : ∀ x : Ω, f x ≤ (1 / (2 * A)) * (f x) ^ 2 + A / 2 := by
    intro x
    have hsq : 0 ≤ (f x - A) ^ 2 := sq_nonneg _
    have h2A : 0 < 2 * A := by positivity
    have h : 2 * A * f x ≤ (f x) ^ 2 + A ^ 2 := by nlinarith
    have hdiv := div_le_div_of_nonneg_right h h2A.le
    have hcancel : (2 * A * f x) / (2 * A) = f x := by field_simp [hA.ne']
    have hfield : ((f x) ^ 2 + A ^ 2) / (2 * A) =
        (1 / (2 * A)) * (f x) ^ 2 + A / 2 := by
      field_simp [hA.ne']
    rw [hfield, hcancel] at hdiv
    exact hdiv
  have hsq_part : Integrable (fun x : Ω => (1 / (2 * A)) * (f x) ^ 2) μ :=
    hint2.const_mul (1 / (2 * A))
  have hconst_part : Integrable (fun _ : Ω => A / 2) μ := integrable_const (A / 2)
  have hdom : Integrable (fun x : Ω => (1 / (2 * A)) * (f x) ^ 2 + A / 2) μ :=
    hsq_part.add hconst_part
  have hf_int : Integrable f μ := by
    refine hdom.mono' hf_meas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn x)]
    exact hpoint x
  have hmono : (∫ x in B, f x ∂μ) ≤
      ∫ x in B, ((1 / (2 * A)) * (f x) ^ 2 + A / 2) ∂μ := by
    refine setIntegral_mono_on hf_int.integrableOn hdom.integrableOn hB ?_
    intro x _
    exact hpoint x
  have hsplit : (∫ x in B, ((1 / (2 * A)) * (f x) ^ 2 + A / 2) ∂μ) =
      (1 / (2 * A)) * (∫ x in B, (f x) ^ 2 ∂μ) + (A / 2) * μ.real B := by
    rw [integral_add hsq_part.integrableOn hconst_part.integrableOn]
    rw [integral_const_mul]
    rw [setIntegral_const, smul_eq_mul]
    ring
  have hSetSq : (∫ x in B, (f x) ^ 2 ∂μ) ≤ ∫ x, (f x) ^ 2 ∂μ :=
    setIntegral_le_integral hint2 (Filter.Eventually.of_forall fun x => sq_nonneg _)
  have hcoef1 : 0 ≤ 1 / (2 * A) := by positivity
  have hcoef2 : 0 ≤ A / 2 := by positivity
  calc (∫ x in B, f x ∂μ)
      ≤ ∫ x in B, ((1 / (2 * A)) * (f x) ^ 2 + A / 2) ∂μ := hmono
    _ = (1 / (2 * A)) * (∫ x in B, (f x) ^ 2 ∂μ) + (A / 2) * μ.real B := hsplit
    _ ≤ (1 / (2 * A)) * M + (A / 2) * δ := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_left (le_trans hSetSq hmoment) hcoef1
        · exact mul_le_mul_of_nonneg_left hprob hcoef2
    _ = M / (2 * A) + A * δ / 2 := by field_simp [hA.ne']

/-! ## The propagated remainder vector and its mean row -/

/-- The propagated additive remainder vector `B_1^* (B_0^*)^{n-1} R`
at a fixed configuration `Z`. -/
noncomputable def sharpPropRemainderVector
    (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) (s : ℝ) {N : ℕ} (i j : Fin N) (n : ℕ)
    (R : Fin N → ℝ) (Z : Config N) : Fin N → ℝ :=
  let I := predictionIndexSet i j
  let J0 : Fin N → Fin N → ℝ := predictionJMatrix row N (signB row N) flow.Φ s Z
  let J1 : Fin N → Fin N → ℝ := predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  fun k => predictionBStar J1 I (predictionBStarPow J0 I (n - 1) R) k

/-- The row mean of the propagated additive remainder. -/
noncomputable def sharpPropRemainderMean
    (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) (s : ℝ) {N : ℕ} (i j : Fin N) (n : ℕ)
    (R : Fin N → ℝ) (Z : Config N) : ℝ :=
  predictionRowMean (predictionIndexSet i j)
    (sharpPropRemainderVector α (row := row) flow s (n := n) i j R Z)

lemma sharpPropRemainderVector_nonneg
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N} {n : ℕ}
    {R : Fin N → ℝ} {Z : Config N}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    (hR : ∀ p ∈ predictionIndexSet i j, 0 ≤ R p) :
    ∀ k ∈ predictionIndexSet i j,
      0 ≤ sharpPropRemainderVector α (row := row) flow s (n := n) i j R Z k := by
  let I := predictionIndexSet i j
  let J0 : Fin N → Fin N → ℝ := predictionJMatrix row N (signB row N) flow.Φ s Z
  let J1 : Fin N → Fin N → ℝ := predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  have hJ0nn : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J0 k p := by
    intro k p _ _
    exact RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s k p Z
  have hJ1nn : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J1 k p := by
    intro k p _ _
    exact RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inr rfl) flow.Φ s k p Z
  intro k hk
  exact predictionBStar_nonneg hJ1nn
    (predictionBStarPow_nonneg hJ0nn hR (n - 1)) k hk

lemma sharpPropRemainderMean_nonneg
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N} {n : ℕ}
    {R : Fin N → ℝ} {Z : Config N}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    (hR : ∀ p ∈ predictionIndexSet i j, 0 ≤ R p) :
    0 ≤ sharpPropRemainderMean α (row := row) flow s (n := n) i j R Z := by
  unfold sharpPropRemainderMean predictionRowMean
  refine mul_nonneg (by positivity) ?_
  refine Finset.sum_nonneg fun k hk => ?_
  exact sharpPropRemainderVector_nonneg (row := row) hrow hN hR k hk

/-- Measurability of the propagated remainder vector when `R(Z,p)` is
measurable in `Z` for every `p`. -/
lemma measurable_sharpPropRemainderVector
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) (s : ℝ) {N : ℕ} (hN : 1 ≤ N)
    {i j : Fin N} {n : ℕ} {R : Config N → Fin N → ℝ}
    (hRmeas : ∀ p : Fin N, Measurable (fun Z : Config N => R Z p)) :
    ∀ k : Fin N, Measurable (fun Z : Config N =>
      sharpPropRemainderVector α (row := row) flow s (n := n) i j (R Z) Z k) := by
  have hJ0 : ∀ k p : Fin N, Measurable (fun Z : Config N =>
      predictionJMatrix row N (signB row N) flow.Φ s Z k p) :=
    fun k p => measurable_predictionJMatrix_Z (α := α) (T := T) (f := f)
      flow s (row := row) hN (signB_pos' row hN) k p
  have hJ1 : ∀ k p : Fin N, Measurable (fun Z : Config N =>
      predictionJMatrix row N (signBPrime row N) flow.Φ s Z k p) :=
    fun k p => measurable_predictionJMatrix_Z (α := α) (T := T) (f := f)
      flow s (row := row) hN (signBPrime_pos' row hN) k p
  have hpow := measurable_predictionBStarPow_Z (I := predictionIndexSet i j)
    (J := fun Z : Config N => predictionJMatrix row N (signB row N) flow.Φ s Z)
    (v := R) hJ0 hRmeas (n - 1)
  intro k
  exact measurable_predictionBStar_Z (I := predictionIndexSet i j)
    (J := fun Z : Config N => predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
    (v := fun Z p => predictionBStarPow
      (predictionJMatrix row N (signB row N) flow.Φ s Z)
      (predictionIndexSet i j) (n - 1) (R Z) p) hJ1 hpow k

/-- Measurability of the propagated remainder row mean. -/
lemma measurable_sharpPropRemainderMean
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) (s : ℝ) {N : ℕ} (hN : 1 ≤ N)
    {i j : Fin N} {n : ℕ} {R : Config N → Fin N → ℝ}
    (hRmeas : ∀ p : Fin N, Measurable (fun Z : Config N => R Z p)) :
    Measurable (fun Z : Config N =>
      sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z) := by
  unfold sharpPropRemainderMean predictionRowMean
  refine measurable_const.mul (Finset.measurable_sum _ fun k _ => ?_)
  exact measurable_sharpPropRemainderVector (row := row) flow s hN hRmeas k

/-! ## Deterministic good- and bad-event row-mean bounds -/

/-- Good-event row-mean bound for an arbitrary nonnegative remainder vector
`R`, with the exact row-sum constants from `PredictionGood`. -/
lemma sharpPropRemainderMean_le_good
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N}
    {Z : Config N} {C K : ℝ} {n : ℕ}
    (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hgood : PredictionGood C α T f χ flow s N Z)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hKH : ∀ (lval : ℝ), IsS2Radius row N lval → ∀ k p : Fin N,
      RieszChaos.ProofsB.S10.predictionJ row N lval flow.Φ s k p Z ≤
        K * predictionH row N lval flow.Φ s k p Z)
    (R : Fin N → ℝ) (hR : ∀ p ∈ predictionIndexSet i j, 0 ≤ R p) :
    sharpPropRemainderMean α (row := row) flow s (n := n) i j R Z ≤
      2 * (K * (C * predictionTarget row N 1)) *
        (2 * (K * (C * predictionTarget row N 0))) ^ (n - 1) *
          (∑ p ∈ predictionIndexSet i j, R p) := by
  let I := predictionIndexSet i j
  let coeff : ℝ := 2 * (K * (C * predictionTarget row N 1)) *
        (2 * (K * (C * predictionTarget row N 0))) ^ (n - 1)
  let S : ℝ := ∑ p ∈ I, R p
  have hcoeff0 : 0 ≤ coeff := by
    dsimp [coeff]
    have h0 : 0 ≤ predictionTarget row N 0 := (predictionTarget_pos row hrow hN 0).le
    have h1 : 0 ≤ predictionTarget row N 1 := (predictionTarget_pos row hrow hN 1).le
    refine mul_nonneg ?_ (pow_nonneg ?_ _)
    · exact mul_nonneg (by norm_num) (mul_nonneg hK (mul_nonneg hC h1))
    · exact mul_nonneg (by norm_num) (mul_nonneg hK (mul_nonneg hC h0))
  have hS0 : 0 ≤ S := Finset.sum_nonneg hR
  have hterm : ∀ k ∈ I,
      sharpPropRemainderVector α (row := row) flow s (n := n) i j R Z k ≤ coeff * S := by
    intro k hk
    exact propagatedRemainder_good_le (C := C) (K := K) hC hK hgood hrow hN n hn
      hKH R hR hk
  have hsum_le : ∑ k ∈ I, sharpPropRemainderVector α (row := row) flow s
        (n := n) i j R Z k ≤ (N : ℝ) * (coeff * S) := by
    calc ∑ k ∈ I, sharpPropRemainderVector α (row := row) flow s
          (n := n) i j R Z k
        ≤ ∑ k ∈ I, coeff * S := Finset.sum_le_sum hterm
      _ = (I.card : ℝ) * (coeff * S) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (coeff * S) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hcoeff0 hS0)
          have hcard : I.card ≤ N := by
            simpa using Finset.card_le_univ I
          exact_mod_cast hcard
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  unfold sharpPropRemainderMean predictionRowMean
  calc (1 / (N : ℝ)) * ∑ k ∈ I, sharpPropRemainderVector α (row := row) flow s
        (n := n) i j R Z k
      ≤ (1 / (N : ℝ)) * ((N : ℝ) * (coeff * S)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = coeff * S := by field_simp [hNpos.ne']
    _ = 2 * (K * (C * predictionTarget row N 1)) *
          (2 * (K * (C * predictionTarget row N 0))) ^ (n - 1) *
            (∑ p ∈ predictionIndexSet i j, R p) := by rfl

/-- Global deterministic row-mean bound, without any good event. -/
lemma sharpPropRemainderMean_le_bad
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N}
    {Z : Config N} {n : ℕ}
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hs : s ∈ Set.Icc (0 : ℝ) T)
    (R : Fin N → ℝ) (hR : ∀ p ∈ predictionIndexSet i j, 0 ≤ R p) :
    sharpPropRemainderMean α (row := row) flow s (n := n) i j R Z ≤
      ((1 + 4 * 65 : ℝ) ^ n * (N : ℝ) ^ (allRBadExp row * (n : ℝ))) *
        (∑ p ∈ predictionIndexSet i j, R p) := by
  let I := predictionIndexSet i j
  let J0 : Fin N → Fin N → ℝ := predictionJMatrix row N (signB row N) flow.Φ s Z
  let J1 : Fin N → Fin N → ℝ := predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  let S : ℝ := ∑ p ∈ I, R p
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hS0 : 0 ≤ S := Finset.sum_nonneg hR
  have hdet0 : ∀ k ∈ I,
      predictionRowSum J0 I k ≤ 65 * (signH row N) ^ 2 *
        (1 + (signB row N) ^ (-3 + (row.d : ℝ))) := by
    intro k hk
    exact predictionRowSum_J_le_det (row := row) (α := α) (T := T) (f := f)
      (flow := flow) (s := s) (N := N) (Z := Z) hrow hN (by norm_num : (0 : ℝ) ≤ 65)
      (signB_pos' row hN) (signB_le_signH row hrow hN)
      (fun k' p' => predictionJ_le_predictionH_65 (Z := Z) hframe hrow hN hs
        (Or.inl rfl) k' p') I k
  have hdet1 : ∀ k ∈ I,
      predictionRowSum J1 I k ≤ 65 * (signH row N) ^ 2 *
        (1 + (signBPrime row N) ^ (-3 + (row.d : ℝ))) := by
    intro k hk
    exact predictionRowSum_J_le_det (row := row) (α := α) (T := T) (f := f)
      (flow := flow) (s := s) (N := N) (Z := Z) hrow hN (by norm_num : (0 : ℝ) ≤ 65)
      (signBPrime_pos' row hN) (signBPrime_le_signH row hrow hN)
      (fun k' p' => predictionJ_le_predictionH_65 (Z := Z) hframe hrow hN hs
        (Or.inr rfl) k' p') I k
  let rho0d : ℝ := 65 * (signH row N) ^ 2 *
    (1 + (signB row N) ^ (-3 + (row.d : ℝ)))
  let rho1d : ℝ := 65 * (signH row N) ^ 2 *
    (1 + (signBPrime row N) ^ (-3 + (row.d : ℝ)))
  have hrho0 : 0 ≤ rho0d := by
    dsimp [rho0d]
    have := Real.rpow_nonneg (signB_pos' row hN).le (-3 + (row.d : ℝ))
    positivity
  have hrho1 : 0 ≤ rho1d := by
    dsimp [rho1d]
    have := Real.rpow_nonneg (signBPrime_pos' row hN).le (-3 + (row.d : ℝ))
    positivity
  have hrow0' : ∀ k ∈ I, predictionRowSum J0 I k ≤ rho0d := by
    simpa [I, J0, rho0d] using hdet0
  have hrow1' : ∀ k ∈ I, predictionRowSum J1 I k ≤ rho1d := by
    simpa [I, J1, rho1d] using hdet1
  have hJ0nn : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J0 k p := by
    intro k p _ _
    exact RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s k p Z
  have hJ1nn : ∀ k p, k ∈ I → p ∈ I → 0 ≤ J1 k p := by
    intro k p _ _
    exact RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inr rfl) flow.Φ s k p Z
  have hbound : ∀ k ∈ I,
      sharpPropRemainderVector α (row := row) flow s (n := n) i j R Z k ≤
        2 * rho1d * (2 * rho0d) ^ (n - 1) * S := by
    intro k hk
    exact propagatedRemainder_le_sum hJ0nn hJ1nn hrho0 hrho1 hrow0' hrow1' hR
      (n - 1) hk
  -- Compare the coefficient with the global polynomial factor.
  have hrho0_le : 2 * rho0d ≤ 4 * 65 * (N : ℝ) ^ (allRBadExp row) := by
    have h := signH_sq_mul_le_rpow row hrow hN
    have hmul := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 65)
    dsimp [rho0d]
    linarith
  have hrho1_le : 2 * rho1d ≤ 4 * 65 * (N : ℝ) ^ (allRBadExp row) := by
    have h := signH_sq_mul_le_rpow_prime row hrow hN
    have hmul := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 65)
    dsimp [rho1d]
    linarith
  let x : ℝ := 1 + 4 * 65 * (N : ℝ) ^ (allRBadExp row)
  have hx1 : 1 ≤ x := by
    have hE0 : 0 ≤ allRBadExp row := allRBadExp_nonneg row
    have hNpow : 0 ≤ (N : ℝ) ^ (allRBadExp row) := Real.rpow_nonneg hNpos.le _
    dsimp [x]; linarith
  have h2rho0_nn : 0 ≤ 2 * rho0d := by positivity
  have h2rho1_nn : 0 ≤ 2 * rho1d := by positivity
  have hx_le0 : 2 * rho0d ≤ x := by
    have h0 : 0 ≤ 4 * 65 * (N : ℝ) ^ (allRBadExp row) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg hNpos.le _)
    dsimp [x]; linarith
  have hx_le1 : 2 * rho1d ≤ x := by
    have h0 : 0 ≤ 4 * 65 * (N : ℝ) ^ (allRBadExp row) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg hNpos.le _)
    dsimp [x]; linarith
  have hpow_le : (2 * rho0d) ^ (n - 1) ≤ x ^ (n - 1) :=
    pow_le_pow_left₀ h2rho0_nn hx_le0 _
  have hcoef : 2 * rho1d * (2 * rho0d) ^ (n - 1) ≤ x ^ n := by
    have hx0 : 0 ≤ x := by linarith
    have hmul := mul_le_mul hpow_le hx_le1 h2rho1_nn (pow_nonneg hx0 (n - 1))
    calc 2 * rho1d * (2 * rho0d) ^ (n - 1)
        = (2 * rho0d) ^ (n - 1) * (2 * rho1d) := by ring
      _ ≤ x ^ (n - 1) * x := hmul
      _ = x ^ n := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hx_bound : x ≤ (1 + 4 * 65 : ℝ) * (N : ℝ) ^ (allRBadExp row) := by
    have hE0 : 0 ≤ allRBadExp row := allRBadExp_nonneg row
    have hNpow : 1 ≤ (N : ℝ) ^ (allRBadExp row) := Real.one_le_rpow hN1 hE0
    dsimp [x]
    nlinarith
  have hxpow : x ^ n ≤
      (1 + 4 * 65 : ℝ) ^ n * (N : ℝ) ^ (allRBadExp row * (n : ℝ)) := by
    have hx0 : 0 ≤ x := by linarith
    calc x ^ n ≤ ((1 + 4 * 65 : ℝ) * (N : ℝ) ^ (allRBadExp row)) ^ n :=
          pow_le_pow_left₀ hx0 hx_bound _
      _ = (1 + 4 * 65 : ℝ) ^ n * ((N : ℝ) ^ (allRBadExp row)) ^ n := by rw [mul_pow]
      _ = (1 + 4 * 65 : ℝ) ^ n *
            (N : ℝ) ^ (allRBadExp row * (n : ℝ)) := by
          congr 1
          rw [← Real.rpow_natCast ((N : ℝ) ^ (allRBadExp row)) n,
            Real.rpow_mul hNpos.le]
  have hcoef' : 2 * rho1d * (2 * rho0d) ^ (n - 1) ≤
      (1 + 4 * 65 : ℝ) ^ n * (N : ℝ) ^ (allRBadExp row * (n : ℝ)) :=
    le_trans hcoef hxpow
  have hvec_le : ∀ k ∈ I,
      sharpPropRemainderVector α (row := row) flow s (n := n) i j R Z k ≤
        ((1 + 4 * 65 : ℝ) ^ n * (N : ℝ) ^ (allRBadExp row * (n : ℝ))) * S := by
    intro k hk
    exact le_trans (hbound k hk)
      (mul_le_mul_of_nonneg_right hcoef' hS0)
  have hsum_le : ∑ k ∈ I, sharpPropRemainderVector α (row := row) flow s
        (n := n) i j R Z k ≤
      (N : ℝ) * (((1 + 4 * 65 : ℝ) ^ n *
        (N : ℝ) ^ (allRBadExp row * (n : ℝ))) * S) := by
    calc ∑ k ∈ I, sharpPropRemainderVector α (row := row) flow s
          (n := n) i j R Z k
        ≤ ∑ k ∈ I, ((1 + 4 * 65 : ℝ) ^ n *
            (N : ℝ) ^ (allRBadExp row * (n : ℝ))) * S := Finset.sum_le_sum hvec_le
      _ = (I.card : ℝ) * (((1 + 4 * 65 : ℝ) ^ n *
            (N : ℝ) ^ (allRBadExp row * (n : ℝ))) * S) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (((1 + 4 * 65 : ℝ) ^ n *
            (N : ℝ) ^ (allRBadExp row * (n : ℝ))) * S) := by
          refine mul_le_mul_of_nonneg_right ?_ ?_
          · have hcard : I.card ≤ N := by
              simpa using Finset.card_le_univ I
            exact_mod_cast hcard
          · exact mul_nonneg (by positivity) hS0
  have hNpos' : (0 : ℝ) < (N : ℝ) := hNpos
  unfold sharpPropRemainderMean predictionRowMean
  calc (1 / (N : ℝ)) * ∑ k ∈ I, sharpPropRemainderVector α (row := row) flow s
        (n := n) i j R Z k
      ≤ (1 / (N : ℝ)) * ((N : ℝ) * (((1 + 4 * 65 : ℝ) ^ n *
          (N : ℝ) ^ (allRBadExp row * (n : ℝ))) * S)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((1 + 4 * 65 : ℝ) ^ n * (N : ℝ) ^ (allRBadExp row * (n : ℝ))) * S := by
        field_simp [hNpos'.ne']
    _ = ((1 + 4 * 65 : ℝ) ^ n * (N : ℝ) ^ (allRBadExp row * (n : ℝ))) *
          (∑ p ∈ predictionIndexSet i j, R p) := by rfl

end RieszChaos.ProofsB.S5Additive
