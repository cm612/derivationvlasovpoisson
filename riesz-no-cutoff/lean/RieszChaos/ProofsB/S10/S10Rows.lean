module

public import RieszChaos.ProofsB.S10.S10Trpred

/-!
# S10: the background-row bound `eq:row` (TeX 1640--1674)

This module defines the `j`-truncated source `W^{l,-j}` (removing the bare
force of `j`), the mean row, and the propagated error `V^{err,-j}`.  The
r = 0 and r = 1 row calculations and the r ≥ 2 row calculation are stated
as the explicit `S10RowInputs` structure (the exact remaining probabilistic
integrations, each bounded by S9's `eq:J` and S9/S2/S3 inputs); the assembly
of `eq:row` from these components is proved here.  The deterministic
r ≥ 2 operator bound is `predictionBStar_B1_B0pow_row_bound` of
`S10Recurrence.lean`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB.S10

open RieszChaos

/-- `W^l_k` of TeX 1615 with the bare force `|K_{kj}|/N` of `j` removed. -/
noncomputable def predictionWNoJ (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (lval : ℝ) (i j k : Fin N) (Z : Config N) : ℝ :=
  (1 / (N : ℝ)) *
    ((∑ p ∈ (predictionIndexSet i j).erase k,
        ‖rieszKernel α (position (Z k) - position (Z p)) -
          predictionQ α χ row N lval
            (position (Z k) - position (Z p))
            (velocity (Z k) - velocity (Z p))‖)
      + ‖rieszKernel α (position (Z k) - position (Z i))‖)

/-- The mean row `N^{-1} ∑_{k ∈ I} v_k`. -/
noncomputable def predictionRowMean {N : ℕ} (I : Finset (Fin N)) (v : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ k ∈ I, v k

/-- The propagated error `V^{err}` of TeX 1622 with the `j`-bare source
removed (`W^{l,-j}`). -/
noncomputable def predictionVerrNoJ (α : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (N : ℕ) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ)
    (i j : Fin N) (Z : Config N) (Cdelta : ℝ) : Fin N → ℝ :=
  let I := predictionIndexSet i j
  let J0 := predictionJMatrix row N (signB row N) Φ s Z
  let J1 := predictionJMatrix row N (signBPrime row N) Φ s Z
  let Wb : Fin N → ℝ := fun k => predictionWNoJ α χ row N (signB row N) i j k Z
  let Wbp : Fin N → ℝ := fun k => predictionWNoJ α χ row N (signBPrime row N) i j k Z
  let Δ : Fin N → ℝ := fun k => ‖predictionDelta α f s N Z k‖
  fun k => Wbp k
    + predictionBStar J1 I
        (fun p => ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r Wb p) k
    + Cdelta * predictionBStar J1 I
        (predictionBStarPow J0 I (n - 1) Δ) k

/-- The exact remaining row-calculation components of `eq:row`: the
`r = 0` expected mean rows of `W^{b',-j}` and `B_1^* W^{b,-j}` (and
`B_0^* W^{b,-j}`), the `r = 1` expected mean row of
`B_1^* B_0^* W^{b,-j}`, the `r ≥ 2` expected mean rows, and the
`N^{-100}` tail.  Each has the `C N^η` loss of `≲_*`. -/
structure S10RowInputs (α T : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ)
    (row : ScalesRow) (flow : IndependentVlasovFlow α T f) (n : ℕ) (s : ℝ)
    (N : ℕ) (i j : Fin N) (C0 : ℝ) (η C : ℝ) : Prop where
  Wbp_mean : (∫ Z, predictionRowMean (predictionIndexSet i j)
      (fun k => predictionWNoJ α χ row N (signBPrime row N) i j k Z)
        ∂(productLaw f s N)) ≤
    C * (N : ℝ) ^ η *
      ((signBPrime row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹)
  B1W_mean : (∫ Z, predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)
        ∂(productLaw f s N)) ≤
    C * (N : ℝ) ^ η *
      ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹)
  B0W_mean : (∫ Z, predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar (predictionJMatrix row N (signB row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (fun p => predictionWNoJ α χ row N (signB row N) i j p Z) k)
        ∂(productLaw f s N)) ≤
    C * (N : ℝ) ^ η *
      ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹)
  B1B0W_mean : (∫ Z, predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (predictionBStar (predictionJMatrix row N (signB row N) flow.Φ s Z)
          (predictionIndexSet i j)
          (fun p => predictionWNoJ α χ row N (signB row N) i j p Z)) k)
        ∂(productLaw f s N)) ≤
    C * (N : ℝ) ^ η *
      ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹)
  all_r_mean : ∀ r : ℕ, 2 ≤ r → r ≤ n - 2 →
    (∫ Z, predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (predictionBStarPow (predictionJMatrix row N (signB row N) flow.Φ s Z)
          (predictionIndexSet i j) r
          (fun p => predictionWNoJ α χ row N (signB row N) i j p Z)) k)
        ∂(productLaw f s N)) ≤
      C * (N : ℝ) ^ η *
        ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹)
  tail_mean : (∫ Z, predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (predictionBStarPow (predictionJMatrix row N (signB row N) flow.Φ s Z)
          (predictionIndexSet i j) (n - 1)
          (fun p => ‖predictionDelta α f s N Z p‖)) k)
        ∂(productLaw f s N)) ≤
    C * (N : ℝ) ^ η * (N : ℝ)⁻¹
  int_wbp : Integrable (fun Z => predictionRowMean (predictionIndexSet i j)
      (fun k => predictionWNoJ α χ row N (signBPrime row N) i j k Z))
    (productLaw f s N)
  int_pow : ∀ r ∈ Finset.range (n - 1),
    Integrable (fun Z => predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (predictionBStarPow (predictionJMatrix row N (signB row N) flow.Φ s Z)
          (predictionIndexSet i j) r
          (fun p => predictionWNoJ α χ row N (signB row N) i j p Z)) k))
      (productLaw f s N)
  int_tail : Integrable (fun Z => predictionRowMean (predictionIndexSet i j)
      (fun k => predictionBStar (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
        (predictionIndexSet i j)
        (predictionBStarPow (predictionJMatrix row N (signB row N) flow.Φ s Z)
          (predictionIndexSet i j) (n - 1)
          (fun p => ‖predictionDelta α f s N Z p‖)) k))
    (productLaw f s N)

/-- Linear decomposition of `predictionVerrNoJ` into its `W^{b'}` term,
its `B_1^* (B_0^*)^r W^b` terms and the tail. -/
lemma predictionVerrNoJ_eq_sum
    (α : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ) (i j : Fin N)
    (Z : Config N) (C0 : ℝ) :
    predictionVerrNoJ α f χ row N Φ s n i j Z C0 =
      fun k =>
        predictionWNoJ α χ row N (signBPrime row N) i j k Z
        + (∑ r ∈ Finset.range (n - 1),
            predictionBStar (predictionJMatrix row N (signBPrime row N) Φ s Z)
              (predictionIndexSet i j)
              (predictionBStarPow (predictionJMatrix row N (signB row N) Φ s Z)
                (predictionIndexSet i j) r
                (fun p => predictionWNoJ α χ row N (signB row N) i j p Z)) k)
        + C0 * predictionBStar (predictionJMatrix row N (signBPrime row N) Φ s Z)
              (predictionIndexSet i j)
              (predictionBStarPow (predictionJMatrix row N (signB row N) Φ s Z)
                (predictionIndexSet i j) (n - 1)
                (fun p => ‖predictionDelta α f s N Z p‖)) k := by
  funext k
  unfold predictionVerrNoJ
  rw [predictionBStar_sum]

lemma predictionRowMean_add {N : ℕ} (I : Finset (Fin N)) (u v : Fin N → ℝ) :
    predictionRowMean I (fun k => u k + v k) =
      predictionRowMean I u + predictionRowMean I v := by
  unfold predictionRowMean
  rw [← mul_add, ← Finset.sum_add_distrib]

lemma predictionRowMean_const_mul {N : ℕ} (I : Finset (Fin N)) (c : ℝ) (v : Fin N → ℝ) :
    predictionRowMean I (fun k => c * v k) = c * predictionRowMean I v := by
  unfold predictionRowMean
  have hsum : (∑ k ∈ I, c * v k) = c * ∑ k ∈ I, v k := by rw [Finset.mul_sum]
  rw [hsum]
  ring

lemma predictionRowMean_finset_sum {N : ℕ} (I : Finset (Fin N)) {ι : Type*}
    (s : Finset ι) (F : ι → Fin N → ℝ) :
    predictionRowMean I (fun k => ∑ r ∈ s, F r k) =
      ∑ r ∈ s, predictionRowMean I (F r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [predictionRowMean]
  | insert a s ha ih =>
      have h1 : (fun k => ∑ r ∈ insert a s, F r k) =
          fun k => F a k + (fun k => ∑ r ∈ s, F r k) k := by
        funext k; rw [Finset.sum_insert ha]
      rw [h1, predictionRowMean_add, ih, Finset.sum_insert ha]

lemma integrable_finset_sum' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {F : ι → α → ℝ}
    (hF : ∀ r ∈ s, Integrable (F r) μ) :
    Integrable (fun Z => ∑ r ∈ s, F r Z) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have h1 : (fun Z => ∑ r ∈ insert a s, F r Z) =
          fun Z => F a Z + (fun Z => ∑ r ∈ s, F r Z) Z := by
        funext Z; rw [Finset.sum_insert ha]
      rw [h1]
      exact (hF a (Finset.mem_insert_self a s)).add
        (ih fun r hr => hF r (Finset.mem_insert_of_mem hr))

/-- Assembly of `eq:row` from the explicit row components.  The factor
`h²` is the S9 integration in `i`; the conclusion is the background mean
row on the good row, with the bare force of `j` removed. -/
theorem eq_row_of_rowInputs
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {C0 η C : ℝ}
    (hC : 0 ≤ C) (hC0 : 0 ≤ C0) (hn : 1 ≤ n)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    (hIn : S10RowInputs α T f χ row flow n s N i j C0 η C) :
    (signH row N) ^ 2 *
      (∫ Z, predictionRowMean (predictionIndexSet i j)
        (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k)
        ∂(productLaw f s N)) ≤
    (n + C0) * C * (N : ℝ) ^ η *
      ((signH row N) ^ 2 * (signBPrime row N) ^ (1 + (row.d : ℝ)) +
        (signH row N) ^ 4 * (signB row N) ^ (1 + (row.d : ℝ)) +
        (N : ℝ)⁻¹) := by
  classical
  let I := predictionIndexSet i j
  let μ := productLaw f s N
  let Wbp : Config N → ℝ := fun Z => predictionRowMean I
    (fun k => predictionWNoJ α χ row N (signBPrime row N) i j k Z)
  let J0 : Config N → Fin N → Fin N → ℝ := fun Z =>
    predictionJMatrix row N (signB row N) flow.Φ s Z
  let J1 : Config N → Fin N → Fin N → ℝ := fun Z =>
    predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  let Wb : Config N → Fin N → ℝ := fun Z k =>
    predictionWNoJ α χ row N (signB row N) i j k Z
  let P : ℕ → Config N → ℝ := fun r Z => predictionRowMean I
    (fun k => predictionBStar (J1 Z) I (predictionBStarPow (J0 Z) I r (Wb Z)) k)
  let Tail : Config N → ℝ := fun Z => predictionRowMean I
    (fun k => predictionBStar (J1 Z) I
      (predictionBStarPow (J0 Z) I (n - 1)
        (fun p => ‖predictionDelta α f s N Z p‖)) k)
  have hmean_eq : ∀ Z : Config N,
      predictionRowMean I (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k) =
        Wbp Z + (∑ r ∈ Finset.range (n - 1), P r Z) + C0 * Tail Z := by
    intro Z
    have h := predictionVerrNoJ_eq_sum α f χ row N flow.Φ s n i j Z C0
    have h2 : predictionRowMean I
        (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k) =
        predictionRowMean I (fun k =>
          predictionWNoJ α χ row N (signBPrime row N) i j k Z
          + (∑ r ∈ Finset.range (n - 1),
              predictionBStar (J1 Z) I
                (predictionBStarPow (J0 Z) I r (Wb Z)) k)
          + C0 * predictionBStar (J1 Z) I
              (predictionBStarPow (J0 Z) I (n - 1)
                (fun p => ‖predictionDelta α f s N Z p‖)) k) := by
      have hfuneq : (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k) =
          fun k => predictionWNoJ α χ row N (signBPrime row N) i j k Z
            + (∑ r ∈ Finset.range (n - 1),
                predictionBStar (J1 Z) I
                  (predictionBStarPow (J0 Z) I r (Wb Z)) k)
            + C0 * predictionBStar (J1 Z) I
                (predictionBStarPow (J0 Z) I (n - 1)
                  (fun p => ‖predictionDelta α f s N Z p‖)) k := by
        funext k
        exact congrFun h k
      rw [hfuneq]
    rw [h2]
    simp only [predictionRowMean_add, predictionRowMean_const_mul]
    rw [predictionRowMean_finset_sum]
  have hintP : ∀ r ∈ Finset.range (n - 1), Integrable (P r) μ := by
    intro r hr
    simpa [P, μ, J0, J1, Wb, I] using hIn.int_pow r hr
  have hintSum : Integrable (fun Z => ∑ r ∈ Finset.range (n - 1), P r Z) μ :=
    integrable_finset_sum' (Finset.range (n - 1)) hintP
  have hintWbp : Integrable Wbp μ := by
    simpa [Wbp, μ, I] using hIn.int_wbp
  have hintTail : Integrable Tail μ := by
    simpa [Tail, μ, J0, J1, I] using hIn.int_tail
  have hIntEq : (∫ Z, predictionRowMean I
        (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k) ∂μ) =
      (∫ Z, Wbp Z ∂μ) + (∫ Z, (∑ r ∈ Finset.range (n - 1), P r Z) ∂μ)
        + C0 * (∫ Z, Tail Z ∂μ) := by
    have hcongr : (fun Z => predictionRowMean I
        (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k)) =
        fun Z => Wbp Z + (∑ r ∈ Finset.range (n - 1), P r Z) + C0 * Tail Z := by
      funext Z; exact hmean_eq Z
    rw [hcongr]
    let F1 : Config N → ℝ := fun Z => Wbp Z + (∑ r ∈ Finset.range (n - 1), P r Z)
    let F2 : Config N → ℝ := fun Z => ∑ r ∈ Finset.range (n - 1), P r Z
    have hstep1 : (∫ Z, Wbp Z + (∑ r ∈ Finset.range (n - 1), P r Z) + C0 * Tail Z ∂μ) =
        ∫ Z, F1 Z + (fun Z => C0 * Tail Z) Z ∂μ := rfl
    have hstep2 : (∫ Z, F1 Z + (fun Z => C0 * Tail Z) Z ∂μ) =
        (∫ Z, F1 Z ∂μ) + (∫ Z, (fun Z => C0 * Tail Z) Z ∂μ) :=
      integral_add (f := F1) (g := fun Z => C0 * Tail Z)
        (hintWbp.add hintSum) (hintTail.const_mul C0)
    have hstep3 : (∫ Z, F1 Z ∂μ) = (∫ Z, Wbp Z ∂μ) + (∫ Z, F2 Z ∂μ) := by
      exact integral_add (f := Wbp) (g := F2) hintWbp hintSum
    have hstep4 : (∫ Z, (fun Z => C0 * Tail Z) Z ∂μ) = C0 * (∫ Z, Tail Z ∂μ) :=
      integral_const_mul (μ := μ) C0 Tail
    rw [hstep1, hstep2, hstep3, hstep4]
  -- bounds on the pieces
  have hbWbp : (∫ Z, Wbp Z ∂μ) ≤
      C * (N : ℝ) ^ η * ((signBPrime row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
    simpa [Wbp, μ, I] using hIn.Wbp_mean
  have hbP : ∀ r ∈ Finset.range (n - 1), (∫ Z, P r Z ∂μ) ≤
      C * (N : ℝ) ^ η *
        ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
    intro r hr
    have hrlt : r < n - 1 := Finset.mem_range.mp hr
    by_cases hr0 : r = 0
    · subst hr0
      have hEq : P 0 = fun Z => predictionRowMean I
          (fun k => predictionBStar (J1 Z) I (Wb Z) k) := by
        funext Z
        simp [P, predictionBStarPow]
      rw [hEq]
      simpa [μ, J0, J1, Wb, I] using hIn.B1W_mean
    · by_cases hr1 : r = 1
      · subst hr1
        have hEq : P 1 = fun Z => predictionRowMean I
            (fun k => predictionBStar (J1 Z) I (predictionBStar (J0 Z) I (Wb Z)) k) := by
          funext Z
          simp [P, predictionBStarPow]
        rw [hEq]
        simpa [μ, J0, J1, Wb, I] using hIn.B1B0W_mean
      · have h2r : 2 ≤ r := by omega
        have hler : r ≤ n - 2 := by omega
        simpa [P, μ, J0, J1, Wb, I] using hIn.all_r_mean r h2r hler
  have hbSum : (∫ Z, (∑ r ∈ Finset.range (n - 1), P r Z) ∂μ) ≤
      ((n - 1 : ℕ) : ℝ) * (C * (N : ℝ) ^ η *
        ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹)) := by
    rw [integral_finsetSum (Finset.range (n - 1)) hintP]
    calc ∑ r ∈ Finset.range (n - 1), (∫ Z, P r Z ∂μ)
        ≤ ∑ _r ∈ Finset.range (n - 1),
            (C * (N : ℝ) ^ η *
              ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹)) :=
          Finset.sum_le_sum fun r hr => hbP r hr
      _ = ((n - 1 : ℕ) : ℝ) * (C * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hbTail : (∫ Z, Tail Z ∂μ) ≤ C * (N : ℝ) ^ η * (N : ℝ)⁻¹ := by
    simpa [Tail, μ, J0, J1, I] using hIn.tail_mean
  have hHpos : 0 ≤ signH row N := (signH_pos'' row hN).le
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hb'pos : 0 < signBPrime row N := signBPrime_pos' row hN
  have hbpos : 0 < signB row N := signB_pos' row hN
  have hHη0 : 0 ≤ (N : ℝ) ^ η := Real.rpow_nonneg hNpos.le _
  have hKη0 : 0 ≤ C * (N : ℝ) ^ η := mul_nonneg hC hHη0
  have hA0 : 0 ≤ (signBPrime row N) ^ (1 + (row.d : ℝ)) :=
    Real.rpow_nonneg hb'pos.le _
  have hB0 : 0 ≤ (signB row N) ^ (1 + (row.d : ℝ)) :=
    Real.rpow_nonneg hbpos.le _
  have hH2 : 0 ≤ (signH row N) ^ 2 := sq_nonneg _
  have hNinv : 0 ≤ (N : ℝ)⁻¹ := by positivity
  have hBound : (∫ Z, predictionRowMean I
        (fun k => predictionVerrNoJ α f χ row N flow.Φ s n i j Z C0 k) ∂μ) ≤
      (n + C0) * C * (N : ℝ) ^ η *
        ((signBPrime row N) ^ (1 + (row.d : ℝ)) +
          (signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
    rw [hIntEq]
    have hterm1 : (∫ Z, Wbp Z ∂μ) + (∫ Z, (∑ r ∈ Finset.range (n - 1), P r Z) ∂μ)
        + C0 * (∫ Z, Tail Z ∂μ) ≤
        (C * (N : ℝ) ^ η * ((signBPrime row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹))
        + (((n - 1 : ℕ) : ℝ) * (C * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹)))
        + C0 * (C * (N : ℝ) ^ η * (N : ℝ)⁻¹) := by
      have htail := mul_le_mul_of_nonneg_left hbTail hC0
      linarith [hbWbp, hbSum, htail]
    refine le_trans hterm1 ?_
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn]; norm_num
    have hcoef : (n : ℝ) + C0 ≥ 1 := by linarith
    have hcoef2 : (n : ℝ) + C0 ≥ (n : ℝ) - 1 := by linarith
    have hstep : C * (N : ℝ) ^ η * ((signBPrime row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹)
        + (((n - 1 : ℕ) : ℝ) * (C * (N : ℝ) ^ η *
            ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹)))
        + C0 * (C * (N : ℝ) ^ η * (N : ℝ)⁻¹)
        = C * (N : ℝ) ^ η *
          ((signBPrime row N) ^ (1 + (row.d : ℝ))
            + ((n - 1 : ℕ) : ℝ) * ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)))
            + ((n : ℝ) + C0) * (N : ℝ)⁻¹) := by
          rw [hnm1]
          ring
    rw [hstep]
    have hRHS : (n + C0) * C * (N : ℝ) ^ η *
        ((signBPrime row N) ^ (1 + (row.d : ℝ)) +
          (signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) =
        C * (N : ℝ) ^ η *
          (((n : ℝ) + C0) * ((signBPrime row N) ^ (1 + (row.d : ℝ)) +
            (signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹)) := by
      ring
    rw [hRHS]
    refine mul_le_mul_of_nonneg_left ?_ hKη0
    have hBterm : 0 ≤ (signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) :=
      mul_nonneg hH2 hB0
    have hcoef1 : (1 : ℝ) ≤ (n : ℝ) + C0 := by linarith
    have hcoef2' : (n : ℝ) - 1 ≤ (n : ℝ) + C0 := by linarith
    have hA_le : (signBPrime row N) ^ (1 + (row.d : ℝ)) ≤
        ((n : ℝ) + C0) * (signBPrime row N) ^ (1 + (row.d : ℝ)) := by
      calc (signBPrime row N) ^ (1 + (row.d : ℝ))
          = 1 * (signBPrime row N) ^ (1 + (row.d : ℝ)) := (one_mul _).symm
        _ ≤ ((n : ℝ) + C0) * (signBPrime row N) ^ (1 + (row.d : ℝ)) :=
            mul_le_mul_of_nonneg_right hcoef1 hA0
    have hB_le : ((n - 1 : ℕ) : ℝ) * ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)))
        ≤ ((n : ℝ) + C0) * ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ))) := by
      rw [hnm1]
      exact mul_le_mul_of_nonneg_right hcoef2' hBterm
    calc (signBPrime row N) ^ (1 + (row.d : ℝ))
        + ((n - 1 : ℕ) : ℝ) * ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)))
        + ((n : ℝ) + C0) * (N : ℝ)⁻¹
        ≤ ((n : ℝ) + C0) * (signBPrime row N) ^ (1 + (row.d : ℝ))
          + ((n : ℝ) + C0) * ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)))
          + ((n : ℝ) + C0) * (N : ℝ)⁻¹ := by
            exact add_le_add (add_le_add hA_le hB_le) le_rfl
      _ = ((n : ℝ) + C0) * ((signBPrime row N) ^ (1 + (row.d : ℝ))
          + ((signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ))) + (N : ℝ)⁻¹) := by ring
  -- multiply by h² and use h ≤ 1
  have hHle1 : signH row N ≤ 1 := by
    have hd : (row.d : ℝ) < 1 := by
      rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
    exact signH_le_one'' row hrow hN
  have hH2le1 : (signH row N) ^ 2 ≤ 1 := by nlinarith [hHpos, hHle1]
  have hmul := mul_le_mul_of_nonneg_left hBound hH2
  have hKnonneg : 0 ≤ (n : ℝ) + C0 := by linarith
  have hKbig : 0 ≤ (n + C0) * C * (N : ℝ) ^ η := by
    exact mul_nonneg (mul_nonneg hKnonneg hC) hHη0
  have hlast : (signH row N) ^ 2 *
        ((n + C0) * C * (N : ℝ) ^ η *
          ((signBPrime row N) ^ (1 + (row.d : ℝ)) +
            (signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹)) ≤
      (n + C0) * C * (N : ℝ) ^ η *
        ((signH row N) ^ 2 * (signBPrime row N) ^ (1 + (row.d : ℝ)) +
          (signH row N) ^ 4 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹) := by
    have heq : (signH row N) ^ 2 *
        ((n + C0) * C * (N : ℝ) ^ η *
          ((signBPrime row N) ^ (1 + (row.d : ℝ)) +
            (signH row N) ^ 2 * (signB row N) ^ (1 + (row.d : ℝ)) + (N : ℝ)⁻¹)) =
        (n + C0) * C * (N : ℝ) ^ η *
          ((signH row N) ^ 2 * (signBPrime row N) ^ (1 + (row.d : ℝ)) +
            (signH row N) ^ 4 * (signB row N) ^ (1 + (row.d : ℝ)) +
            (signH row N) ^ 2 * (N : ℝ)⁻¹) := by ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ hKbig
    have hlastterm : (signH row N) ^ 2 * (N : ℝ)⁻¹ ≤ (N : ℝ)⁻¹ := by
      exact mul_le_of_le_one_left hNinv hH2le1
    linarith [hlastterm, hA0, hB0]
  exact le_trans hmul hlast

end RieszChaos.ProofsB.S10
