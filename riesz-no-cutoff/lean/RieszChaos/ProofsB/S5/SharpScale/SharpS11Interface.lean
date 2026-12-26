module

public import RieszChaos.ProofsB.S5.SharpScale.SharpUnconditionalTime
public import RieszChaos.ProofsB.S11Inputs
public import RieszChaos.ProofsB.S10.R0.S10RowsR0Aux

/-!
# S11 `m1_unweighted` interface for the propagated additive remainder

The additive remainder contributes the soft term
`∑_k J^b_{ik} [B_1^*(B_0^*)^{n-1} R]_k` to the tested-row background.
This file proves that this term is measurable, nonnegative, invariant
under updating the omitted coordinate `j` (for `i ≠ j`), and integrable;
hence any live `S11Input.m1_unweighted` field applies to it directly.
The exact update invariance of the propagated vector is proved first.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.S5Additive

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

/-! ## Updating the omitted coordinate `j` -/

lemma predictionJMatrix_update_of_ne
    {N : ℕ} (row : ScalesRow) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (j : Fin N) (W : Config N) (z : Phase)
    {k p : Fin N} (hk : k ≠ j) (hp : p ≠ j) :
    predictionJMatrix row N lval Φ s (Function.update W j z) k p =
      predictionJMatrix row N lval Φ s W k p := by
  unfold predictionJMatrix RieszChaos.ProofsB.S10.predictionJ
  by_cases hkp : k = p
  · simp [hkp]
  · simp only [ite_eq_right hkp]
    rw [Function.update_of_ne hk, Function.update_of_ne hp]

lemma predictionBStar_update_of_ne
    {N : ℕ} {I : Finset (Fin N)} {j : Fin N} (W : Config N) (z : Phase)
    {J : Config N → Fin N → Fin N → ℝ} {v : Config N → Fin N → ℝ}
    (hJ : ∀ k p, k ∈ I → p ∈ I →
      J (Function.update W j z) k p = J W k p)
    (hv : ∀ p, p ∈ I → v (Function.update W j z) p = v W p)
    {k : Fin N} (hk : k ∈ I) :
    predictionBStar (J (Function.update W j z)) I (v (Function.update W j z)) k =
      predictionBStar (J W) I (v W) k := by
  unfold predictionBStar
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [hJ k p hk hp, hv k hk, hv p hp]

lemma predictionBStarPow_update_of_ne
    {N : ℕ} {I : Finset (Fin N)} {j : Fin N} (W : Config N) (z : Phase)
    {J : Config N → Fin N → Fin N → ℝ} {v : Config N → Fin N → ℝ}
    (hJ : ∀ k p, k ∈ I → p ∈ I →
      J (Function.update W j z) k p = J W k p)
    (hv : ∀ p, p ∈ I → v (Function.update W j z) p = v W p)
    (r : ℕ) :
    ∀ k, k ∈ I →
      predictionBStarPow (J (Function.update W j z)) I r
          (v (Function.update W j z)) k =
        predictionBStarPow (J W) I r (v W) k := by
  induction r with
  | zero =>
      intro k hk
      simpa [predictionBStarPow] using hv k hk
  | succ r ih =>
      intro k hk
      let v' : Config N → Fin N → ℝ := fun Z =>
        predictionBStarPow (J Z) I r (v Z)
      have hv' : ∀ p, p ∈ I → v' (Function.update W j z) p = v' W p :=
        fun p hp => ih p hp
      have hb := predictionBStar_update_of_ne (I := I) (J := J) (v := v') W z hJ hv' hk
      simpa [v', predictionBStarPow] using hb

lemma sharpPropRemainderVector_update_of_ne
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N} {n : ℕ}
    (W : Config N) (z : Phase) (R : Config N → Fin N → ℝ)
    (hRupd : ∀ p, p ∈ predictionIndexSet i j →
      R (Function.update W j z) p = R W p)
    {k : Fin N} (hk : k ∈ predictionIndexSet i j) :
    sharpPropRemainderVector α (row := row) flow s (n := n) i j
        (R (Function.update W j z)) (Function.update W j z) k =
      sharpPropRemainderVector α (row := row) flow s (n := n) i j (R W) W k := by
  let I := predictionIndexSet i j
  let J0 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signB row N) flow.Φ s Z
  let J1 : Config N → Fin N → Fin N → ℝ :=
    fun Z => predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  have hJ0 : ∀ k' p', k' ∈ I → p' ∈ I →
      J0 (Function.update W j z) k' p' = J0 W k' p' := by
    intro k' p' hk' hp'
    exact predictionJMatrix_update_of_ne row (signB row N) flow.Φ s j W z
      (mem_predictionIndexSet.mp hk').2 (mem_predictionIndexSet.mp hp').2
  have hJ1 : ∀ k' p', k' ∈ I → p' ∈ I →
      J1 (Function.update W j z) k' p' = J1 W k' p' := by
    intro k' p' hk' hp'
    exact predictionJMatrix_update_of_ne row (signBPrime row N) flow.Φ s j W z
      (mem_predictionIndexSet.mp hk').2 (mem_predictionIndexSet.mp hp').2
  have hpow := predictionBStarPow_update_of_ne (I := I) (J := J0) (v := R) W z hJ0 hRupd (n - 1)
  let v0 : Config N → Fin N → ℝ := fun Z =>
    predictionBStarPow (J0 Z) I (n - 1) (R Z)
  have hv0 : ∀ p, p ∈ I → v0 (Function.update W j z) p = v0 W p :=
    fun p hp => hpow p hp
  have hb := predictionBStar_update_of_ne (I := I) (J := J1) (v := v0) W z hJ1 hv0 hk
  simpa [sharpPropRemainderVector, J0, J1, v0] using hb

/-! ## The soft background term from the propagated remainder -/

/-- The soft (`j`-independent for `i ≠ j`) contribution of the additive
remainder to the tested-row background:
`∑_{k ∈ I} J^b_{ik} [B_1^*(B_0^*)^{n-1} R]_k`. -/
noncomputable def sharpSoftRemainder
    (α : ℝ) {T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) (s : ℝ) {N : ℕ} (i j : Fin N) (n : ℕ)
    (R : Fin N → ℝ) (Z : Config N) : ℝ :=
  ∑ k ∈ predictionIndexSet i j,
    RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
      sharpPropRemainderVector α (row := row) flow s (n := n) i j R Z k

lemma measurable_sharpSoftRemainder
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T f) (s : ℝ) {N : ℕ} (hN : 1 ≤ N)
    {i j : Fin N} {n : ℕ} {R : Config N → Fin N → ℝ}
    (hRmeas : ∀ p : Fin N, Measurable (fun Z : Config N => R Z p)) :
    Measurable (fun Z : Config N =>
      sharpSoftRemainder α (row := row) flow s (n := n) i j (R Z) Z) := by
  unfold sharpSoftRemainder
  refine Finset.measurable_sum _ fun k _ => ?_
  have hJ := measurable_predictionJ_Z (α := α) (T := T) (f := f)
    flow s (row := row) hN (signB_pos' row hN) i k
  have hE := measurable_sharpPropRemainderVector (α := α) (T := T) (f := f)
    (row := row) (flow := flow) (s := s) (N := N) hN (i := i) (j := j) (n := n)
    (R := R) hRmeas k
  exact hJ.mul hE

lemma sharpSoftRemainder_nonneg
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N} {n : ℕ}
    {R : Config N → Fin N → ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    (hRnn : ∀ Z : Config N, ∀ p ∈ predictionIndexSet i j, 0 ≤ R Z p)
    (Z : Config N) :
    0 ≤ sharpSoftRemainder α (row := row) flow s (n := n) i j (R Z) Z := by
  unfold sharpSoftRemainder
  refine Finset.sum_nonneg fun k hk => ?_
  refine mul_nonneg ?_ ?_
  · exact RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl)
      flow.Φ s i k Z
  · exact sharpPropRemainderVector_nonneg (row := row) hrow hN (hRnn Z) k hk

lemma sharpSoftRemainder_update_of_ne
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N} {n : ℕ}
    (hij : i ≠ j) (W : Config N) (z : Phase)
    {R : Config N → Fin N → ℝ}
    (hRupd : ∀ p, p ∈ predictionIndexSet i j →
      R (Function.update W j z) p = R W p) :
    sharpSoftRemainder α (row := row) flow s (n := n) i j
        (R (Function.update W j z)) (Function.update W j z) =
      sharpSoftRemainder α (row := row) flow s (n := n) i j (R W) W := by
  unfold sharpSoftRemainder
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkne : k ≠ j := (mem_predictionIndexSet.mp hk).2
  have hJ : RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k
        (Function.update W j z) =
      RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k W := by
    exact predictionJMatrix_update_of_ne row (signB row N) flow.Φ s j W z hij hkne
  have hE := sharpPropRemainderVector_update_of_ne (α := α) (T := T) (f := f)
    (row := row) (flow := flow) (s := s) (N := N) (i := i) (j := j) (n := n)
    W z R hRupd hk
  rw [hJ, hE]

lemma sharpPropRemainderVector_le_mul_mean
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N} {n : ℕ}
    {R : Fin N → ℝ} {Z : Config N}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    (hR : ∀ p ∈ predictionIndexSet i j, 0 ≤ R p)
    {k : Fin N} (hk : k ∈ predictionIndexSet i j) :
    sharpPropRemainderVector α (row := row) flow s (n := n) i j R Z k ≤
      (N : ℝ) * sharpPropRemainderMean α (row := row) flow s (n := n) i j R Z := by
  let I := predictionIndexSet i j
  let vec : Fin N → ℝ :=
    sharpPropRemainderVector α (row := row) flow s (n := n) i j R Z
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hvec_nn : ∀ p ∈ I, 0 ≤ vec p :=
    sharpPropRemainderVector_nonneg (row := row) hrow hN hR
  have hsum_ge : vec k ≤ ∑ p ∈ I, vec p :=
    Finset.single_le_sum (f := vec) hvec_nn hk
  have hsum_eq : (∑ p ∈ I, vec p) =
      (N : ℝ) * sharpPropRemainderMean α (row := row) flow s (n := n) i j R Z := by
    change (∑ p ∈ I, vec p) =
      (N : ℝ) * ((1 / (N : ℝ)) * ∑ p ∈ I, vec p)
    field_simp [hNpos.ne']
  rw [← hsum_eq]
  exact hsum_ge

/-- A soft propagated-remainder term is integrable as soon as its row mean
is globally dominated by `C * ∑_p (1 + |v_p|)` and the `J^b_{ik}` entries
are uniformly bounded by `P`. -/
lemma sharpSoftRemainder_integrable_of_mean_bound
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N} {n : ℕ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T)
    {R : Config N → Fin N → ℝ}
    (hRmeas : ∀ p : Fin N, Measurable (fun Z : Config N => R Z p))
    (hRnn : ∀ Z : Config N, ∀ p ∈ predictionIndexSet i j, 0 ≤ R Z p)
    {C P : ℝ} (hC0 : 0 ≤ C) (hP0 : 0 ≤ P)
    (hmeanBound : ∀ Z : Config N,
      sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z ≤
        C * (∑ p : Fin N, (1 + ‖velocity (Z p)‖)))
    (hJbound : ∀ Z : Config N, ∀ k ∈ predictionIndexSet i j,
      RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z ≤ P) :
    Integrable (fun Z : Config N =>
      sharpSoftRemainder α (row := row) flow s (n := n) i j (R Z) Z)
      (productLaw f s N) := by
  have hsprof : s ∈ profileTimeInterval T := by
    refine ⟨hs.1, ?_⟩
    have hT := hbase.hT
    linarith [hs.2]
  let S0 : Config N → ℝ := fun Z => ∑ p : Fin N, (1 + ‖velocity (Z p)‖)
  have hS0_int : Integrable S0 (productLaw f s N) :=
    integrable_productLaw_sum_one_add_velocity hbase hsprof N
  let Big : ℝ := (N : ℝ) * P * ((N : ℝ) * C)
  have hBig0 : 0 ≤ Big := by
    dsimp [Big]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hP0)
      (mul_nonneg (Nat.cast_nonneg N) hC0)
  have hdom : Integrable (fun Z : Config N => Big * S0 Z) (productLaw f s N) :=
    hS0_int.const_mul Big
  have hmeas := measurable_sharpSoftRemainder (α := α) (T := T) (f := f) (row := row)
    (flow := flow) (s := s) (N := N) hN (i := i) (j := j) (n := n) (R := R) hRmeas
  have hnn : ∀ Z : Config N, 0 ≤
      sharpSoftRemainder α (row := row) flow s (n := n) i j (R Z) Z :=
    fun Z => sharpSoftRemainder_nonneg (row := row) hrow hN (R := R) hRnn Z
  have hS0_nn : ∀ Z : Config N, 0 ≤ S0 Z :=
    fun Z => Finset.sum_nonneg fun p _ => by positivity
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun Z => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hnn Z)]
  let I := predictionIndexSet i j
  have hterm : ∀ k ∈ I,
      RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
          sharpPropRemainderVector α (row := row) flow s (n := n) i j (R Z) Z k ≤
        P * ((N : ℝ) * (C * S0 Z)) := by
    intro k hk
    have hJnn : 0 ≤ RieszChaos.ProofsB.S10.predictionJ row N (signB row N)
        flow.Φ s i k Z :=
      RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s i k Z
    have hEnn : 0 ≤ sharpPropRemainderVector α (row := row) flow s (n := n)
        i j (R Z) Z k :=
      sharpPropRemainderVector_nonneg (row := row) hrow hN (hRnn Z) k hk
    have hJle := hJbound Z k hk
    have hEmean := sharpPropRemainderVector_le_mul_mean (α := α) (T := T) (f := f)
      (row := row) (flow := flow) (s := s) (N := N) (i := i) (j := j) (n := n)
      (R := R Z) (Z := Z) hrow hN (hRnn Z) hk
    have hmean := hmeanBound Z
    have hEle : sharpPropRemainderVector α (row := row) flow s (n := n)
        i j (R Z) Z k ≤ (N : ℝ) * (C * S0 Z) := by
      calc sharpPropRemainderVector α (row := row) flow s (n := n) i j (R Z) Z k
          ≤ (N : ℝ) * sharpPropRemainderMean α (row := row) flow s (n := n)
              i j (R Z) Z := hEmean
        _ ≤ (N : ℝ) * (C * S0 Z) :=
            mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg N)
    calc RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
          sharpPropRemainderVector α (row := row) flow s (n := n) i j (R Z) Z k
        ≤ P * sharpPropRemainderVector α (row := row) flow s (n := n)
            i j (R Z) Z k :=
          mul_le_mul_of_nonneg_right hJle hEnn
      _ ≤ P * ((N : ℝ) * (C * S0 Z)) :=
          mul_le_mul_of_nonneg_left hEle hP0
  have hsum_le : sharpSoftRemainder α (row := row) flow s (n := n) i j (R Z) Z ≤
      (I.card : ℝ) * (P * ((N : ℝ) * (C * S0 Z))) := by
    unfold sharpSoftRemainder
    calc ∑ k ∈ I,
          RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z *
            sharpPropRemainderVector α (row := row) flow s (n := n) i j (R Z) Z k
        ≤ ∑ k ∈ I, P * ((N : ℝ) * (C * S0 Z)) := Finset.sum_le_sum hterm
      _ = (I.card : ℝ) * (P * ((N : ℝ) * (C * S0 Z))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : (I.card : ℝ) ≤ (N : ℝ) := by
    have hcard : I.card ≤ N := by simpa using Finset.card_le_univ I
    exact_mod_cast hcard
  have hbound : sharpSoftRemainder α (row := row) flow s (n := n) i j (R Z) Z ≤
      Big * S0 Z := by
    have hinner0 : 0 ≤ P * ((N : ℝ) * (C * S0 Z)) := by
      have := hS0_nn Z
      positivity
    calc sharpSoftRemainder α (row := row) flow s (n := n) i j (R Z) Z
        ≤ (I.card : ℝ) * (P * ((N : ℝ) * (C * S0 Z))) := hsum_le
      _ ≤ (N : ℝ) * (P * ((N : ℝ) * (C * S0 Z))) :=
          mul_le_mul_of_nonneg_right hcard_le hinner0
      _ = Big * S0 Z := by dsimp [Big]; ring
  exact hbound


end RieszChaos.ProofsB.S5Additive
