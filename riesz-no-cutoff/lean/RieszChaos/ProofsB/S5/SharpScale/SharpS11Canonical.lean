module

public import RieszChaos.ProofsB.S5.SharpScale.SharpS11Interface
public import RieszChaos.ProofsB.S11Inputs
public import RieszChaos.ProofsB.S10.R0.S10RowsR0Aux

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.S5Additive

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11
/-! ## Canonical sharp remainders: update invariance and integrability -/

lemma sharpRemainderGeneral_update_of_ne
    {row : ScalesRow} {N : ℕ} {C2 : ℝ} {j : Fin N}
    (W : Config N) (z : Phase) {p : Fin N} (hp : p ≠ j) :
    sharpRemainderGeneral row N C2 (Function.update W j z) p =
      sharpRemainderGeneral row N C2 W p := by
  unfold sharpRemainderGeneral
  rw [Function.update_of_ne hp]

lemma sharpRemainderTime_update_of_ne
    {row : ScalesRow} {N : ℕ} {C2 : ℝ} {j : Fin N}
    (W : Config N) (z : Phase) {p : Fin N} (hp : p ≠ j) :
    sharpRemainderTime row N C2 (Function.update W j z) p =
      sharpRemainderTime row N C2 W p := by
  unfold sharpRemainderTime
  rw [Function.update_of_ne hp]

private lemma predictionJ_signB_nonneg_bound
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i k : Fin N}
    {Z : Config N}
    (hframe : IsVlasovFrame α T f flow.Φ) (hrow : IsSignScaleRow row)
    (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T) :
    RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z ≤
      65 * (signH row N / (N : ℝ)) *
        (signH row N * (1 + (signB row N) ^ (-3 + (row.d : ℝ)))) :=
  predictionJ_le_const hframe hs row hrow hN (Or.inl rfl) i k Z

lemma sharpSoftRemainder_general_integrable
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N} {n : ℕ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hs : s ∈ Set.Icc (0 : ℝ) T) {C2 : ℝ} (hC2 : 0 ≤ C2) :
    Integrable (fun Z : Config N =>
      sharpSoftRemainder α (row := row) flow s (n := n) i j
        (fun p => sharpRemainderGeneral row N C2 Z p) Z)
      (productLaw f s N) := by
  let I := predictionIndexSet i j
  let S0 : Config N → ℝ := fun Z => ∑ p : Fin N, (1 + ‖velocity (Z p)‖)
  let Kbad : ℝ := allRBadExp row * (n : ℝ)
  let Cbad : ℝ := (1 + 4 * 65 : ℝ) ^ n * (N : ℝ) ^ Kbad
  let P : ℝ := 65 * (signH row N / (N : ℝ)) *
    (signH row N * (1 + (signB row N) ^ (-3 + (row.d : ℝ))))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hHnn : 0 ≤ signH row N := by
    unfold signH lengthScale
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hHle : signH row N ≤ 1 := signH_le_one'' row hrow hN
  have hBpow_nn : 0 ≤ (signB row N) ^ (-3 + (row.d : ℝ)) :=
    Real.rpow_nonneg (signB_pos' row hN).le _
  have hP0 : 0 ≤ P := by
    dsimp [P]
    have hdiv : 0 ≤ signH row N / (N : ℝ) := div_nonneg hHnn hNpos.le
    exact mul_nonneg (mul_nonneg (by norm_num) hdiv)
      (mul_nonneg hHnn (by linarith))
  have hCbad0 : 0 ≤ Cbad := by
    dsimp [Cbad]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hNpos.le _)
  have hC0 : 0 ≤ Cbad * C2 := mul_nonneg hCbad0 hC2
  have hRmeas : ∀ p : Fin N, Measurable (fun Z : Config N =>
      sharpRemainderGeneral row N C2 Z p) :=
    fun p => measurable_sharpRemainderGeneral row C2 p
  have hRnn : ∀ Z : Config N, ∀ p ∈ I, 0 ≤
      sharpRemainderGeneral row N C2 Z p :=
    fun Z p _ => sharpRemainderGeneral_nonneg hC2 Z p
  have hRbound : ∀ Z : Config N,
      ∑ p ∈ I, sharpRemainderGeneral row N C2 Z p ≤ C2 * S0 Z := by
    intro Z
    calc ∑ p ∈ I, sharpRemainderGeneral row N C2 Z p
        = C2 * ∑ p ∈ I, (1 + signH row N * ‖velocity (Z p)‖) := by
          unfold sharpRemainderGeneral
          rw [Finset.mul_sum]
      _ ≤ C2 * ∑ p ∈ I, (1 + ‖velocity (Z p)‖) := by
          refine mul_le_mul_of_nonneg_left ?_ hC2
          refine Finset.sum_le_sum fun p _ => ?_
          have h1 : signH row N * ‖velocity (Z p)‖ ≤
              1 * ‖velocity (Z p)‖ :=
            mul_le_mul_of_nonneg_right hHle (norm_nonneg _)
          linarith
      _ ≤ C2 * S0 Z := by
          refine mul_le_mul_of_nonneg_left ?_ hC2
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun p _ _ => by positivity)
  have hmeanBound : ∀ Z : Config N,
      sharpPropRemainderMean α (row := row) flow s (n := n) i j
          (fun p => sharpRemainderGeneral row N C2 Z p) Z ≤
        (Cbad * C2) * S0 Z := by
    intro Z
    have hdet := sharpPropRemainderMean_le_bad (Z := Z) hframe hrow hN hn hs
      (fun p => sharpRemainderGeneral row N C2 Z p) (hRnn Z)
    have hsum := hRbound Z
    calc sharpPropRemainderMean α (row := row) flow s (n := n) i j
          (fun p => sharpRemainderGeneral row N C2 Z p) Z
        ≤ Cbad * (∑ p ∈ I, sharpRemainderGeneral row N C2 Z p) := by
          simpa [Cbad, Kbad, I] using hdet
      _ ≤ Cbad * (C2 * S0 Z) := mul_le_mul_of_nonneg_left hsum hCbad0
      _ = (Cbad * C2) * S0 Z := by ring
  have hJbound : ∀ Z : Config N, ∀ k ∈ I,
      RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z ≤ P :=
    fun Z k _ => predictionJ_signB_nonneg_bound hframe hrow hN hs
  exact sharpSoftRemainder_integrable_of_mean_bound (row := row) hbase hframe hrow
    hN hs (R := fun Z p => sharpRemainderGeneral row N C2 Z p) hRmeas hRnn
    hC0 hP0 hmeanBound hJbound

lemma sharpSoftRemainder_time_integrable
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N} {n : ℕ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hs : s ∈ Set.Icc (0 : ℝ) T) {C2 : ℝ} (hC2 : 0 ≤ C2) :
    Integrable (fun Z : Config N =>
      sharpSoftRemainder α (row := row) flow s (n := n) i j
        (fun p => sharpRemainderTime row N C2 Z p) Z)
      (productLaw f s N) := by
  let I := predictionIndexSet i j
  let S0 : Config N → ℝ := fun Z => ∑ p : Fin N, (1 + ‖velocity (Z p)‖)
  let Kbad : ℝ := allRBadExp row * (n : ℝ)
  let Cbad : ℝ := (1 + 4 * 65 : ℝ) ^ n * (N : ℝ) ^ Kbad
  let P : ℝ := 65 * (signH row N / (N : ℝ)) *
    (signH row N * (1 + (signB row N) ^ (-3 + (row.d : ℝ))))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hHnn : 0 ≤ signH row N := by
    unfold signH lengthScale
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hP0 : 0 ≤ P := by
    dsimp [P]
    have hdiv : 0 ≤ signH row N / (N : ℝ) := div_nonneg hHnn hNpos.le
    have hBpow_nn : 0 ≤ (signB row N) ^ (-3 + (row.d : ℝ)) :=
      Real.rpow_nonneg (signB_pos' row hN).le _
    exact mul_nonneg (mul_nonneg (by norm_num) hdiv)
      (mul_nonneg hHnn (by linarith))
  have hCbad0 : 0 ≤ Cbad := by
    dsimp [Cbad]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hNpos.le _)
  have hfac0 : 0 ≤ C2 * signH row N := mul_nonneg hC2 hHnn
  have hC0 : 0 ≤ Cbad * (C2 * signH row N) := mul_nonneg hCbad0 hfac0
  have hRmeas : ∀ p : Fin N, Measurable (fun Z : Config N =>
      sharpRemainderTime row N C2 Z p) :=
    fun p => measurable_sharpRemainderTime row C2 p
  have hRnn : ∀ Z : Config N, ∀ p ∈ I, 0 ≤
      sharpRemainderTime row N C2 Z p :=
    fun Z p _ => sharpRemainderTime_nonneg hC2 Z p
  have hRbound : ∀ Z : Config N,
      ∑ p ∈ I, sharpRemainderTime row N C2 Z p ≤
        (C2 * signH row N) * S0 Z := by
    intro Z
    calc ∑ p ∈ I, sharpRemainderTime row N C2 Z p
        = (C2 * signH row N) * ∑ p ∈ I, (1 + ‖velocity (Z p)‖) := by
          unfold sharpRemainderTime
          rw [Finset.mul_sum]
      _ ≤ (C2 * signH row N) * S0 Z := by
          refine mul_le_mul_of_nonneg_left ?_ hfac0
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun p _ _ => by positivity)
  have hmeanBound : ∀ Z : Config N,
      sharpPropRemainderMean α (row := row) flow s (n := n) i j
          (fun p => sharpRemainderTime row N C2 Z p) Z ≤
        (Cbad * (C2 * signH row N)) * S0 Z := by
    intro Z
    have hdet := sharpPropRemainderMean_le_bad (Z := Z) hframe hrow hN hn hs
      (fun p => sharpRemainderTime row N C2 Z p) (hRnn Z)
    have hsum := hRbound Z
    calc sharpPropRemainderMean α (row := row) flow s (n := n) i j
          (fun p => sharpRemainderTime row N C2 Z p) Z
        ≤ Cbad * (∑ p ∈ I, sharpRemainderTime row N C2 Z p) := by
          simpa [Cbad, Kbad, I] using hdet
      _ ≤ Cbad * ((C2 * signH row N) * S0 Z) :=
          mul_le_mul_of_nonneg_left hsum hCbad0
      _ = (Cbad * (C2 * signH row N)) * S0 Z := by ring
  have hJbound : ∀ Z : Config N, ∀ k ∈ I,
      RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s i k Z ≤ P :=
    fun Z k _ => predictionJ_signB_nonneg_bound hframe hrow hN hs
  exact sharpSoftRemainder_integrable_of_mean_bound (row := row) hbase hframe hrow
    hN hs (R := fun Z p => sharpRemainderTime row N C2 Z p) hRmeas hRnn
    hC0 hP0 hmeanBound hJbound

end RieszChaos.ProofsB.S5Additive
