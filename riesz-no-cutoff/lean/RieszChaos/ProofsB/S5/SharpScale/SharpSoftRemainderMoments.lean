module

public import RieszChaos.ProofsB.S5.SharpScale.SharpSoftRemainderMean

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.S5Additive

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11
lemma sharpPropRemainderMean_general_integrable
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N} {n : ℕ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hs : s ∈ Set.Icc (0 : ℝ) T) {C2 : ℝ} (hC2 : 0 ≤ C2) :
    Integrable (fun Z : Config N =>
      sharpPropRemainderMean α (row := row) flow s (n := n) i j
        (fun p => sharpRemainderGeneral row N C2 Z p) Z)
      (productLaw f s N) := by
  let I := predictionIndexSet i j
  let S0 : Config N → ℝ := fun Z => ∑ p : Fin N, (1 + ‖velocity (Z p)‖)
  let Kbad : ℝ := allRBadExp row * (n : ℝ)
  let Cbad : ℝ := (1 + 4 * 65 : ℝ) ^ n * (N : ℝ) ^ Kbad
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hHle : signH row N ≤ 1 := signH_le_one'' row hrow hN
  have hCbad0 : 0 ≤ Cbad := by
    dsimp [Cbad]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hNpos.le _)
  let R : Config N → Fin N → ℝ := fun Z p => sharpRemainderGeneral row N C2 Z p
  have hRmeas : ∀ p : Fin N, Measurable (fun Z : Config N => R Z p) :=
    fun p => measurable_sharpRemainderGeneral row C2 p
  have hRnn : ∀ Z : Config N, ∀ p ∈ I, 0 ≤ R Z p :=
    fun Z p _ => sharpRemainderGeneral_nonneg hC2 Z p
  have hRbound : ∀ Z : Config N, ∑ p ∈ I, R Z p ≤ C2 * S0 Z := by
    intro Z
    calc ∑ p ∈ I, R Z p
        = C2 * ∑ p ∈ I, (1 + signH row N * ‖velocity (Z p)‖) := by
          unfold R sharpRemainderGeneral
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
  have hdom : ∀ Z : Config N,
      sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z ≤
        (Cbad * C2) * (∑ p : Fin N, (1 + ‖velocity (Z p)‖)) := by
    intro Z
    have hdet := sharpPropRemainderMean_le_bad (Z := Z) hframe hrow hN hn hs (R Z) (hRnn Z)
    have hsum := hRbound Z
    calc sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z
        ≤ Cbad * (∑ p ∈ I, R Z p) := by simpa [Cbad, Kbad, I] using hdet
      _ ≤ Cbad * (C2 * S0 Z) := mul_le_mul_of_nonneg_left hsum hCbad0
      _ = (Cbad * C2) * S0 Z := by ring
  exact sharpPropRemainderMean_integrable_of_dom hbase hrow hN hs R hRmeas hRnn
    (mul_nonneg hCbad0 hC2) hdom

lemma sharpPropRemainderMean_time_integrable
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N} {n : ℕ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hn : 2 ≤ n)
    (hs : s ∈ Set.Icc (0 : ℝ) T) {C2 : ℝ} (hC2 : 0 ≤ C2) :
    Integrable (fun Z : Config N =>
      sharpPropRemainderMean α (row := row) flow s (n := n) i j
        (fun p => sharpRemainderTime row N C2 Z p) Z)
      (productLaw f s N) := by
  let I := predictionIndexSet i j
  let S0 : Config N → ℝ := fun Z => ∑ p : Fin N, (1 + ‖velocity (Z p)‖)
  let Kbad : ℝ := allRBadExp row * (n : ℝ)
  let Cbad : ℝ := (1 + 4 * 65 : ℝ) ^ n * (N : ℝ) ^ Kbad
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hHnn : 0 ≤ signH row N := by
    unfold signH lengthScale
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hCbad0 : 0 ≤ Cbad := by
    dsimp [Cbad]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hNpos.le _)
  have hfac0 : 0 ≤ C2 * signH row N := mul_nonneg hC2 hHnn
  let R : Config N → Fin N → ℝ := fun Z p => sharpRemainderTime row N C2 Z p
  have hRmeas : ∀ p : Fin N, Measurable (fun Z : Config N => R Z p) :=
    fun p => measurable_sharpRemainderTime row C2 p
  have hRnn : ∀ Z : Config N, ∀ p ∈ I, 0 ≤ R Z p :=
    fun Z p _ => sharpRemainderTime_nonneg hC2 Z p
  have hRbound : ∀ Z : Config N, ∑ p ∈ I, R Z p ≤ (C2 * signH row N) * S0 Z := by
    intro Z
    calc ∑ p ∈ I, R Z p
        = (C2 * signH row N) * ∑ p ∈ I, (1 + ‖velocity (Z p)‖) := by
          unfold R sharpRemainderTime
          rw [Finset.mul_sum]
      _ ≤ (C2 * signH row N) * S0 Z := by
          refine mul_le_mul_of_nonneg_left ?_ hfac0
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun p _ _ => by positivity)
  have hdom : ∀ Z : Config N,
      sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z ≤
        (Cbad * (C2 * signH row N)) * (∑ p : Fin N, (1 + ‖velocity (Z p)‖)) := by
    intro Z
    have hdet := sharpPropRemainderMean_le_bad (Z := Z) hframe hrow hN hn hs (R Z) (hRnn Z)
    have hsum := hRbound Z
    calc sharpPropRemainderMean α (row := row) flow s (n := n) i j (R Z) Z
        ≤ Cbad * (∑ p ∈ I, R Z p) := by simpa [Cbad, Kbad, I] using hdet
      _ ≤ Cbad * ((C2 * signH row N) * S0 Z) :=
          mul_le_mul_of_nonneg_left hsum hCbad0
      _ = (Cbad * (C2 * signH row N)) * S0 Z := by ring
  exact sharpPropRemainderMean_integrable_of_dom hbase hrow hN hs R hRmeas hRnn
    (mul_nonneg hCbad0 hfac0) hdom


end RieszChaos.ProofsB.S5Additive
