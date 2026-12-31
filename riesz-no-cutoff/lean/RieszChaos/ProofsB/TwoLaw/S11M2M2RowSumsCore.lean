module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.S11.M2.M2RowSumsCore
public import RieszChaos.ProofsB.TwoLaw.S11FieldsSoftRegularCore

/-! Version for two laws of
`RieszChaos.ProofsB.S11.M2.M2RowSumsCore`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11.M2

open RieszChaos
open RieszChaos.ProofsB.S10

lemma m2_tailOne_crude_le_gen {lawN : ℕ → ℝ → Phase → ℝ} {lawD : ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hbase : GPack α T f lawN lawD) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hN : 1 ≤ N) (n : ℕ) (Z : Config N)
    {k : Fin N} (hk : k ∈ predictionIndexSet i j) :
    predictionBStar
      (predictionJMatrix row N (signBPrime row N) flow.Φ s Z)
      (predictionIndexSet i j)
      (predictionBStarPow
        (predictionJMatrix row N (signB row N) flow.Φ s Z)
        (predictionIndexSet i j) (n - 1) (fun _ => (1 : ℝ))) k ≤
      260 * (260 : ℝ) ^ n * (N : ℝ) ^ (3 * n + 3) := by
  classical
  set I := predictionIndexSet i j
  set J0 := predictionJMatrix row N (signB row N) flow.Φ s Z
  set J1 := predictionJMatrix row N (signBPrime row N) flow.Φ s Z
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hCJ0le := m2CJ_le_poly hrow hN (Or.inl rfl : IsS2Radius row N (signB row N))
  have hCJ1le := m2CJ_le_poly hrow hN (Or.inr rfl : IsS2Radius row N (signBPrime row N))
  have hCJ0nn : 0 ≤ m2CJ row N (signB row N) := m2CJ_nonneg' row hN (signB_pos' row hN)
  have hCJ1nn : 0 ≤ m2CJ row N (signBPrime row N) :=
    m2CJ_nonneg' row hN (signBPrime_pos' row hN)
  have hJ0nn : ∀ a b, 0 ≤ J0 a b := fun a b =>
    RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s a b Z
  have hJ1nn : ∀ a b, 0 ≤ J1 a b := fun a b =>
    RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inr rfl) flow.Φ s a b Z
  have hJ0le : ∀ a b, J0 a b ≤ m2CJ row N (signB row N) := by
    intro a b
    have hbd := RieszChaos.ProofsB.S11.m2_predictionJMatrix_bound_gen (flow := flow) (s := s)
      hframe hrow hN (Or.inl rfl) hs a b Z
    have hnn := hJ0nn a b
    have habs : |J0 a b| ≤ m2CJ row N (signB row N) := by
      simpa [m2CJ, J0, predictionJMatrix] using hbd
    simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using habs
  have hJ1le : ∀ a b, J1 a b ≤ m2CJ row N (signBPrime row N) := by
    intro a b
    have hbd := RieszChaos.ProofsB.S11.m2_predictionJMatrix_bound_gen (flow := flow) (s := s)
      hframe hrow hN (Or.inr rfl) hs a b Z
    have hnn := hJ1nn a b
    have habs : |J1 a b| ≤ m2CJ row N (signBPrime row N) := by
      simpa [m2CJ, J1, predictionJMatrix] using hbd
    simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using habs
  have hrowJ0 : ∀ a ∈ I, predictionRowSum J0 I a ≤ (N : ℝ) * m2CJ row N (signB row N) := by
    intro a _
    unfold predictionRowSum
    calc ∑ b ∈ I, J0 a b ≤ ∑ _b ∈ I, m2CJ row N (signB row N) :=
          Finset.sum_le_sum fun b _ => hJ0le a b
      _ = (I.card : ℝ) * m2CJ row N (signB row N) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * m2CJ row N (signB row N) := by
          refine mul_le_mul_of_nonneg_right ?_ hCJ0nn
          have hc : I.card ≤ N := by
            have := Finset.card_le_univ I
            simpa using this
          exact_mod_cast hc
  have hrowJ1 : ∀ a ∈ I, predictionRowSum J1 I a ≤ (N : ℝ) * m2CJ row N (signBPrime row N) := by
    intro a _
    unfold predictionRowSum
    calc ∑ b ∈ I, J1 a b ≤ ∑ _b ∈ I, m2CJ row N (signBPrime row N) :=
          Finset.sum_le_sum fun b _ => hJ1le a b
      _ = (I.card : ℝ) * m2CJ row N (signBPrime row N) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * m2CJ row N (signBPrime row N) := by
          refine mul_le_mul_of_nonneg_right ?_ hCJ1nn
          have hc : I.card ≤ N := by
            have := Finset.card_le_univ I
            simpa using this
          exact_mod_cast hc
  have hpowbound : ∀ q ∈ I,
      predictionBStarPow J0 I (n - 1) (fun _ => (1 : ℝ)) q ≤
        (260 * (N : ℝ) ^ 3) ^ n := by
    intro q hq
    have h := predictionBStarPow_sup_bound (J := J0) (I := I)
      (fun a b _ _ => hJ0nn a b) (rho := (N : ℝ) * m2CJ row N (signB row N))
      (M := 1) (mul_nonneg hNpos.le hCJ0nn) (by norm_num) hrowJ0
      (fun p _ => zero_le_one) (fun p _ => le_rfl) (n - 1) q hq
    have hpow_le : (2 * ((N : ℝ) * m2CJ row N (signB row N))) ^ (n - 1) ≤
        (260 * (N : ℝ) ^ 3) ^ (n - 1) := by
      refine pow_le_pow_left₀ (by positivity) ?_ (n - 1)
      have : (N : ℝ) * m2CJ row N (signB row N) ≤ (N : ℝ) * (130 * (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hCJ0le hNpos.le
      nlinarith
    have hle1 : (260 * (N : ℝ) ^ 3) ^ (n - 1) ≤ (260 * (N : ℝ) ^ 3) ^ n := by
      refine pow_le_pow_right₀ ?_ (Nat.sub_le n 1)
      have hN3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := by
        simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hN1 3
      nlinarith
    have hstep : (2 * ((N : ℝ) * m2CJ row N (signB row N))) ^ (n - 1) * 1 ≤
        (260 * (N : ℝ) ^ 3) ^ n :=
      le_trans (mul_le_mul_of_nonneg_right hpow_le zero_le_one) (by simpa using hle1)
    exact le_trans h hstep
  unfold predictionBStar
  have hk_eq : predictionRowSum J1 I k = ∑ p ∈ I, J1 k p := rfl
  calc ∑ p ∈ I, J1 k p *
        (predictionBStarPow J0 I (n - 1) (fun _ => (1 : ℝ)) k +
          predictionBStarPow J0 I (n - 1) (fun _ => (1 : ℝ)) p)
      ≤ ∑ p ∈ I, J1 k p * (2 * (260 * (N : ℝ) ^ 3) ^ n) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hk1 := hpowbound k hk
        have hp1 := hpowbound p hp
        exact mul_le_mul_of_nonneg_left (by linarith) (hJ1nn k p)
    _ = predictionRowSum J1 I k * (2 * (260 * (N : ℝ) ^ 3) ^ n) := by
        rw [predictionRowSum, Finset.sum_mul]
    _ ≤ ((N : ℝ) * m2CJ row N (signBPrime row N)) * (2 * (260 * (N : ℝ) ^ 3) ^ n) :=
        mul_le_mul_of_nonneg_right (hrowJ1 k hk) (by positivity)
    _ ≤ ((N : ℝ) * (130 * (N : ℝ) ^ 2)) * (2 * (260 * (N : ℝ) ^ 3) ^ n) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hCJ1le hNpos.le
    _ = 260 * (260 : ℝ) ^ n * (N : ℝ) ^ (3 * n + 3) := by
        rw [mul_pow]
        have hpow3 : ((N : ℝ) ^ 3) ^ n = (N : ℝ) ^ (3 * n) := by
          rw [← pow_mul]
        rw [hpow3]
        have hpowN : (N : ℝ) ^ 3 * (N : ℝ) ^ (3 * n) = (N : ℝ) ^ (3 * n + 3) := by
          rw [← pow_add]
          congr 1
          omega
        rw [← hpowN]
        ring

end RieszChaos.ProofsB.S11.M2
