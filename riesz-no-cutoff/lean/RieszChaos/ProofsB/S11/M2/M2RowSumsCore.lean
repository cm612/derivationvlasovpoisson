module

public import RieszChaos.ProofsB.S11.M2.M2GoodExp

/-!
# m2: expectation bounds for the deterministic row sums `bareLin 1` and
`B_1^*(B_0^*)^{n-1} 1`
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S11.M2

open RieszChaos
open RieszChaos.ProofsB.S10

lemma m2_rowSum_I_le_of_rowGood
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ}
    {K : ℝ} {Z : Config N}
    (hK : ∀ (a b : Fin N), PredictionGoodRow 1 α T f χ row flow s N Z →
        predictionRowSum
          (fun k p => RieszChaos.ProofsB.S10.predictionJ row N
            (predictionRadii row N 0) flow.Φ s k p Z)
          (predictionIndexSet a b) a ≤ K * predictionTarget row N 0)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (i j : Fin N)
    (hgood : PredictionGoodRow 1 α T f χ row flow s N Z)
    {k : Fin N} (hk : k ∈ predictionIndexSet i j) :
    predictionRowSum
      (fun a b => RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s a b Z)
      (predictionIndexSet i j) k ≤ K * predictionTarget row N 0 := by
  classical
  have hrow0 : predictionRadii row N 0 = signB row N := predictionRadii_zero row N
  have hle := hK k j hgood
  rw [hrow0] at hle
  have hsum_split :
      predictionRowSum
        (fun a b => RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s a b Z)
        (predictionIndexSet i j) k =
      ∑ p ∈ (predictionIndexSet i j).erase k,
        RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s k p Z := by
    unfold predictionRowSum
    rw [← Finset.add_sum_erase _ _ hk]
    dsimp only
    have hkk : RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s k k Z = 0 := by
      simp [RieszChaos.ProofsB.S10.predictionJ]
    rw [hkk, zero_add]
  rw [hsum_split]
  have hnonneg : ∀ p ∈ predictionIndexSet k j,
      0 ≤ RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s k p Z :=
    fun p _ => RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl) flow.Φ s k p Z
  calc ∑ p ∈ (predictionIndexSet i j).erase k,
        RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s k p Z
      ≤ ∑ p ∈ predictionIndexSet k j,
          RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s k p Z :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (predictionIndexSet_erase_subset hk) (fun p hp _ => hnonneg p hp)
    _ = predictionRowSum
          (fun a b => RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s a b Z)
          (predictionIndexSet k j) k := rfl
    _ ≤ K * predictionTarget row N 0 := hle

lemma m2_rowSum_I_le_of_rowGood_fine
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ}
    {K : ℝ} {Z : Config N}
    (hK : ∀ (a b : Fin N), PredictionGoodRow 1 α T f χ row flow s N Z →
        predictionRowSum
          (fun k p => RieszChaos.ProofsB.S10.predictionJ row N
            (predictionRadii row N 1) flow.Φ s k p Z)
          (predictionIndexSet a b) a ≤ K * predictionTarget row N 1)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (i j : Fin N)
    (hgood : PredictionGoodRow 1 α T f χ row flow s N Z)
    {k : Fin N} (hk : k ∈ predictionIndexSet i j) :
    predictionRowSum
      (fun a b => RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) flow.Φ s a b Z)
      (predictionIndexSet i j) k ≤ K * predictionTarget row N 1 := by
  classical
  have hrow1 : predictionRadii row N 1 = signBPrime row N := predictionRadii_one row N
  have hle := hK k j hgood
  rw [hrow1] at hle
  have hsum_split :
      predictionRowSum
        (fun a b => RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) flow.Φ s a b Z)
        (predictionIndexSet i j) k =
      ∑ p ∈ (predictionIndexSet i j).erase k,
        RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) flow.Φ s k p Z := by
    unfold predictionRowSum
    rw [← Finset.add_sum_erase _ _ hk]
    dsimp only
    have hkk : RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) flow.Φ s k k Z = 0 := by
      simp [RieszChaos.ProofsB.S10.predictionJ]
    rw [hkk, zero_add]
  rw [hsum_split]
  have hnonneg : ∀ p ∈ predictionIndexSet k j,
      0 ≤ RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) flow.Φ s k p Z :=
    fun p _ => RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inr rfl) flow.Φ s k p Z
  calc ∑ p ∈ (predictionIndexSet i j).erase k,
        RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) flow.Φ s k p Z
      ≤ ∑ p ∈ predictionIndexSet k j,
          RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) flow.Φ s k p Z :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (predictionIndexSet_erase_subset hk) (fun p hp _ => hnonneg p hp)
    _ = predictionRowSum
          (fun a b => RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) flow.Φ s a b Z)
          (predictionIndexSet k j) k := rfl
    _ ≤ K * predictionTarget row N 1 := hle

lemma m2_bareLin_one_le_of_rowbounds
    {N : ℕ} (row : ScalesRow) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ)
    (i j : Fin N) (Z : Config N) (C0 : ℝ)
    (hN : 1 ≤ N) (hrow : IsSignScaleRow row) (hC0 : 0 ≤ C0)
    {ρ0 ρ1 : ℝ} (hρ0 : 0 ≤ ρ0) (hρ1 : 0 ≤ ρ1) (hevent : 2 * ρ0 ≤ 1)
    (hrow0 : ∀ q ∈ predictionIndexSet i j,
      predictionRowSum (fun a b => RieszChaos.ProofsB.S10.predictionJ row N
        (signB row N) Φ s a b Z) (predictionIndexSet i j) q ≤ ρ0)
    (hrow1 : ∀ q ∈ predictionIndexSet i j,
      predictionRowSum (fun a b => RieszChaos.ProofsB.S10.predictionJ row N
        (signBPrime row N) Φ s a b Z) (predictionIndexSet i j) q ≤ ρ1)
    {k : Fin N} (hk : k ∈ predictionIndexSet i j) :
    bareLin row N Φ s n i j Z C0 (fun _ => (1 : ℝ)) k ≤
      1 + 2 * (n : ℝ) * ρ1 + C0 * (2 * ρ1) := by
  classical
  set I := predictionIndexSet i j
  set J0 : Fin N → Fin N → ℝ := fun a b =>
    RieszChaos.ProofsB.S10.predictionJ row N (signB row N) Φ s a b Z
  set J1 : Fin N → Fin N → ℝ := fun a b =>
    RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) Φ s a b Z
  have hJ0nn : ∀ a b, a ∈ I → b ∈ I → 0 ≤ J0 a b := fun a b _ _ =>
    RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl) Φ s a b Z
  have hJ1nn : ∀ a b, a ∈ I → b ∈ I → 0 ≤ J1 a b := fun a b _ _ =>
    RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inr rfl) Φ s a b Z
  have hprefix : ∀ r : ℕ, ∀ q ∈ I,
      predictionBStarPow J0 I r (fun _ => (1 : ℝ)) q ≤ (2 * ρ0) ^ r := by
    intro r q hq
    have h := predictionBStarPow_sup_bound (J := J0) (I := I) hJ0nn
      (rho := ρ0) (M := 1) hρ0 (by norm_num) hrow0
      (fun p _ => zero_le_one) (fun p _ => le_rfl) r q hq
    simpa using h
  have hpow1 : ∀ r : ℕ, ∀ q ∈ I,
      predictionBStarPow J0 I r (fun _ => (1 : ℝ)) q ≤ 1 := by
    intro r q hq
    exact le_trans (hprefix r q hq) (pow_le_one₀ (by linarith) hevent)
  set S : Fin N → ℝ := fun p =>
    ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r (fun _ => (1 : ℝ)) p
  have hSle : ∀ p ∈ I, S p ≤ (n : ℝ) := by
    intro p hp
    calc S p ≤ ∑ _r ∈ Finset.range (n - 1), (1 : ℝ) :=
          Finset.sum_le_sum fun r _ => hpow1 r p hp
      _ = ((n - 1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      _ ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hBS : predictionBStar J1 I S k ≤ 2 * ρ1 * (n : ℝ) := by
    unfold predictionBStar
    calc ∑ p ∈ I, J1 k p * (S k + S p)
        ≤ ∑ p ∈ I, J1 k p * (2 * (n : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          exact mul_le_mul_of_nonneg_left
            (by linarith [hSle k hk, hSle p hp]) (hJ1nn k p hk hp)
      _ = predictionRowSum J1 I k * (2 * (n : ℝ)) := by
          rw [predictionRowSum, Finset.sum_mul]
      _ ≤ ρ1 * (2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (hrow1 k hk) (by positivity)
      _ = 2 * ρ1 * (n : ℝ) := by ring
  have hBT : predictionBStar J1 I (predictionBStarPow J0 I (n - 1) (fun _ => (1 : ℝ))) k ≤
      2 * ρ1 := by
    unfold predictionBStar
    calc ∑ p ∈ I, J1 k p *
          (predictionBStarPow J0 I (n - 1) (fun _ => (1 : ℝ)) k +
            predictionBStarPow J0 I (n - 1) (fun _ => (1 : ℝ)) p)
        ≤ ∑ p ∈ I, J1 k p * 2 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hk1 := hpow1 (n - 1) k hk
          have hp1 := hpow1 (n - 1) p hp
          exact mul_le_mul_of_nonneg_left (by linarith) (hJ1nn k p hk hp)
      _ = predictionRowSum J1 I k * 2 := by
          rw [predictionRowSum, Finset.sum_mul]
      _ ≤ ρ1 * 2 := mul_le_mul_of_nonneg_right (hrow1 k hk) (by norm_num)
      _ = 2 * ρ1 := by ring
  rw [bareLin_eq_formula]
  have hBS' := hBS
  have hBT' := hBT
  have hterm := mul_le_mul_of_nonneg_left hBT' hC0
  change (1 : ℝ) + predictionBStar J1 I S k +
      C0 * predictionBStar J1 I (predictionBStarPow J0 I (n - 1) (fun _ => (1 : ℝ))) k ≤ _
  linarith

lemma m2_tailOne_le_of_rowbounds
    {N : ℕ} (row : ScalesRow) (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (n : ℕ)
    (i j : Fin N) (Z : Config N)
    (hN : 1 ≤ N) (hrow : IsSignScaleRow row)
    {ρ0 ρ1 : ℝ} (hρ0 : 0 ≤ ρ0) (hρ1 : 0 ≤ ρ1) (hevent : 2 * ρ0 ≤ 1)
    (hrow0 : ∀ q ∈ predictionIndexSet i j,
      predictionRowSum (fun a b => RieszChaos.ProofsB.S10.predictionJ row N
        (signB row N) Φ s a b Z) (predictionIndexSet i j) q ≤ ρ0)
    (hrow1 : ∀ q ∈ predictionIndexSet i j,
      predictionRowSum (fun a b => RieszChaos.ProofsB.S10.predictionJ row N
        (signBPrime row N) Φ s a b Z) (predictionIndexSet i j) q ≤ ρ1)
    {k : Fin N} (hk : k ∈ predictionIndexSet i j) :
    predictionBStar
      (fun a b => RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) Φ s a b Z)
      (predictionIndexSet i j)
      (predictionBStarPow
        (fun a b => RieszChaos.ProofsB.S10.predictionJ row N (signB row N) Φ s a b Z)
        (predictionIndexSet i j) (n - 1) (fun _ => (1 : ℝ))) k ≤ 2 * ρ1 := by
  classical
  set I := predictionIndexSet i j
  set J0 : Fin N → Fin N → ℝ := fun a b =>
    RieszChaos.ProofsB.S10.predictionJ row N (signB row N) Φ s a b Z
  set J1 : Fin N → Fin N → ℝ := fun a b =>
    RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) Φ s a b Z
  have hJ0nn : ∀ a b, a ∈ I → b ∈ I → 0 ≤ J0 a b := fun a b _ _ =>
    RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inl rfl) Φ s a b Z
  have hJ1nn : ∀ a b, a ∈ I → b ∈ I → 0 ≤ J1 a b := fun a b _ _ =>
    RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN (Or.inr rfl) Φ s a b Z
  have hprefix : predictionBStarPow J0 I (n - 1) (fun _ => (1 : ℝ)) k ≤ 1 := by
    have h := predictionBStarPow_sup_bound (J := J0) (I := I) hJ0nn
      (rho := ρ0) (M := 1) hρ0 (by norm_num) hrow0
      (fun p _ => zero_le_one) (fun p _ => le_rfl) (n - 1) k hk
    have h1 : (2 * ρ0) ^ (n - 1) ≤ 1 := pow_le_one₀ (by linarith) hevent
    have := mul_le_mul h1 (le_refl (1 : ℝ)) zero_le_one zero_le_one
    simpa using le_trans h this
  unfold predictionBStar
  calc ∑ p ∈ I, J1 k p *
        (predictionBStarPow J0 I (n - 1) (fun _ => (1 : ℝ)) k +
          predictionBStarPow J0 I (n - 1) (fun _ => (1 : ℝ)) p)
      ≤ ∑ p ∈ I, J1 k p * 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hk1 := hprefix
        have hp1 : predictionBStarPow J0 I (n - 1) (fun _ => (1 : ℝ)) p ≤ 1 := by
          have h := predictionBStarPow_sup_bound (J := J0) (I := I) hJ0nn
            (rho := ρ0) (M := 1) hρ0 (by norm_num) hrow0
            (fun p _ => zero_le_one) (fun p _ => le_rfl) (n - 1) p hp
          have h1 : (2 * ρ0) ^ (n - 1) ≤ 1 := pow_le_one₀ (by linarith) hevent
          have := mul_le_mul h1 (le_refl (1 : ℝ)) zero_le_one zero_le_one
          simpa using le_trans h this
        exact mul_le_mul_of_nonneg_left (by linarith) (hJ1nn k p hk hp)
    _ = predictionRowSum J1 I k * 2 := by
        rw [predictionRowSum, Finset.sum_mul]
    _ ≤ ρ1 * 2 := mul_le_mul_of_nonneg_right (hrow1 k hk) (by norm_num)
    _ = 2 * ρ1 := by ring

lemma m2_tailOne_crude_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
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
    have hbd := RieszChaos.ProofsB.S11.m2_predictionJMatrix_bound (flow := flow) (s := s)
      hframe hrow hN (Or.inl rfl) hs a b Z
    have hnn := hJ0nn a b
    have habs : |J0 a b| ≤ m2CJ row N (signB row N) := by
      simpa [m2CJ, J0, predictionJMatrix] using hbd
    simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using habs
  have hJ1le : ∀ a b, J1 a b ≤ m2CJ row N (signBPrime row N) := by
    intro a b
    have hbd := RieszChaos.ProofsB.S11.m2_predictionJMatrix_bound (flow := flow) (s := s)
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

lemma m2_measurable_bareLin_one
    {α T : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
    (flow : IndependentVlasovFlow α T f) (row : ScalesRow) (s : ℝ) (n : ℕ)
    (i j : Fin N) (C0 : ℝ) (k : Fin N) :
    Measurable (fun Z : Config N =>
      bareLin row N flow.Φ s n i j Z C0 (fun _ => (1 : ℝ)) k) := by
  classical
  have heq : (fun Z : Config N =>
        bareLin row N flow.Φ s n i j Z C0 (fun _ => (1 : ℝ)) k) =
      fun Z : Config N => ∑ p : Fin N, bareLin row N flow.Φ s n i j Z C0
        (fun q => if q = p then (1 : ℝ) else 0) k := by
    funext Z
    exact m2_bareLin_one_eq_sum_basis row flow.Φ s n i j Z C0 k
  rw [heq]
  exact Finset.measurable_sum _ fun p _ => measurable_bareLin_basis flow row s n i j C0 p k

lemma m2_good_bound_bare_le
    {row : ScalesRow} (hrow : IsSignScaleRow row) {N n : ℕ} (hN : 1 ≤ N)
    {C0 K1 : ℝ} (hC0 : 0 ≤ C0) (hK1 : 0 ≤ K1) :
    (N : ℝ) * (1 + 2 * (n : ℝ) * (K1 * predictionTarget row N 1) +
        C0 * (2 * (K1 * predictionTarget row N 1))) + 1 ≤
      (2 + 2 * ((n : ℝ) + C0) * K1) *
        (N : ℝ) ^ (1 + predictionA1 row + predictionKappa) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set E1 : ℝ := predictionA1 row + predictionKappa with hE1def
  have hE1pos : 0 < E1 := by
    have := predictionA1_pos row hrow
    have := predictionKappa_pos
    dsimp [E1]; linarith
  have hT : predictionTarget row N 1 = (N : ℝ) ^ E1 := by
    simp [predictionTarget, E1]
  have hNE : (1 : ℝ) ≤ (N : ℝ) ^ E1 := Real.one_le_rpow hN1 hE1pos.le
  have hNpow : (N : ℝ) ^ (1 + predictionA1 row + predictionKappa) =
      (N : ℝ) * (N : ℝ) ^ E1 := by
    rw [show (1 : ℝ) + predictionA1 row + predictionKappa = 1 + E1 by dsimp [E1]; ring]
    rw [Real.rpow_add hNpos, Real.rpow_one]
  rw [hT, hNpow]
  have hA : (N : ℝ) ≤ (N : ℝ) * (N : ℝ) ^ E1 := by
    simpa using mul_le_mul_of_nonneg_left hNE hNpos.le
  have hB : (1 : ℝ) ≤ (N : ℝ) * (N : ℝ) ^ E1 := by
    calc (1 : ℝ) ≤ (N : ℝ) := hN1
      _ ≤ (N : ℝ) * (N : ℝ) ^ E1 := hA
  have hstep : (N : ℝ) * (1 + 2 * (n : ℝ) * (K1 * (N : ℝ) ^ E1) +
        C0 * (2 * (K1 * (N : ℝ) ^ E1))) + 1 =
      (N : ℝ) + 2 * ((n : ℝ) + C0) * K1 * ((N : ℝ) * (N : ℝ) ^ E1) + 1 := by ring
  rw [hstep]
  nlinarith [hA, hB]


end RieszChaos.ProofsB.S11.M2
