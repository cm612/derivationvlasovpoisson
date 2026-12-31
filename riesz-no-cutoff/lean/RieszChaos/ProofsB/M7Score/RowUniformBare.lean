module

public import RieszChaos.ProofsB.S11.M2.M2BareDecomp

/-!
# Uniform one-row `bare_decomp` field

The coefficient-sum proof `M2.bareCoeff_sum_eventually` uses only the
uniform one-row row-sum control `predictionRowSum_J_good_row_uniform_proved`
and filter events independent of the time `s`.  This module replays that
argument with `s` inside the quantifiers and on the one-row good event,
and assembles the resulting uniform `bare_decomp` field of `S11InputRow`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.S11RowMigrate

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.S11.M2

lemma predictionRowSum_I_le_of_good_row
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ}
    {K : ℝ} {Z : Config N}
    (hK : ∀ (a b : Fin N), s ∈ Set.Icc (0 : ℝ) T → ∀ Z : Config N,
        PredictionGoodRow 1 α T f χ row flow s N Z →
        predictionRowSum
          (fun k p => RieszChaos.ProofsB.S10.predictionJ row N
            (predictionRadii row N 0) flow.Φ s k p Z)
          (predictionIndexSet a b) a ≤ K * predictionTarget row N 0)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (i j : Fin N) (hgood : PredictionGoodRow 1 α T f χ row flow s N Z)
    {k : Fin N} (hk : k ∈ predictionIndexSet i j) :
    predictionRowSum
      (fun a b => RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s a b Z)
      (predictionIndexSet i j) k ≤ K * predictionTarget row N 0 := by
  classical
  have hrow0 : predictionRadii row N 0 = signB row N := predictionRadii_zero row N
  have hle := hK k j hs Z hgood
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

lemma predictionRowSum_I_le_of_good_fine_row
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {s : ℝ} {N : ℕ}
    {K : ℝ} {Z : Config N}
    (hK : ∀ (a b : Fin N), s ∈ Set.Icc (0 : ℝ) T → ∀ Z : Config N,
        PredictionGoodRow 1 α T f χ row flow s N Z →
        predictionRowSum
          (fun k p => RieszChaos.ProofsB.S10.predictionJ row N
            (predictionRadii row N 1) flow.Φ s k p Z)
          (predictionIndexSet a b) a ≤ K * predictionTarget row N 1)
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N) (hs : s ∈ Set.Icc (0 : ℝ) T)
    (i j : Fin N) (hgood : PredictionGoodRow 1 α T f χ row flow s N Z)
    {k : Fin N} (hk : k ∈ predictionIndexSet i j) :
    predictionRowSum
      (fun a b => RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) flow.Φ s a b Z)
      (predictionIndexSet i j) k ≤ K * predictionTarget row N 1 := by
  classical
  have hrow1 : predictionRadii row N 1 = signBPrime row N := predictionRadii_one row N
  have hle := hK k j hs Z hgood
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

theorem bareCoeff_sum_row_uniform
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {C0 : ℝ}
    (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hC0 : 0 ≤ C0) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j → ∀ Z : Config N,
        PredictionGoodRow 1 α T f χ row flow s N Z →
          ∑ p : Fin N, bareCoeff α χ row N flow.Φ s n i j Z C0 p ≤
            C * (N : ℝ) ^ η / (N : ℝ) := by
  intro η hη
  obtain ⟨K, hK0, hK⟩ :=
    RieszChaos.ProofsB.S10.RowS9.predictionRowSum_J_good_row_uniform_proved
      (α := α) (T := T) (f := f) (χ := χ) (row := row) (flow := flow)
      (C := 1) (by norm_num) hbase hframe hχ hrow hα hd (0 : Fin 2)
  obtain ⟨K1, hK10, hK1⟩ :=
    RieszChaos.ProofsB.S10.RowS9.predictionRowSum_J_good_row_uniform_proved
      (α := α) (T := T) (f := f) (χ := χ) (row := row) (flow := flow)
      (C := 1) (by norm_num) hbase hframe hχ hrow hα hd (1 : Fin 2)
  set E0 : ℝ := -predictionA0 row + predictionKappa with hE0def
  set E1 : ℝ := predictionA1 row + predictionKappa with hE1def
  have hE0neg : E0 < 0 := by
    have := predictionKappa_lt_A0 row hrow
    dsimp [E0]; linarith
  have hE01neg : E0 + E1 < 0 := by
    have := m2_A1_add_two_kappa_lt_A0 row hrow
    dsimp [E0, E1]; linarith
  have hρ0ev : ∀ᶠ N : ℕ in atTop, 2 * (K * predictionTarget row N 0) ≤ 1 := by
    have h := eventually_const_mul_rpow_le_rpow (C := 2 * K) (p := E0) (q := 0)
      (by positivity) hE0neg
    filter_upwards [h] with N hN
    have ht : predictionTarget row N 0 = (N : ℝ) ^ E0 := by
      simp [predictionTarget, E0]
    rw [ht]
    have h' : (2 * K) * (N : ℝ) ^ E0 ≤ 1 := by simpa using hN
    calc 2 * (K * (N : ℝ) ^ E0) = (2 * K) * (N : ℝ) ^ E0 := by ring
      _ ≤ 1 := h'
  have hη0ev : ∀ᶠ N : ℕ in atTop, K * predictionTarget row N 0 ≤ (N : ℝ) ^ η := by
    have h := eventually_const_mul_rpow_le_rpow (C := K) (p := E0) (q := η)
      hK0 (by linarith)
    filter_upwards [h] with N hN
    have ht : predictionTarget row N 0 = (N : ℝ) ^ E0 := by
      simp [predictionTarget, E0]
    rwa [ht]
  have hη1ev : ∀ᶠ N : ℕ in atTop,
      2 * ((n : ℝ) + C0) * K * K1 * (N : ℝ) ^ (E0 + E1) ≤ (N : ℝ) ^ η := by
    have h := eventually_const_mul_rpow_le_rpow
      (C := 2 * ((n : ℝ) + C0) * K * K1) (p := E0 + E1) (q := η)
      (by positivity) (by linarith)
    exact h
  refine ⟨3, by norm_num, ?_⟩
  filter_upwards [hρ0ev, hη0ev, hη1ev, eventually_ge_atTop (1 : ℕ)] with N hρ0small hη0 hη1 hN1
  intro s hs i j hij Z hgood
  have hK_s : ∀ (a b : Fin N), s ∈ Set.Icc (0 : ℝ) T → ∀ Z : Config N,
      PredictionGoodRow 1 α T f χ row flow s N Z →
      predictionRowSum
        (fun k p => RieszChaos.ProofsB.S10.predictionJ row N
          (predictionRadii row N 0) flow.Φ s k p Z)
        (predictionIndexSet a b) a ≤ K * predictionTarget row N 0 := by
    intro a b hsN Z hG
    simpa using hK N hN1 a b s hsN Z hG
  have hK1_s : ∀ (a b : Fin N), s ∈ Set.Icc (0 : ℝ) T → ∀ Z : Config N,
      PredictionGoodRow 1 α T f χ row flow s N Z →
      predictionRowSum
        (fun k p => RieszChaos.ProofsB.S10.predictionJ row N
          (predictionRadii row N 1) flow.Φ s k p Z)
        (predictionIndexSet a b) a ≤ K1 * predictionTarget row N 1 := by
    intro a b hsN Z hG
    simpa using hK1 N hN1 a b s hsN Z hG
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  set I := predictionIndexSet i j
  set J0 : Fin N → Fin N → ℝ :=
    fun a b => RieszChaos.ProofsB.S10.predictionJ row N (signB row N) flow.Φ s a b Z
  set J1 : Fin N → Fin N → ℝ :=
    fun a b => RieszChaos.ProofsB.S10.predictionJ row N (signBPrime row N) flow.Φ s a b Z
  set ρ0 : ℝ := K * predictionTarget row N 0
  set ρ1 : ℝ := K1 * predictionTarget row N 1
  have hT0pos : 0 < predictionTarget row N 0 := predictionTarget_pos row hrow hN1 0
  have hT1pos : 0 < predictionTarget row N 1 := predictionTarget_pos row hrow hN1 1
  have hρ00 : 0 ≤ ρ0 := mul_nonneg hK0 hT0pos.le
  have hρ10 : 0 ≤ ρ1 := mul_nonneg hK10 hT1pos.le
  have hJ0nn : ∀ a b, 0 ≤ J0 a b := fun a b =>
    RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN1 (Or.inl rfl) flow.Φ s a b Z
  have hJ1nn : ∀ a b, 0 ≤ J1 a b := fun a b =>
    RieszChaos.ProofsB.S10.predictionJ_nonneg hrow hN1 (Or.inr rfl) flow.Φ s a b Z
  have hrow0 : ∀ k ∈ I, predictionRowSum J0 I k ≤ ρ0 := by
    intro k hk
    have h := predictionRowSum_I_le_of_good_row (K := K) (hK := hK_s)
      hrow hN1 hs i j hgood hk
    simpa [ρ0, J0, I] using h
  have hrow0i : predictionRowSum J0 I i ≤ ρ0 := by
    have h := hK_s i j hs Z hgood
    have hrad : predictionRadii row N 0 = signB row N := predictionRadii_zero row N
    simpa [ρ0, J0, I, hrad] using h
  have hrow1 : ∀ k ∈ I, predictionRowSum J1 I k ≤ ρ1 := by
    intro k hk
    have h := predictionRowSum_I_le_of_good_fine_row (K := K1) (hK := hK1_s)
      hrow hN1 hs i j hgood hk
    simpa [ρ1, J1, I] using h
  have hpow_le : ∀ r : ℕ, ∀ k ∈ I,
      predictionBStarPow J0 I r (fun _ => (1 : ℝ)) k ≤ (2 * ρ0) ^ r := by
    intro r k hk
    have h := predictionBStarPow_sup_bound (J := J0) (I := I)
      (fun a b _ _ => hJ0nn a b)
      (rho := ρ0) (M := 1) hρ00 (by norm_num) hrow0
      (fun p _ => zero_le_one) (fun p _ => le_rfl) r k hk
    simpa using h
  have hpow_le1 : ∀ r : ℕ, ∀ k ∈ I,
      predictionBStarPow J0 I r (fun _ => (1 : ℝ)) k ≤ 1 := by
    intro r k hk
    have h := hpow_le r k hk
    have h2 : (2 * ρ0) ^ r ≤ 1 := pow_le_one₀ (by linarith) hρ0small
    exact le_trans h h2
  set S : Fin N → ℝ := fun p =>
    ∑ r ∈ Finset.range (n - 1), predictionBStarPow J0 I r (fun _ => (1 : ℝ)) p
  have hSle : ∀ p ∈ I, S p ≤ (n : ℝ) := by
    intro p hp
    calc S p ≤ ∑ _r ∈ Finset.range (n - 1), (1 : ℝ) :=
          Finset.sum_le_sum fun r _ => hpow_le1 r p hp
      _ = ((n - 1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      _ ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hBS : ∀ k ∈ I, predictionBStar J1 I S k ≤ 2 * ρ1 * (n : ℝ) := by
    intro k hk
    unfold predictionBStar
    calc ∑ p ∈ I, J1 k p * (S k + S p)
        ≤ ∑ p ∈ I, J1 k p * (2 * (n : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          exact mul_le_mul_of_nonneg_left
            (by linarith [hSle k hk, hSle p hp]) (hJ1nn k p)
      _ = predictionRowSum J1 I k * (2 * (n : ℝ)) := by
          rw [predictionRowSum, Finset.sum_mul]
      _ ≤ ρ1 * (2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (hrow1 k hk) (by positivity)
      _ = 2 * ρ1 * (n : ℝ) := by ring
  have hBT : ∀ k ∈ I, predictionBStar J1 I
      (predictionBStarPow J0 I (n - 1) (fun _ => (1 : ℝ))) k ≤ 2 * ρ1 := by
    intro k hk
    unfold predictionBStar
    calc ∑ p ∈ I, J1 k p *
          (predictionBStarPow J0 I (n - 1) (fun _ => (1 : ℝ)) k +
            predictionBStarPow J0 I (n - 1) (fun _ => (1 : ℝ)) p)
        ≤ ∑ p ∈ I, J1 k p * 2 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hk1 := hpow_le1 (n - 1) k hk
          have hp1 := hpow_le1 (n - 1) p hp
          exact mul_le_mul_of_nonneg_left (by linarith) (hJ1nn k p)
      _ = predictionRowSum J1 I k * 2 := by
          rw [predictionRowSum, Finset.sum_mul]
      _ ≤ ρ1 * 2 := mul_le_mul_of_nonneg_right (hrow1 k hk) (by norm_num)
      _ = 2 * ρ1 := by ring
  have hbare1 : ∀ k ∈ I, bareLin row N flow.Φ s n i j Z C0 (fun _ => (1 : ℝ)) k ≤
      1 + 2 * (n : ℝ) * ρ1 + C0 * (2 * ρ1) := by
    intro k hk
    rw [bareLin_eq_formula]
    have hBSk := hBS k hk
    have hBTk := hBT k hk
    have hterm := mul_le_mul_of_nonneg_left hBTk hC0
    change (1 : ℝ) + predictionBStar J1 I S k +
        C0 * predictionBStar J1 I
          (predictionBStarPow J0 I (n - 1) (fun _ => (1 : ℝ))) k ≤ _
    linarith
  have hsum_eq := sum_bareCoeff_eq α χ row flow.Φ s n i j Z C0
  rw [hsum_eq]
  have hJsum : ∑ k ∈ I, J0 i k * bareLin row N flow.Φ s n i j Z C0 (fun _ => (1 : ℝ)) k ≤
      ρ0 * (1 + 2 * (n : ℝ) * ρ1 + C0 * (2 * ρ1)) := by
    calc ∑ k ∈ I, J0 i k * bareLin row N flow.Φ s n i j Z C0 (fun _ => (1 : ℝ)) k
        ≤ ∑ k ∈ I, J0 i k * (1 + 2 * (n : ℝ) * ρ1 + C0 * (2 * ρ1)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          exact mul_le_mul_of_nonneg_left (hbare1 k hk) (hJ0nn i k)
      _ = predictionRowSum J0 I i * (1 + 2 * (n : ℝ) * ρ1 + C0 * (2 * ρ1)) := by
          rw [predictionRowSum, Finset.sum_mul]
      _ ≤ ρ0 * (1 + 2 * (n : ℝ) * ρ1 + C0 * (2 * ρ1)) :=
          mul_le_mul_of_nonneg_right hrow0i (by positivity)
  have hpowE : ((N : ℝ) ^ E0) = predictionTarget row N 0 := by
    simp [predictionTarget, E0]
  have hpowE1 : (N : ℝ) ^ E1 = predictionTarget row N 1 := by
    simp [predictionTarget, E1]
  have hρprod : ρ0 * ρ1 = K * K1 * (N : ℝ) ^ (E0 + E1) := by
    dsimp [ρ0, ρ1]
    rw [← hpowE, ← hpowE1]
    calc K * (N : ℝ) ^ E0 * (K1 * (N : ℝ) ^ E1)
        = (K * K1) * ((N : ℝ) ^ E0 * (N : ℝ) ^ E1) := by ring
      _ = (K * K1) * (N : ℝ) ^ (E0 + E1) := by rw [← Real.rpow_add hNpos]
  have hNη1 : (1 : ℝ) ≤ (N : ℝ) ^ η := Real.one_le_rpow (by exact_mod_cast hN1) hη.le
  have hmain : 1 + ∑ k ∈ I, J0 i k * bareLin row N flow.Φ s n i j Z C0 (fun _ => (1 : ℝ)) k ≤
      3 * (N : ℝ) ^ η := by
    have hstep : 1 + ∑ k ∈ I, J0 i k * bareLin row N flow.Φ s n i j Z C0 (fun _ => (1 : ℝ)) k
        ≤ 1 + ρ0 + 2 * ((n : ℝ) + C0) * (ρ0 * ρ1) := by
      have h1 := hJsum
      have h2 : ρ0 * (1 + 2 * (n : ℝ) * ρ1 + C0 * (2 * ρ1)) =
          ρ0 + 2 * ((n : ℝ) + C0) * (ρ0 * ρ1) := by ring
      linarith
    have hρ0le : ρ0 ≤ (N : ℝ) ^ η := by simpa [ρ0] using hη0
    have hprodle : 2 * ((n : ℝ) + C0) * (ρ0 * ρ1) ≤ (N : ℝ) ^ η := by
      rw [hρprod]
      have hc : 2 * ((n : ℝ) + C0) * (K * K1 * (N : ℝ) ^ (E0 + E1)) =
          2 * ((n : ℝ) + C0) * K * K1 * (N : ℝ) ^ (E0 + E1) := by ring
      rw [hc]
      exact hη1
    linarith [hstep, hρ0le, hprodle, hNη1]
  calc (1 / (N : ℝ)) * (1 + ∑ k ∈ I, J0 i k *
        bareLin row N flow.Φ s n i j Z C0 (fun _ => (1 : ℝ)) k)
      ≤ (1 / (N : ℝ)) * (3 * (N : ℝ) ^ η) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = 3 * (N : ℝ) ^ η / (N : ℝ) := by rw [div_eq_mul_inv]; ring


/-- Uniform one-row `bare_decomp` field of `S11InputRow`: the coefficients
are the explicit `bareCoeff` functions, and all clauses follow from the
uniform coefficient-sum bound plus the closed fixed-`s` regularity lemmas. -/
theorem bare_decomp_row_uniform_proved
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {C0 : ℝ}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f flow.Φ)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α) (hC0 : 0 ≤ C0) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ (i j : Fin N), i ≠ j →
        ∃ (ci cj : Config N → Fin N → ℝ),
          (∀ (Z : Config N) (p : Fin N), 0 ≤ ci Z p) ∧
          (∀ Z : Config N, PredictionGoodRow 1 α T f χ row flow s N Z →
            ∑ p : Fin N, ci Z p ≤ C * (N : ℝ) ^ η / (N : ℝ)) ∧
          (∀ (W : Config N) (z : Phase) (p : Fin N),
            ci (Function.update W j z) p = ci W p) ∧
          (∀ p : Fin N, Measurable (fun Z' : Config N => ci Z' p)) ∧
          (∀ p : Fin N, Integrable (fun Z' : Config N => ci Z' p) (productLaw f s N)) ∧
          (∀ Z : Config N, PredictionGoodRow 1 α T f χ row flow s N Z →
            trpredBare α f χ row N flow.Φ s n i j Z C0 =
              ∑ p : Fin N, ci Z p * wbpKPair α (Z p) (Z j)) ∧
          (∀ (Z : Config N) (p : Fin N), 0 ≤ cj Z p) ∧
          (∀ Z : Config N, PredictionGoodRow 1 α T f χ row flow s N Z →
            ∑ p : Fin N, cj Z p ≤ C * (N : ℝ) ^ η / (N : ℝ)) ∧
          (∀ (W : Config N) (z : Phase) (p : Fin N),
            cj (Function.update W i z) p = cj W p) ∧
          (∀ p : Fin N, Measurable (fun Z' : Config N => cj Z' p)) ∧
          (∀ p : Fin N, Integrable (fun Z' : Config N => cj Z' p) (productLaw f s N)) ∧
          (∀ Z : Config N, PredictionGoodRow 1 α T f χ row flow s N Z →
            trpredBare α f χ row N flow.Φ s n j i Z C0 =
              ∑ p : Fin N, cj Z p * wbpKPair α (Z p) (Z i)) := by
  intro η hη
  obtain ⟨C, hC0', hev⟩ :=
    bareCoeff_sum_row_uniform (n := n) (C0 := C0) hbase hframe hχ hrow hα hd hC0 η hη
  refine ⟨C, hC0', ?_⟩
  filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with N hsumN hN
  intro s hs i j hij
  let ci : Config N → Fin N → ℝ :=
    fun Z p => bareCoeff α χ row N flow.Φ s n i j Z C0 p
  let cj : Config N → Fin N → ℝ :=
    fun Z p => bareCoeff α χ row N flow.Φ s n j i Z C0 p
  refine ⟨ci, cj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Z p
    exact bareCoeff_nonneg α χ row flow.Φ s n i j Z hN hrow hC0 p
  · intro Z hgood
    exact hsumN s hs i j hij Z hgood
  · intro W z p
    exact bareCoeff_update_of_ne α χ row flow.Φ s n i j W z C0 p hij
  · intro p
    exact measurable_bareCoeff flow α χ row s n i j C0 p
  · intro p
    exact integrable_bareCoeff (n := n) (C0 := C0) hbase hframe hχ hrow hα hd hs hC0 hN p
  · intro Z hgood
    exact trpredBare_eq_sum_bareCoeff α f χ row flow.Φ s n i j Z C0
  · intro Z p
    exact bareCoeff_nonneg α χ row flow.Φ s n j i Z hN hrow hC0 p
  · intro Z hgood
    exact hsumN s hs j i (Ne.symm hij) Z hgood
  · intro W z p
    exact bareCoeff_update_of_ne α χ row flow.Φ s n j i W z C0 p (Ne.symm hij)
  · intro p
    exact measurable_bareCoeff flow α χ row s n j i C0 p
  · intro p
    exact integrable_bareCoeff (n := n) (C0 := C0) hbase hframe hχ hrow hα hd hs hC0 hN p
  · intro Z hgood
    exact trpredBare_eq_sum_bareCoeff α f χ row flow.Φ s n j i Z C0


end RieszChaos.ProofsB.S11RowMigrate
