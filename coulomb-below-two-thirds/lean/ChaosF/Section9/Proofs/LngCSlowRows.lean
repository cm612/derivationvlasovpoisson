module

public import ChaosF.Section9.Proofs.LngCSlowInternal
public import ChaosF.Section9.Proofs.LngBMembers

/-! # Summing the slow spatial penalty over the current labels -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set Classical

lemma lngC_slow_rows {N : ℕ} (D : Block N) (H : Entries N) (hN : 2 ≤ N)
    (j : cp_Lat → Fin N) (d : cp_Lat → Pos) (S : Finset cp_Lat) {c C₁ : ℝ} {m : ℕ}
    (hc : 0 ≤ c) (hA : (par D).Admissible N c C₁ m) {n : ℕ} {Cs t : ℝ}
    (hH : IsHistory D H) (hp : Prefix D H Cs n t) (ht : t ≤ 2 * (par D).H)
    {L a U σ u Cp : ℝ} (hu : u ∈ Ico 0 t) (hU : (par D).Wr / 4 ≤ U)
    (hR : 32*U ≤ (par D).R1 N) (ha : 0 < a) (hCp : 0 ≤ Cp) (hL : 0 ≤ L) :
    ∑ i ∈ cur D H u, ∑ l ∈ cur D H u, lngC_slow_p D H n j d L a U σ u Cp S i l ≤
      2048 * C₁^4 * (N:ℝ)^(-(par D).ν) *
        (D.k * (Cp * (1/a)) + U * ∑ e ∈ S, ∑ i ∈ cur D H u, lngC_slow_q D j d L a U σ u e i) := by
  let B := cur D H u
  let K := 2048 * C₁^4 * (N:ℝ)^(-(par D).ν)
  let Q (e : cp_Lat) (i : Fin N) := lngC_slow_q D j d L a U σ u e i
  have hν : 0 ≤ (par D).ν := by norm_num [par, eta]
  have hε : 0 < D.ε := hA.pos.2.2.1
  have hcard : (B.card : ℝ) ≤ D.k :=
    (Nat.cast_le.mpr (Finset.card_le_card (lngB_cur_subset D H hH hp.1 hu.2))).trans hp.2.1
  have hmem := lngB_members_prefix D H hH hp.1 hu
  have hrow (i : Fin N) : ∑ l ∈ B, lngC_slow_p D H n j d L a U σ u Cp S i l ≤
      K * (Cp * (1/a) + U * ∑ e ∈ S, Q e i) := by
    have hQ : 0 ≤ ∑ e ∈ S, Q e i :=
      Finset.sum_nonneg fun e _ => lngC_slow_Q_nonneg hL hε _ _ _ _
    have h := lngC_slow_pen_row (par D) hN hc hν hA (A := before D H n)
      (entry := entry D H) (γ := D.γ) ⟨hu.1, hu.2.le.trans ht⟩ hU hR i ha hCp hQ
    rw [hmem] at h
    exact h
  calc
    _ ≤ ∑ i ∈ B, K * (Cp * (1/a) + U * ∑ e ∈ S, Q e i) :=
      Finset.sum_le_sum fun i _ => hrow i
    _ = K * ((B.card : ℝ) * (Cp * (1/a)) + U * ∑ e ∈ S, ∑ i ∈ B, Q e i) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, Finset.sum_comm (s := B)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_right hcard
        (mul_nonneg hCp (one_div_nonneg.mpr ha.le))) _) (by dsimp only [K]; positivity)

end ChaosF.Proofs
