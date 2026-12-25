module

public import ChaosF.Section7.Proofs.PthCompareCard
public import ChaosF.Section7.Proofs.PthCompareSum

/-! # Counting suffix work on pairs with a changed multiplier factor -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

theorem pth_mult_count {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)
    (U : Fin N → ℝ → Pos) (S₀ S : Finset (Fin N)) (κ Λ Λ₁ c A : ℝ) (b : Bool)
    (hN : 2 ≤ N) (hβ : BetaRange F.E.β) (hA : 0 ≤ A)
    (h : MultSums F L b (Z (L.I.from' b)) (yv F L Z U b) κ Λ Λ₁ c S₀ S)
    (f : Fin N → Fin N → ℝ) (hw : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → f i j ≤
      A * ∑ z ∈ shells F.E N, Uw F L b (Z (L.I.from' b)) (yv F L Z U b) κ z (Icc L.I.b L.T') i j)
    (Q : Fin N → Fin N → Prop)
    (hit : ∀ i ∈ S, ∀ j ∈ S, Q i j →
      ∃ k ∈ (S.erase i).erase j, Chg F L b (Z (L.I.from' b)) Λ i k) :
    pth_total S Q f ≤
      A * (8 * logScale N) * (Λ₁ * (N * L.ℓ * scRho N * (ff N * GG N ^ 4))) := by
  let X := Z (L.I.from' b)
  let P := shells F.E N
  let W := fun z => Uw F L b X (yv F L Z U b) κ z (Icc L.I.b L.T')
  let K := Λ₁ * (N * L.ℓ * scRho N * (ff N * GG N ^ 4))
  let n := fun i j => (((S.erase i).erase j).filter (Chg F L b X Λ i)).card
  let V := fun z i j => W z i j * n i j
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hW (z : ℝ) (hz : z ∈ P) (i j : Fin N) : 0 ≤ W z i j := by
    have hz₀ := hε.trans_le (pth_work_shell_range F hN hβ z hz).1
    dsimp only [W, Uw]
    unfold charge
    split <;> positivity
  have hV (z : ℝ) (hz : z ∈ P) (i j : Fin N) : 0 ≤ V z i j :=
    mul_nonneg (hW z hz i j) (Nat.cast_nonneg _)
  have hsum (z : ℝ) (hz : z ∈ P) : pth_total S (fun _ _ => True) (V z) ≤ K := by
    rw [pth_total_all]
    exact h.count z (pth_work_shell_range F hN hβ z hz)
  have hK : 0 ≤ K := by
    let z₀ := max (F.E.ε N) (scRho N / (2 : ℝ) ^ (0 : ℕ))
    have hz₀ : z₀ ∈ P :=
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), rfl⟩
    exact (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hV z₀ hz₀ i j).trans
      (h.count z₀ (pth_work_shell_range F hN hβ z₀ hz₀))
  have hrestrict (z : ℝ) (hz : z ∈ P) : pth_total S Q (W z) ≤ K := by
    calc
      _ ≤ pth_total S Q (V z) := by
        apply pth_total_mono
        intro i hi j hj _ hQ
        obtain ⟨k, hk, hc⟩ := hit i hi j hj hQ
        have hn : 1 ≤ n i j :=
          Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hk, hc⟩⟩
        exact le_mul_of_one_le_right (hW z hz i j) (by exact_mod_cast hn)
      _ ≤ pth_total S (fun _ _ => True) (V z) :=
        pth_total_restrict S Q _ _ (fun _ _ _ => trivial) (fun i _ j _ _ _ => hV z hz i j)
      _ ≤ K := hsum z hz
  calc
    _ ≤ pth_total S Q (fun i j => A * ∑ z ∈ P, W z i j) := pth_total_mono S Q _ _ (fun i hi j hj hij _ =>
      hw i hi j hj hij)
    _ = A * ∑ z ∈ P, pth_total S Q (W z) := by rw [pth_total_mul, pth_total_sum]
    _ ≤ A * (∑ _z ∈ P, K) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hrestrict) hA
    _ = A * ((P.card : ℝ) * K) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ A * ((8 * logScale N) * K) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pth_compare_card F hN hβ) hK) hA
    _ = _ := by dsimp only [K]; ring

end ChaosF.Proofs
