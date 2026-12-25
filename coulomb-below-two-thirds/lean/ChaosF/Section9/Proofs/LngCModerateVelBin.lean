module

public import ChaosF.Section9.Proofs.LngCModerateCost
public import ChaosF.Section9.Proofs.LngCPushUnion

/-! # The combined visit list for a moderate velocity bin -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest sc)
open S9 Classical

theorem lngC_mod_vel_bin {N : ℕ} (hN : 2 ≤ N) (P : Pm) (D : Block N)
    (hβ : BetaRange D.β) (hk : 0 ≤ D.k) (hk' : D.k ≤ P.CR * likelihoodScale N)
    (hCR : P.CR ≤ (N : ℝ) ^ P.κ) (hκ : 0 < P.κ ∧ P.κ ≤ 1 / 1000000)
    (D' : ℝ) (hD' : 0 < D') (S : Finset ℝ) (hs : (S.card : ℝ) ≤ (N : ℝ) ^ P.κ)
    (hS : ∀ x, x ∈ S ↔ IsLvl N x) (L : ℝ → Finset VisitTest)
    (hL : ∀ x, IsLvl N x → FinalList P D D' x (L x)) (b : ℝ) :
    ∃ A : Finset VisitTest, (∀ τ ∈ A, LOk P D τ) ∧
      (∀ x, IsLvl N x → b ≤ xVs x + 1 / 100000 → L x ⊆ A) ∧
      (A.card : ℝ) ≤ (N : ℝ) ^ (-(2 * P.κ)) * (D.k * (sc xD N / D')) ∧
      N * (∑ τ ∈ A, cost τ * sc b N ^ 3) ≤ (N : ℝ) ^ (-(2 * P.κ)) * (sc xD N / D') := by
  let I := S.filter (fun x => b ≤ xVs x + 1 / 100000)
  let A := I.biUnion L
  have hx (x : ℝ) (hix : x ∈ I) : IsLvl N x := (hS x).mp (Finset.mem_filter.mp hix).1
  have hI : (I.card : ℝ) ≤ (N : ℝ) ^ P.κ :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hs
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hQ : 0 ≤ sc xD N / D' := div_nonneg (Real.rpow_nonneg hn.le _) hD'.le
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    obtain ⟨x, hix, hτx⟩ := Finset.mem_biUnion.mp hτ
    exact ((hL x (hx x hix)).ok τ hτx).1
  · intro x hix hb τ hτ
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨(hS x).mpr hix, hb⟩, hτ⟩
  · have hcard : (A.card : ℝ) ≤ ∑ x ∈ I, ((L x).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := I) (t := L))
    exact hcard.trans (lngC_push_sum hN P.κ (D.k * (sc xD N / D')) (mul_nonneg hk hQ)
      I hI (fun x => (L x).card) fun x hix => (hL x (hx x hix)).card)
  · let W := fun τ : VisitTest => cost τ * sc b N ^ 3
    have hsum := lngC_push_union I L W (fun x hix τ hτ =>
      mul_nonneg (lngC_push_nonneg hN ((hL x (hx x hix)).ok τ hτ).1).2
        (pow_nonneg (Real.rpow_nonneg hn.le _) _))
    change (N : ℝ) * (∑ τ ∈ A, W τ) ≤ _
    refine (mul_le_mul_of_nonneg_left hsum hn.le).trans ?_
    rw [Finset.mul_sum]
    refine lngC_push_sum hN P.κ (sc xD N / D') hQ I hI _ fun x hix => ?_
    dsimp only [W]
    rw [← Finset.sum_mul, ← mul_assoc]
    exact lngC_mod_vel_cost hN P D hβ hk hk' hCR hκ D' hD' x (hx x hix).1
      b (Finset.mem_filter.mp hix).2 (L x) (hL x (hx x hix))

end ChaosF.Proofs
