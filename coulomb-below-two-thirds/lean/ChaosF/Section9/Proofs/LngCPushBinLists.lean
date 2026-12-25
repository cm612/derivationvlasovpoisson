module

public import ChaosF.Section9.Proofs.LngCPushPartnerCost
public import ChaosF.Section9.Proofs.LngCPushUnion

/-! # The union of the visit lists for a velocity bin -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest sc)
open S9 Set Classical

theorem lngC_push_bin_lists {N : ℕ} (hN : 2 ≤ N) (P : Pm) (D : Block N)
    (hβ : BetaRange D.β) (hk : 0 ≤ D.k) (hκ : 0 < P.κ ∧ P.κ ≤ 1 / 1000000)
    (S : Finset ℝ) (hs : (S.card : ℝ) ≤ (N : ℝ) ^ P.κ) (hS : ∀ x, x ∈ S ↔ IsLvl N x)
    (L : ℝ → Finset VisitTest) (hL : ∀ x, IsLvl N x → FinalList P D (sc xD N) x (L x))
    (b : ℝ) :
    ∃ A : Finset VisitTest, (∀ τ ∈ A, LOk P D τ) ∧
      (∀ x, IsLvl N x → b ≤ xVp x + 1 / 1000 → L x ⊆ A) ∧
      (A.card : ℝ) ≤ (N : ℝ) ^ (-(2 * P.κ)) * D.k ∧
      ∀ d w : ℝ, (d = xD ∧ w = 0) ∨ (d = xf ∧ w = xrho) →
        sc w N * ((N * ∑ τ ∈ A, τ.mean) * (N * sc xT N * sc (xT + d) N ^ 2 * sc b N ^ 4)) ≤
          (N : ℝ) ^ (-(2 * P.κ)) * D.k := by
  let I := S.filter (fun x => b ≤ xVp x + 1 / 1000)
  let A := I.biUnion L
  have hx (x : ℝ) (hx : x ∈ I) : IsLvl N x := (hS x).mp (Finset.mem_filter.mp hx).1
  have hI : (I.card : ℝ) ≤ (N : ℝ) ^ P.κ :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hs
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsc (y : ℝ) : 0 < sc y N := Real.rpow_pos_of_pos hn _
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    obtain ⟨x, hix, hτx⟩ := Finset.mem_biUnion.mp hτ
    exact ((hL x (hx x hix)).ok τ hτx).1
  · intro x hix hb τ hτ
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨(hS x).mpr hix, hb⟩, hτ⟩
  · have hcard : (A.card : ℝ) ≤ ∑ x ∈ I, ((L x).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := I) (t := L))
    refine hcard.trans (lngC_push_sum hN P.κ D.k hk I hI (fun x => (L x).card) ?_)
    intro x hix
    simpa only [div_self (hsc xD).ne', mul_one] using (hL x (hx x hix)).card
  · intro d w hd
    let K := sc w N * N * (N * sc xT N * sc (xT + d) N ^ 2 * sc b N ^ 4)
    have hK : 0 ≤ K :=
      mul_nonneg (mul_nonneg (hsc w).le hn.le)
        (mul_nonneg (mul_nonneg (mul_nonneg hn.le (hsc xT).le) (sq_nonneg _))
          (pow_nonneg (hsc b).le _))
    have hsum := lngC_push_union I L VisitTest.mean
      (fun x hix τ hτ => (lngC_push_nonneg hN ((hL x (hx x hix)).ok τ hτ).1).1)
    calc
      _ = K * (∑ τ ∈ A, τ.mean) := by dsimp only [K]; ring
      _ ≤ K * (∑ x ∈ I, ∑ τ ∈ L x, τ.mean) := mul_le_mul_of_nonneg_left hsum hK
      _ = ∑ x ∈ I, K * (∑ τ ∈ L x, τ.mean) := Finset.mul_sum ..
      _ ≤ _ := by
        refine lngC_push_sum hN P.κ D.k hk I hI _ fun x hix => ?_
        calc
          _ = sc w N * ((N * ∑ τ ∈ L x, τ.mean) *
              (N * sc xT N * sc (xT + d) N ^ 2 * sc b N ^ 4)) := by dsimp only [K]; ring
          _ ≤ _ :=
            lngC_push_partner_cost hN P D hβ hk hκ x (hx x hix).1 (L x) (hL x (hx x hix)) b
              (Finset.mem_filter.mp hix).2 d w hd

end ChaosF.Proofs
