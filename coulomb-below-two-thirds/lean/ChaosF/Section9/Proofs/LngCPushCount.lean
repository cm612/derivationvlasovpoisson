module

public import ChaosF.Section9.Proofs.LngCPushEdges
public import ChaosF.Section9.Proofs.LngCPushBins
public import ChaosF.Section9.Proofs.LngCPushBinLists
public import ChaosF.Section9.Proofs.LngCPushBinTest
public import ChaosF.Section9.Proofs.LngCPushCap

/-! Count disjoint push-partner pairs by a fixed number of speed bins. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest sc)
open S9 Set Classical
open scoped BigOperators

/-- The partner-visit tests bound the number of disjoint push edges by any fixed fraction of `D.k`. -/
theorem lngC_push_count (P : Pm) (hm : 2 ≤ P.m) (hκ : 0 < P.κ ∧ P.κ ≤ 1 / 1000000)
    (hC : 0 < P.C) (θ : ℝ) (hθ : 0 < θ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ D : Block N, BetaRange D.β → likelihoodScale N ≤ D.k →
      PartnerVisit P D → ∀ S : Finset ℝ, (S.card : ℝ) ≤ (N : ℝ) ^ P.κ →
        (∀ x, x ∈ S ↔ IsLvl N x) → ∀ L : ℝ → Finset VisitTest,
          (∀ x, IsLvl N x → FinalList P D (sc xD N) x (L x)) →
          ∀ M : Finset (Fin N × Fin N), Apart D M → (∀ e ∈ M, lngC_push_edge P D L e) →
            (M.card : ℝ) ≤ θ * D.k := by
  obtain ⟨B, hB, hround⟩ := lngC_push_bins
  let δ := θ / (2 * ((B.card : ℝ) + 1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨N₀, hN₀⟩ := lngC_push_cap P hκ.1 hC δ hδ
  refine ⟨N₀, ?_⟩
  intro N hlarge hN D hβ hk hp S hSc hS L hL M hM hedge
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hk₀ : 0 ≤ D.k := (Real.rpow_nonneg (Nat.cast_nonneg N) _ : 0 ≤ likelihoodScale N).trans hk
  have hLv : 0 ≤ P.Lv N := by unfold Pm.Lv; positivity
  let F (b : ℝ) := M.filter fun e =>
    ∃ x, IsLvl N x ∧ xVp x ≤ b ∧ b ≤ xVp x + 1 / 1000 ∧
      (∃ τ ∈ L x, ∃ u, Hits P D τ u e.1) ∧
      Meets D (P.Lv N * sc (xT + (if Sec D e.2 then xf else xD)) N)
        (P.Lv N * sc (xVp x) N) e.1 e.2
  have hcover : M ⊆ B.biUnion F := by
    intro e he
    obtain ⟨_, x, hx, hhit, hmeet⟩ := hedge e he
    obtain ⟨b, hb, hxb, hbx⟩ := hround x hx.1
    refine Finset.mem_biUnion.2 ⟨b, hb, ?_⟩
    simp only [F, Finset.mem_filter]
    exact ⟨he, x, hx, hxb, hbx, hhit, hmeet⟩
  have hcount (b : ℝ) (hb : b ∈ B) : ((F b).card : ℝ) ≤ 2 * (δ * D.k) := by
    obtain ⟨A, hA, hsub, hcard, hmean⟩ := lngC_push_bin_lists hN P D hβ hk₀ hκ S hSc hS L hL b
    have hFM : F b ⊆ M := by dsimp only [F]; exact Finset.filter_subset _ _
    refine lngC_push_bin_test hN P D hm hp b (hB b hb) A hA hmean δ
      (fun q hq => hN₀ N hlarge hN D.k A.card q hk hcard hq) (F b)
      (lngC_push_apart_mono hM hFM) ?_
    intro e he
    have heM := hFM he
    simp only [F, Finset.mem_filter] at he
    obtain ⟨_, x, hx, hxb, hbx, ⟨τ, hτ, u, hu⟩, v, hv, hpos, hvel⟩ := he
    have hV : sc (xVp x) N ≤ sc b N := Real.rpow_le_rpow_of_exponent_le hN₁ hxb
    exact ⟨(hedge e heM).1, ⟨τ, hsub x hx hbx hτ, u, hu⟩, v, hv, hpos,
      hvel.trans (mul_le_mul_of_nonneg_left hV hLv)⟩
  have hset : M.card ≤ ∑ b ∈ B, (F b).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hδB : (B.card : ℝ) * (2 * δ) ≤ θ := by
    dsimp only [δ]
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith only [hθ]
  calc
    (M.card : ℝ) ≤ ∑ b ∈ B, ((F b).card : ℝ) := by exact_mod_cast hset
    _ ≤ ∑ _b ∈ B, (2 * (δ * D.k)) := Finset.sum_le_sum hcount
    _ = (B.card : ℝ) * (2 * δ) * D.k := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hδB hk₀

end ChaosF.Proofs
