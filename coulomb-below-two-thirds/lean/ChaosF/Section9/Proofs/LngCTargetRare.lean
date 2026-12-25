module

public import ChaosF.Section9.Proofs.LngCTargetUnion
public import ChaosF.Section9.Proofs.LngCPushCap

/-! # Pooling the discarded target tests before applying the one-visit bound -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest sc live)
open S9 Set Classical

structure lngC_Rare {N : ℕ} (P : Pm) (D : Block N) (K g : ℝ) (L : Finset VisitTest) : Prop where
  card : (L.card : ℝ) ≤ sc (-(3*P.κ)) N * K
  ok : ∀ τ ∈ L, LOk P D τ ∧ g * (N * τ.mean) ≤ 1

lemma lngC_target_rare_union {N : ℕ} (hN : 2 ≤ N) {P : Pm} {D : Block N}
    {K g : ℝ} (hκ : 0 < P.κ) (hK : 0 ≤ K)
    {S : Finset ℝ} (hs : (S.card : ℝ) ≤ sc (P.κ/100) N)
    (L : ℝ → Finset VisitTest) (hc : ∀ u ∈ S, ((L u).card : ℝ) ≤ sc (-5*P.κ) N * K)
    (hok : ∀ u ∈ S, ∀ τ ∈ L u, LOk P D τ ∧ g * (N * τ.mean) ≤ 1) :
    lngC_Rare P D K g (S.biUnion L) := by
  constructor
  · have hcard : ((S.biUnion L).card : ℝ) ≤ ∑ u ∈ S, ((L u).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := S) (t := L))
    exact hcard.trans (lngC_target_pool (b := -5*P.κ) (c := -(3*P.κ)) hN S hs
      (by linarith) hK _ hc)
  intro τ ht
  obtain ⟨u,hu,hτ⟩ := Finset.mem_biUnion.mp ht
  exact hok u hu τ hτ

theorem lngC_target_rare_cap {N : ℕ} (hN : 2 ≤ N) {P : Pm} {D : Block N}
    {K g θ : ℝ} (hK : 0 ≤ K)
    (hcap : ∀ l M : ℝ, l ≤ sc (-(2 * P.κ)) N * K →
      M ≤ sc (-(2 * P.κ)) N * K → cap (N := N) P l M ≤ θ * K)
    {S : Finset ℝ} (hs : (S.card : ℝ) ≤ sc P.κ N)
    (L : ℝ → Finset VisitTest) (hL : ∀ u ∈ S, lngC_Rare P D K g (L u)) :
    (∀ τ ∈ S.biUnion L, LOk P D τ) ∧ cap (N := N) P (S.biUnion L).card
      (g * (N * ∑ τ ∈ S.biUnion L, τ.mean)) ≤ θ * K := by
  have ht (τ : VisitTest) (hτ : τ ∈ S.biUnion L) : LOk P D τ ∧ g * (N * τ.mean) ≤ 1 := by
    obtain ⟨u,hu,hm⟩ := Finset.mem_biUnion.mp hτ
    exact (hL u hu).ok τ hm
  have hc : ((S.biUnion L).card : ℝ) ≤ ∑ u ∈ S, ((L u).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le (s := S) (t := L))
  have hc' := hc.trans (lngC_target_pool (b := -(3*P.κ)) (c := -(2*P.κ)) hN S hs
    (by linarith) hK _ fun u hu => (hL u hu).card)
  refine ⟨fun τ hτ => (ht τ hτ).1, hcap _ _ hc' (le_trans ?_ hc')⟩
  rw [Finset.mul_sum, Finset.mul_sum]
  exact (Finset.sum_le_sum (fun τ hτ => (ht τ hτ).2)).trans_eq (by simp)

end ChaosF.Proofs
