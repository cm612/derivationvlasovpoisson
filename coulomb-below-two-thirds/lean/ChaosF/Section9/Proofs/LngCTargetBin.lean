module

public import ChaosF.Section3.Proofs.GtOmitF4
public import ChaosF.Section9.Proofs.LngCTargetBins
public import ChaosF.Section9.Proofs.LngCTargetPairPool
public import ChaosF.Section9.Proofs.LngCTargetLast

/-! # Two visits in a fixed bin of level exponents -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries VisitTest eH sc live)
open S9 Set Classical

def lngC_FirstOk {N : ℕ} (P : Pm) (D : Block N) (x : ℝ) (A : Finset VisitTest) : Prop :=
  (A.card : ℝ) ≤ sc (-(3 * P.κ)) N * D.k ∧
    ∀ τ ∈ A, LOk P D τ ∧ τ.B / τ.U ≤ sc (-2*P.κ) N * sc (xT+x-xD) N ∧
      cost τ ≤ sc (3*xT + 2*(xf+1/1000)) N

def lngC_LastOk {N : ℕ} (P : Pm) (D : Block N) (D' x : ℝ) (L : Finset VisitTest) : Prop :=
  FinalList P D D' x L ∧
    ∀ τ ∈ L, τ.B / τ.U ≤ sc (-2*P.κ) N * sc (xT+x-xD) N

def lngC_PairHit {N : ℕ} (P : Pm) (D : Block N) (H : Entries N)
    (A L : ℝ → Finset VisitTest) (i : Fin N) (x : ℝ) : Prop :=
  (∃ τ ∈ A x, ∃ u, u ≤ att D H (sc x N) i ∧ Hits P D τ u i) ∧
    lngC_FinalHit P D H L i x

lemma lngC_target_card_pool {N : ℕ} (hN : 2 ≤ N) {P : Pm} {K : ℝ} (hK : 0 ≤ K)
    {S : Finset ℝ} (hs : (S.card : ℝ) ≤ sc P.κ N) (L : ℝ → Finset VisitTest)
    (hL : ∀ x ∈ S, ((L x).card : ℝ) ≤ sc (-(3*P.κ)) N * K) :
    ((S.biUnion L).card : ℝ) ≤ sc (-(2*P.κ)) N * K := by
  have hc : ((S.biUnion L).card : ℝ) ≤ ∑ x ∈ S, ((L x).card : ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le (s := S) (t := L))
  exact hc.trans (lngC_push_sum hN P.κ K hK S hs _ hL)

theorem lngC_target_bin {N : ℕ} (hN : 2 ≤ N) (P : Pm) (D : Block N) (H : Entries N)
    (hβ : BetaRange D.β) (hk : 0 ≤ D.k) (hk' : D.k ≤ P.CR * likelihoodScale N)
    (hCR : 16 * P.CR ≤ sc P.κ N) (hκ : 0 < P.κ ∧ P.κ ≤ 1 / 1000000) (hm : 2 ≤ P.m)
    (D' : ℝ) (hD' : sc (eH - 1/1000) N ≤ D') (K : ℝ) (hK : K = D.k * (sc xD N / D'))
    (hkK : D.k ≤ K) (b : ℝ) (hb : b ∈ Icc xe xD) (S : Finset ℝ)
    (hs : (S.card : ℝ) ≤ sc P.κ N)
    (hx : ∀ x ∈ S, IsLvl N x ∧ b ≤ x ∧ x ≤ b + P.κ)
    (L A : ℝ → Finset VisitTest) (hL : ∀ x ∈ S, lngC_LastOk P D D' x (L x))
    (hA : ∀ x ∈ S, lngC_FirstOk P D x (A x)) (hp : TwoVisit P D)
    (θ : ℝ) (hcap : ∀ l M : ℝ, l ≤ sc (-(2*P.κ)) N * (2*K) →
      M ≤ sc (-(2*P.κ)) N * (2*K) → cap (N := N) P l M ≤ θ * (2*K)) :
    ((live D.O fun i => ∃ x ∈ S, lngC_PairHit P D H A L i x).card : ℝ) ≤ θ * (2*K) := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hm' : (2 : ℝ) ≤ P.m := by exact_mod_cast hm
  let ρ := sc (xT+b-xD) N
  have hr : sc (-(P.m : ℝ)) N ≤ ρ := by
    apply Real.rpow_le_rpow_of_exponent_le hn
    have he := hb.1
    norm_num [xe,xT,xD,eta] at he ⊢
    linarith
  have ha (τ : VisitTest) (ht : τ ∈ S.biUnion A) :
      LOk P D τ ∧ cost τ ≤ sc (3*xT + 2*(xf+1/1000)) N := by
    obtain ⟨x, hu, hτ⟩ := Finset.mem_biUnion.mp ht
    exact ⟨((hA x hu).2 τ hτ).1, ((hA x hu).2 τ hτ).2.2⟩
  have hmean := lngC_target_pair_pool hN P D hβ hk hk' hCR hκ D' hD' b S hs
    (fun x hu => ⟨(hx x hu).1.1, by linarith [(hx x hu).2.2,hκ.2]⟩) L
    (fun x hu => (hL x hu).1) _ ha
  have hok (τ : VisitTest) (ht : τ ∈ S.biUnion A ∪ S.biUnion L) :
      LOk P D τ ∧ τ.B / τ.U ≤ sc (-P.κ) N * ρ := by
    rcases Finset.mem_union.mp ht with h | h
    · obtain ⟨x, hu, hτ⟩ := Finset.mem_biUnion.mp h
      obtain ⟨ho,hg,_⟩ := (hA x hu).2 τ hτ
      exact ⟨ho,hg.trans (lngC_target_bin_sep (P := P) hN (hx x hu).2.1 (hx x hu).2.2).2⟩
    obtain ⟨x, hu, hτ⟩ := Finset.mem_biUnion.mp h
    exact ⟨((hL x hu).1.ok τ hτ).1, ((hL x hu).2 τ hτ).trans
      (lngC_target_bin_sep (P := P) hN (hx x hu).2.1 (hx x hu).2.2).2⟩
  have hca := lngC_target_card_pool hN hk hs A (fun x hu => (hA x hu).1)
  have hcl := lngC_target_card_pool hN (hk.trans hkK) hs L (fun x hu => by
    rw [hK]
    exact (hL x hu).1.card)
  have hca' := hca.trans (mul_le_mul_of_nonneg_left hkK
    (show 0 ≤ sc (-(2*P.κ)) N from Real.rpow_nonneg (Nat.cast_nonneg N) _))
  refine le_trans ?_ ((hp _ _ ρ hr hok).1.trans (hcap _ _ (by linarith) ?_))
  · apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hiO,x,hu,⟨τ,hτ,u,hu₁,hit₁⟩,σ,hσ,v,hv,hit₂⟩ := (gf_live_mem _ _ i).mp hi
    have hsep := (lngC_target_bin_sep (P := P) hN (hx x hu).2.1 (hx x hu).2.2).1
    exact rp_mem_live _ _ i hiO ⟨τ, Finset.mem_biUnion.mpr ⟨x,hu,hτ⟩,
      σ, Finset.mem_biUnion.mpr ⟨x,hu,hσ⟩, u,v,
      (show ρ ≤ -(u-v) by unfold ρ; linarith).trans (neg_le_abs _),hit₁,hit₂⟩
  · exact hmean.trans (hca'.trans (by linarith [Nat.cast_nonneg (α := ℝ) (S.biUnion A).card]))

end ChaosF.Proofs
