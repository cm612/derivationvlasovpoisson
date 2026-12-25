module

public import ChaosF.Section9.Proofs.LngCTargetBin

/-! # Exceptional labels with two visits, summed over fixed bins -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries VisitTest eH sc live)
open S9 Set Classical

theorem lngC_target_pairs (P : Pm) (hκ : 0 < P.κ ∧ P.κ ≤ 1/1000000)
    (hm : 2 ≤ P.m) (hC : 0 < P.C) (θ : ℝ) (hθ : 0 < θ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ (D : Block N) (H : Entries N),
    BetaRange D.β → likelihoodScale N ≤ D.k → D.k ≤ P.CR * likelihoodScale N →
    ∀ D' ∈ Icc (sc (eH - 1/1000) N) (sc xD N), ∀ S : Finset ℝ,
      (S.card : ℝ) ≤ sc P.κ N → (∀ x, x ∈ S ↔ IsLvl N x) →
      ∀ L A : ℝ → Finset VisitTest, (∀ x, IsLvl N x → lngC_LastOk P D D' x (L x)) →
      (∀ x, IsLvl N x → lngC_FirstOk P D x (A x)) → TwoVisit P D →
      ∃ E : Finset (Fin N), (E.card : ℝ) ≤ θ * (D.k * (sc xD N / D')) ∧
        ∀ i, i ∉ D.O → i ∉ E → ∀ x, IsLvl N x → ¬ lngC_PairHit P D H A L i x := by
  obtain ⟨B,hb,hcover⟩ := lngC_target_bins P.κ hκ.1
  let a := θ / (2 * ((B.card : ℝ) + 1))
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨Nc,hc⟩ := lngC_push_cap P hκ.1 hC a ha
  obtain ⟨Nr,hr⟩ := lp_absorb (16*P.CR) P.κ hκ.1
  refine ⟨Nc + Nr, ?_⟩
  intro N hn hN D H hβ hk hk' D' hd S hs hS L A hL hA hp
  let K := D.k * (sc xD N / D')
  have hd' := (Real.rpow_pos_of_pos (show (0 : ℝ) < N by exact_mod_cast
    (show 0 < N by omega)) _).trans_le hd.1
  have hk0 : 0 ≤ D.k := (Real.rpow_nonneg (Nat.cast_nonneg N) _).trans hk
  have hkK : D.k ≤ K := le_mul_of_one_le_right hk0 ((one_le_div hd').mpr hd.2)
  have hK := hk0.trans hkK
  let F (b : ℝ) := S.filter fun x => b ≤ x ∧ x ≤ b + P.κ
  let E (b : ℝ) := live D.O fun i => ∃ x ∈ F b, lngC_PairHit P D H A L i x
  have hx (b x : ℝ) (hu : x ∈ F b) : IsLvl N x ∧ b ≤ x ∧ x ≤ b + P.κ :=
    ⟨(hS x).mp (Finset.mem_filter.mp hu).1,(Finset.mem_filter.mp hu).2⟩
  have hE (b : ℝ) (hu : b ∈ B) : ((E b).card : ℝ) ≤ a * (2*K) :=
    lngC_target_bin hN P D H hβ hk0 hk' (hr N (by omega)) hκ hm D' hd.1 K rfl hkK
      b (hb b hu) (F b) ((Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hs) (hx b)
      L A (fun x h => hL x (hx b x h).1) (fun x h => hA x (hx b x h).1) hp a
      (fun l M => hc N (by omega) hN (2*K) l M (hk.trans (hkK.trans (by linarith))))
  refine ⟨B.biUnion E,?_,?_⟩
  · have ht : ((B.biUnion E).card : ℝ) ≤ ∑ b ∈ B, ((E b).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := B) (t := E))
    refine ht.trans ((Finset.sum_le_sum hE).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have he : a * (2 * ((B.card : ℝ) + 1)) = θ :=
      div_mul_cancel₀ _ (by positivity)
    have he' := mul_le_mul_of_nonneg_right (show (B.card : ℝ) * (a * 2) ≤ θ by linarith) hK
    linarith
  intro i hi he x hxl hhit
  obtain ⟨b,hm',h₁,h₂⟩ := hcover x hxl.1
  exact he (Finset.mem_biUnion.mpr ⟨b,hm',rp_mem_live _ _ i hi
    ⟨x,Finset.mem_filter.mpr ⟨(hS x).mpr hxl,h₁,h₂⟩,hhit⟩⟩)

end ChaosF.Proofs
